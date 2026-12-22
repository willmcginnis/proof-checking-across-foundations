#!/usr/bin/env python3
"""summarize.py 1.1.0 (2026-12-22): medians and spreads from the RUN lines of time_checkers.py's output. Reads files only.

  summarize.py LOG...            tab separated table on stdout (several logs are pooled; a cell keeps its verdict line)
  summarize.py --html LOG...     the same numbers as HTML table rows

CPU is user + system; user is the program's own code only. System time on a shared machine is mostly page faults and
swings with what else runs, so user time is the steadier of the two. "less start-up" takes the same program form's median CPU on the tiny file away. A one-thread form
whose CPU time passes its wall time by more than 3% in any run is flagged MORE-THAN-ONE-THREAD (on a busy machine no flag
proves little: runs with 8 threads often stay below wall time too). The median of an even
number of runs is the mean of the middle two.
"""

import argparse
import re
import sys
from collections import defaultdict
from statistics import median

NAMES = {
    "checker": "our checker 0.6.0", "proved-core": "our proved core 0.7.0", "con-leche-1": "con-leche, 1 worker",
    "con-leche-8": "con-leche, 8 workers", "nanoda-1": "nanoda, 1 thread", "nanoda-8": "nanoda, 8 threads",
    "official": "official Lean 4.36.0 (leanchecker)", "checker-parse-only": "our checker, reading only",
}


def fmt(x: float) -> str:
    return f"{x:.3f}" if x < 1 else f"{x:.2f}" if x < 10 else f"{x:.1f}"


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--html", action="store_true")
    ap.add_argument("logs", nargs="+")
    a = ap.parse_args()
    runs: dict[tuple[str, str], list[tuple[float, float, float, int, float, float]]] = defaultdict(list)
    verdict: dict[tuple[str, str], tuple[str, str, str]] = {}
    order: list[tuple[str, str]] = []
    for path in a.logs:
        with open(path, errors="replace") as fh:
            for raw in fh:
                if not raw.startswith("RUN\t"):
                    continue
                _, phase, _, inp, form, code, ok, wall, user, system, mib, _, invol, load, line = raw.rstrip("\n").split("\t", 14)
                key = (inp, form)
                if key not in verdict:
                    order.append(key)
                    verdict[key] = (code, ok, line)
                if phase == "timed":
                    if ok != "yes":
                        print(f"BAD timed run without an accept: {raw}", file=sys.stderr)
                        return 1
                    runs[key].append((float(wall), float(user) + float(system), float(mib), int(invol), float(load), float(user)))
    start = {form: median(r[1] for r in rs) for (inp, form), rs in runs.items() if inp == "tiny"}
    if not a.html:
        print("input\tform\truns\twall_median\twall_min\twall_max\tcpu_median\tcpu_min\tcpu_max\tcpu_less_startup\tuser_median\tuser_min\tuser_max\tpeak_MiB_median\tcpu_over_wall_max\tload_min\tload_max\tflag\tverdict")
    for inp, form in order:
        code, ok, line = verdict[(inp, form)]
        rs = runs.get((inp, form))
        if not rs:
            if a.html:
                print(f"<tr><td>{inp}<td>{NAMES.get(form, form)}<td colspan=\"6\">no time: exit {code}, {line[:160]}")
            else:
                print(f"{inp}\t{form}\t0" + "\t-" * 14 + f"\tNOT-TIMED exit {code}\t{line}")
            continue
        w, c, m, u = ([r[i] for r in rs] for i in (0, 1, 2, 5))
        ratio = max(r[1] / r[0] for r in rs)
        single = not re.search(r"-8$", form)
        flag = "MORE-THAN-ONE-THREAD" if single and ratio > 1.03 else ""
        net = median(c) - start.get(form, 0.0) if inp not in ("tiny", "yardstick") else float("nan")
        if a.html:
            print(f"<tr><td>{inp}<td>{NAMES.get(form, form)}<td>{len(rs)}<td>{fmt(median(w))} ({fmt(min(w))} to {fmt(max(w))})"
                  f"<td>{fmt(median(c))} ({fmt(min(c))} to {fmt(max(c))})<td>{fmt(median(u))} ({fmt(min(u))} to {fmt(max(u))})<td>{median(m):,.0f}")
        else:
            loads = [r[4] for r in rs]
            print("\t".join([inp, form, str(len(rs)), *(f"{x:.4f}" for x in (median(w), min(w), max(w), median(c), min(c), max(c), net, median(u), min(u), max(u))),
                             f"{median(m):.1f}", f"{ratio:.3f}", f"{min(loads):.1f}", f"{max(loads):.1f}", flag, line[:200]]))
    return 0


if __name__ == "__main__":
    sys.exit(main())
