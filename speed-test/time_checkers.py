#!/usr/bin/env python3
"""time_checkers.py 1.1.0 (2026-12-22): times five Lean checkers on the same files.

A CELL is one program form on one input. The order of work:
  1. one warm-up run of every cell: it reads the input into the file cache, and it decides the verdict. Only a cell
     whose program ACCEPTS the input (exit 0 and the program's own accept line) is timed; any other cell gets no
     timed run, so a quick refusal can never look like a fast check. (Its warm-up run is printed like the others, marked
     "no"; summarize.py makes no time of it.)
  2. the timed runs, in rounds; the cells of a round are shuffled (fixed seed, printed), so that slow drifts of a
     shared machine fall on all programs alike. Quick cells run in every round, slow ones in some of them.
Each run prints one tab separated RUN line: phase, round, input, program form, exit, accepted, wall s, user s, system s,
peak MiB, voluntary and involuntary context switches, load average before, last or first line of output.
  - wall: this script's clock around the process. user/system: wait4's figures (microseconds), so CPU time spent by
    the program and its threads. Both include the few milliseconds of /usr/bin/time (GNU time, which must be installed),
    which is there because wait4's own peak memory would start from this Python process's size; peak MiB is
    /usr/bin/time's.
  - con-leche and nanoda are asked for one worker or thread by option (forms ending in -1), and for 8 (forms ending in
    -8). The other three programs have no such option and run as they are. summarize.py flags a run of any form but the -8
    ones whose CPU time passes its wall time by more than 3%.
  - the YARDSTICK cells (sha256sum of the Principia export; a plain Python loop) do the same work every time, so their
    spread is the machine's noise, not a checker's.
Peak memory below about 7 MiB is not to be trusted: the kernel counts a small process's pages in batches per processor.
The programs and the inputs are named by options (--help). An input that is not given is left out.
Exit 0 when every timed run accepted again, 1 when one did not, 2 for a usage error.

1.1.0: the programs' and inputs' paths are options. The run of 2026-12-22 was made by 1.0.0, in which they were fixed paths
of this project's test container; what is run, in what order, and how it is timed have not changed.
"""

import argparse
import json
import os
import random
import re
import signal
import subprocess
import sys
import threading
import time
from datetime import datetime, UTC
from pathlib import Path

SEED = 20261222
# work budget for this project's two programs, per declaration; an input not named here gets their default of 20,000,000
BUDGET = {"star9": 200_000_000}
STRESS_BUDGET = 200_000_000
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
# nanoda also needs Lean.trustCompiler permitted on the full export: with only the three standard axioms it failed in our runs,
# with that one added it accepted (the formalization's own scripts/external_checkers.py gives the same setting and a reason)


def absolute(s: str) -> Path:
    return Path(s).absolute()  # not resolve(): a program may be a link that looks at the name it was called by


def now() -> str:
    return datetime.now(UTC).strftime("%FT%TZ")


def log(*words: object) -> None:
    print(now(), *words, flush=True)


class Cell:
    def __init__(self, inp: str, form: str, argv: list[str], accept: str) -> None:
        self.inp, self.form, self.argv, self.accept = inp, form, argv, re.compile(accept, re.M)
        self.wall = 0.0


def run(cell: Cell, phase: str, rnd: int, limit: int, work: Path) -> bool:
    tfile, ofile = work / "t.txt", work / "o.txt"
    load = Path("/proc/loadavg").read_text().split()[0]
    with ofile.open("wb") as out:
        t0 = time.perf_counter()
        p = subprocess.Popen(
            ["/usr/bin/time", "-q", "-o", str(tfile), "-f", "%M %w %c", *cell.argv],
            stdin=subprocess.DEVNULL, stdout=out, stderr=subprocess.STDOUT, start_new_session=True,
        )
        # the time limit is kept here, not by timeout(1): a second wrapper would add its own start-up and its own memory
        alarm = threading.Timer(limit, os.killpg, (p.pid, signal.SIGKILL))
        alarm.start()
        _, status, ru = os.wait4(p.pid, 0)
        wall = time.perf_counter() - t0
        alarm.cancel()
    p.returncode = code = os.waitstatus_to_exitcode(status)
    text = ofile.read_text(errors="replace")
    ok = code == 0 and cell.accept.search(text) is not None
    kib, vol, invol = tfile.read_text().split()[-3:]
    lines = [x for x in text.splitlines() if x.strip() and ": stats:" not in x]
    line = (lines[-1] if cell.form.startswith("con-leche") else lines[0]) if lines else "(no output)"
    phases = re.search(r"phases: (.*)", text)
    if phases:
        line += " | " + phases.group(1)
    cell.wall = wall
    row = [phase, rnd, cell.inp, cell.form, code, "yes" if ok else "no", f"{wall:.4f}", f"{ru.ru_utime:.4f}", f"{ru.ru_stime:.4f}",
           f"{int(kib) / 1024:.1f}", vol, invol, load, line.replace("\t", " ")[:260]]
    print("RUN\t" + "\t".join(str(x) for x in row), flush=True)
    return ok


def cells(a: argparse.Namespace) -> list[Cell]:
    inputs: dict[str, tuple[Path, int | None]] = {}
    for name in ("tiny", "first", "string", "star9"):
        if getattr(a, name):
            inputs[name] = (getattr(a, name), BUDGET.get(name))
    for f in a.stress:
        inputs[f.stem] = (f, STRESS_BUDGET)
    if a.principia:
        inputs["principia"] = (a.principia, None)
    out: list[Cell] = []
    for name, (path, budget) in inputs.items():
        b = ["--budget", str(budget)] if budget else []
        f = str(path)
        for prog, exe in (("checker", a.checker), ("proved-core", a.proved_core)):
            out.append(Cell(name, prog, [str(exe), "check", *b, f], r"^ACCEPTED: all "))
            # reading only: the front door, the literal pins and the projection rewrite, no proof checked
            if name in ("first", "string", "star9") and prog == "checker":
                out.append(Cell(name, "checker-parse-only", [str(exe), "parse", f], r"^PARSED: "))
        for j in (1, 8):
            out.append(Cell(name, f"con-leche-{j}", [str(a.con_leche), "--verified", f"--jobs={j}", "--", f], r"^con-leche: accepted \d+ declarations \(--verified\)"))
            conf = a.work / f"nanoda-{name}-{j}.json"
            conf.write_text(json.dumps({
                "export_file_path": f, "permitted_axioms": AXIOMS + (["Lean.trustCompiler"] if name == "principia" else []), "unpermitted_axiom_hard_error": False, "num_threads": j,
                "nat_extension": True, "string_extension": True, "print_success_message": True}))
            out.append(Cell(name, f"nanoda-{j}", [str(a.nanoda), str(conf)], r"^Checked \d+ declarations"))
        out.append(Cell(name, "official", [str(a.leanchecker), "--from-export", f], r"^Lean default kernel accepts"))
    if a.principia:
        out.append(Cell("yardstick", "sha256sum", ["sha256sum", str(a.principia)], r"^[0-9a-f]{64} "))
    out.append(Cell("yardstick", "python-loop", ["python3", "-I", "-c", "print(sum(i*i for i in range(6*10**6)))"], r"^\d+$"))
    return out


def main() -> int:
    ap = argparse.ArgumentParser(description="Times five Lean checkers on the same export files; the file's docstring says how.")
    for p in ("checker", "proved-core", "con-leche", "nanoda", "leanchecker"):
        ap.add_argument(f"--{p}", type=absolute, required=True, help=f"the program {p}")
    ap.add_argument("--tiny", type=absolute, help="a file with one definition: the start-up time")
    ap.add_argument("--first", type=absolute, help="the first subject")
    ap.add_argument("--string", type=absolute, help="the first subject with String kept")
    ap.add_argument("--star9", type=absolute, help="the file of star 9")
    ap.add_argument("--stress", type=absolute, nargs="*", default=[], help="other files, by their own names")
    ap.add_argument("--principia", type=absolute, help="the full export of the Principia formalization")
    ap.add_argument("--work", type=absolute, required=True, help="a directory for temporary files")
    ap.add_argument("--only", default="", help="only cells whose input or form contains this")
    ap.add_argument("--skip", default="\0", help="no cell whose input or form contains this")
    ap.add_argument("--rounds", type=int, default=15)
    ap.add_argument("--slow-runs", type=int, default=7, help="timed runs of a cell whose warm-up took over 2 s")
    ap.add_argument("--big-runs", type=int, default=5, help="timed runs of a cell whose warm-up took over 20 s")
    ap.add_argument("--timeout", type=int, default=1800)
    a = ap.parse_args()
    a.work.mkdir(parents=True, exist_ok=True)
    for f in (a.checker, a.proved_core, a.con_leche, a.nanoda, a.leanchecker, a.tiny, a.first, a.string, a.star9, a.principia, *a.stress):
        if f and not f.is_file():
            ap.error(f"no file {f}")
    log(f"time_checkers.py 1.1.0 seed={SEED} rounds={a.rounds} slow_runs={a.slow_runs} big_runs={a.big_runs} timeout={a.timeout} "
        f"nproc={os.cpu_count()} kernel={os.uname().release}")
    log("cpu:", next(x for x in Path("/proc/cpuinfo").read_text().splitlines() if x.startswith("model name")).split(":")[1].strip())
    todo = [c for c in cells(a) if (a.only in c.inp or a.only in c.form) and a.skip not in c.inp and a.skip not in c.form]
    for f in sorted({x for c in todo for x in (c.argv[0], *c.argv) if os.path.isfile(x)}):
        if not f.endswith(".json"):
            digest = subprocess.run(["sha256sum", f], capture_output=True, text=True, check=True).stdout.split()[0]
            print(f"FILE\t{digest}\t{os.path.getsize(f)}\t{f}", flush=True)
    timed = [c for c in todo if run(c, "warm-up", 0, a.timeout, a.work)]
    log(f"cells {len(todo)}, accepted and timed {len(timed)}")
    rng = random.Random(SEED)
    plan: list[list[Cell]] = [[] for _ in range(a.rounds)]
    for c in timed:
        n = a.big_runs if c.wall > 20 else a.slow_runs if c.wall > 2 else a.rounds
        for r in rng.sample(range(a.rounds), min(n, a.rounds)):
            plan[r].append(c)
    bad = 0
    for r, todo_now in enumerate(plan, 1):
        rng.shuffle(todo_now)
        for c in todo_now:
            bad += not run(c, "timed", r, a.timeout, a.work)
    log(f"DONE timed runs that did not accept: {bad}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
