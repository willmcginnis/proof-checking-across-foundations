#!/usr/bin/env python3
# SPDX-License-Identifier: MIT OR Apache-2.0
"""test_roots_without.py 0.1.0 (2026-12-23): roots_without.py beside a slow and plain search, for each declaration of a small export left out by itself.

    python3 -I test_roots_without.py EXPORT.ndjson WORKDIR

The plain search collects the constants of each declaration by walking its terms, projections' structures among them, and follows them. Prints "RESULT roots-without pass|FAIL"; exit 0 only on a pass.
"""
import json
import subprocess
import sys
from pathlib import Path

export, work = Path(sys.argv[1]), Path(sys.argv[2])
work.mkdir(exist_ok=True, parents=True)
names, terms, block = {0: ""}, {}, {}  # block: a declaration's name -> (all names of its record, its terms)
for line in export.read_text(encoding="utf-8").split("\n"):
    o = json.loads(line) if line else {"meta": 0}
    if "in" in o:
        p = o.get("str") or o["num"]
        s = str(p.get("str", p.get("i")))
        names[o["in"]] = names[p["pre"]] + "." + s if p["pre"] else s
    elif "ie" in o:
        terms[o["ie"]] = o
    elif "il" not in o and "meta" not in o:
        k, d = next(iter(o.items()))
        rs = [d] if k != "inductive" else d["types"] + d["ctors"] + d["recs"]
        own = [names[r["name"]] for r in rs]
        ts = [r[f] for r in rs for f in ("type", "value") if f in r] + [x["rhs"] for r in rs for x in r.get("rules", [])]
        for n in own:
            block[n] = (own, ts)


def constants(i):
    found, todo, seen = set(), [i], set()
    while todo:
        i = todo.pop()
        if i in seen:
            continue
        seen.add(i)
        o = terms[i]
        if "const" in o:
            found.add(names[o["const"]["name"]])
        for k in ("app", "lam", "forallE", "letE", "proj"):
            if k in o:
                todo += [o[k][x] for x in ("fn", "arg", "type", "value", "body", "struct") if x in o[k]]
                if k == "proj":
                    found.add(names[o[k]["typeName"]])
    return found


direct = {n: set().union(*(constants(t) for t in ts)) if own[0] == n else None for n, (own, ts) in block.items()}
below = {}
for n in block:
    seen, todo = set(), [n]
    while todo:
        c = todo.pop()
        if c not in seen and c in block:
            own = block[c][0]
            seen.update(own)
            todo += direct[own[0]]
    below[n] = seen
roots = work / "roots.txt"
roots.write_text("".join(n + "\n" for n in block))
bad = kept = 0
for n in block:
    p = subprocess.run([sys.executable, "-I", str(Path(__file__).with_name("roots_without.py")), str(export), str(roots), n], capture_output=True, text=True)
    want = [r for r in block if n not in below[r]]
    got = [x for x in p.stdout.split("\n") if x]
    kept += len(want)
    if got != want or p.returncode:
        bad += 1
        print(f"DIFFERS leaving out {n}: kept though they use it {sorted(set(got) - set(want))[:4]}, left out though not {sorted(set(want) - set(got))[:4]} {p.stderr[-200:] if p.returncode else ''}")
ok = not bad and 0 < kept < len(block) ** 2
print(f"RESULT roots-without {'pass' if ok else 'FAIL'} {len(block)} declarations of {export.name}, each left out by itself: {bad} answers differ from the plain search")
sys.exit(0 if ok else 1)
