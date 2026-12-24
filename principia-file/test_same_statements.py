#!/usr/bin/env python3
# SPDX-License-Identifier: MIT OR Apache-2.0
"""test_same_statements.py 0.2.0 (2026-12-23; 0.2.0: two names that differ only in where their parts end): same_statements.py on an export and changed copies of it: does it tell a changed proof from a changed statement?

    python3 -I test_same_statements.py EXPORT.ndjson WORKDIR [NAME...]

NAME: theorems of the export whose proof is changed in the changed copies (default: its last three theorems but one). The changes: the proof of a theorem becomes that of a theorem before it;
the same for its type, and one level parameter more or less. (The copies need not be right files: they are only compared.) Prints a line for each and
"RESULT same-statements pass|FAIL"; exit 0 only on a pass.
"""
import json
import subprocess
import sys
from pathlib import Path

export, work = Path(sys.argv[1]), Path(sys.argv[2])
work.mkdir(exist_ok=True, parents=True)
lines = export.read_text(encoding="utf-8").split("\n")
names, thms = {0: ""}, []
for i, line in enumerate(lines):
    if '"in":' in line:
        o = json.loads(line)
        p = o.get("str") or o["num"]
        s = str(p.get("str", p.get("i")))
        names[o["in"]] = names[p["pre"]] + "." + s if p["pre"] else s
    elif line.startswith('{"thm"'):
        thms.append((i, json.loads(line)))
at = {names[o["thm"]["name"]]: k for k, (_, o) in enumerate(thms)}
named = sys.argv[3:] or [names[o["thm"]["name"]] for _, o in thms[-4:-1]]
other = next(n for n in reversed(at) if n not in named and at[n] > 1)
a_param = next(o["in"] for o in map(json.loads, filter(lambda x: '"in":' in x, lines)))


def other_value(k, field):
    """The value of a field in the last theorem before the k-th that differs from it there (a later one's terms would not be declared yet)."""
    return next(x["thm"][field] for _, x in reversed(thms[:k]) if x["thm"][field] != thms[k][1]["thm"][field])


def copy(name, **changes):
    """changes: theorem name (dots as they are) -> list of (field, new value or None for another theorem's)"""
    out = list(lines)
    for n, fields in changes.items():
        i, o = thms[at[n]]
        o = json.loads(json.dumps(o))
        for field, new in fields:
            o["thm"][field] = other_value(at[n], field) if new is None else new
        out[i] = json.dumps(o, separators=(",", ":"))
    f = work / f"{name}.ndjson"
    f.write_text("\n".join(out), encoding="utf-8")
    return f


VALUE, first = [("value", None)], named[0]
lps = thms[at[first]][1]["thm"]["levelParams"]
proofs = {n: VALUE for n in named}
cases = [
    ("nothing changed", {}, 0, 1),
    ("the proofs named", proofs, 1, 0),
    ("and the statement of one of them", {**proofs, first: [*VALUE, ("type", None)]}, 1, 1),
    ("the statement of one of them, its proof as it was", {**proofs, first: [("type", None)]}, 1, 1),
    ("and the level parameters of one of them", {**proofs, first: [*VALUE, ("levelParams", lps[:-1] or [a_param])]}, 1, 1),
    ("and the proof of a theorem not named", {**proofs, other: VALUE}, 1, 1),
    ("and the statement of a theorem not named", {**proofs, other: [("type", None)]}, 1, 1),
    ("the proofs named but one", {n: VALUE for n in named[1:]}, 1, 1),
]
fails = 0
for k, (what, changes, want, want_proofs) in enumerate(cases):
    f = copy(f"case-{k}", **changes)
    got = []
    for extra in ([], ["--proofs-of", ",".join(named)]):
        p = subprocess.run([sys.executable, "-I", str(Path(__file__).with_name("same_statements.py")), *extra, str(export), str(f)], capture_output=True, text=True)
        got.append(p.returncode)
        last = p.stdout.strip().split("\n")
    ok = got == [want, want_proofs] and not p.stderr
    fails += not ok
    last += p.stderr.strip().split("\n")[-1:]
    print(f"CASE {what}: {'pass' if ok else 'FAIL'} exit {got[0]} (want {want}), with --proofs-of {got[1]} (want {want_proofs}) | {' | '.join(x.strip() for x in last[1:])}"[:600])
# a theorem whose name is one part, spelled like the first name with its dots, stands in both files (its record is the first one's, but for the name)
last_name = max(o["in"] for o in map(json.loads, filter(lambda x: '"in":' in x, lines)))


def twin(name, first_changed, twin_changed):
    i, o = thms[at[first]]
    other_proof = other_value(at[first], "value")
    out = [x for x in lines if x]
    rec = {"thm": {**o["thm"], "name": last_name + 1, **({"value": other_proof} if twin_changed else {})}}
    if first_changed:
        out[i] = json.dumps({"thm": {**o["thm"], "value": other_proof}}, separators=(",", ":"))
    out += [json.dumps({"str": {"pre": 0, "str": first}, "in": last_name + 1}, separators=(",", ":")), json.dumps(rec, separators=(",", ":"))]
    f = work / f"{name}.ndjson"
    f.write_text("\n".join(out) + "\n", encoding="utf-8")
    return f


if "." not in first:
    sys.exit(f"the first name has one part: {first}")
full = twin("twin-full", False, False)
twins = [("a one-part name spelled like the first, its proof changed and not the first's", twin("twin-1", False, True), 1), ("the same two names, the first's proof changed", twin("twin-2", True, False), 0),
         ("the same two names, both proofs changed", twin("twin-3", True, True), 1)]
for what, f, want in twins:
    p = subprocess.run([sys.executable, "-I", str(Path(__file__).with_name("same_statements.py")), "--proofs-of", first, str(full), str(f)], capture_output=True, text=True)
    ok = p.returncode == want and not p.stderr
    fails += not ok
    print(f"CASE {what}: {'pass' if ok else 'FAIL'} with --proofs-of {p.returncode} (want {want}) | {' | '.join(x.strip() for x in (p.stdout + p.stderr).strip().split(chr(10))[1:])}"[:600])
print(f"RESULT same-statements {'FAIL' if fails else 'pass'} {len(cases) + len(twins)} cases, {fails} failed; proofs named: {', '.join(named)}")
sys.exit(1 if fails else 0)
