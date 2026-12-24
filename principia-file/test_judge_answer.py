#!/usr/bin/env python3
# SPDX-License-Identifier: MIT OR Apache-2.0
"""test_judge_answer.py 0.1.0 (2026-12-23): judge_answer.py on small answers and altered copies of them: every alteration has to make it say no.

    python3 -I test_judge_answer.py WORKDIR

Prints a line for each case and "RESULT judge-answer pass|FAIL"; exit 0 only on a pass.
"""
import subprocess
import sys
from pathlib import Path

work = Path(sys.argv[1])
work.mkdir(exist_ok=True, parents=True)
(work / "roots").write_text("A.a\nA.b\n")
(work / "unread").write_text("L.S\tnested inductive type\nL.o\topaque constant\nL.p\topaque constant\n")
AX = "propext, Quot.sound, Classical.choice"
YES = f"""ACCEPTED: all 9 records of the file (theorems: 3; axioms: {AX}; with Lean's quotient constants), universe levels below 4
bound: 4
axioms: {AX}
quotient constants: Quot, Quot.mk, Quot.lift, Quot.ind
last declaration read: A.b (a file cut off ...)
theorem: A.a
theorem: x
theorem: A.b
"""
DEC = """DECLINED: 7 of 9 declarations accepted (theorems accepted: 2 of 3); 2 declined; 0 members of 0 declined inductive blocks assumed
bound: none (levels are looked at only when every record is accepted)
declined: 2, by reason:
DECLINED theorem A.a: budget: the work budget for this declaration ran out
DECLINED definition A.d: budget: the work budget for this declaration ran out
"""
REF = "DECLINED: outside the supported part: nested opaque\n"
Y, D, R = ["roots", AX.replace(" ", ""), "quotients"], ["A.a,A.d", "budget"], ["unread"]
cases = [  # what, kind, answer, exit code, arguments, the old text, the new one; the first of each kind is the answer as it is, wanted
    ("a yes", "yes", YES, 0, Y, "", ""),
    ("a yes, exit code 2", "yes", YES, 2, Y, "", ""),
    ("bound 5 in the first line", "yes", YES, 0, Y, "below 4", "below 5"),
    ("bound 5 in its line", "yes", YES, 0, Y, "bound: 4", "bound: 5"),
    ("no line of the bound", "yes", YES, 0, Y, "bound: 4\n", ""),
    ("an axiom missing in the first line", "yes", YES, 0, Y, "axioms: propext, Quot.sound, Classical.choice;", "axioms: propext, Quot.sound;"),
    ("an axiom missing in its line", "yes", YES, 0, Y, "\naxioms: propext, ", "\naxioms: "),
    ("another axiom", "yes", YES, 0, Y, "\naxioms: propext", "\naxioms: sorryAx, propext"),
    ("no line of the quotient constants", "yes", YES, 0, Y, "quotient constants: Quot, Quot.mk, Quot.lift, Quot.ind\n", ""),
    ("three quotient constants", "yes", YES, 0, Y, "Quot.lift, ", ""),
    ("no quotient constants in the first line", "yes", YES, 0, Y, "; with Lean's quotient constants", ""),
    ("a theorem asked for is not listed", "yes", YES, 0, Y, "theorem: A.b\n", "theorem: A.c\n"),
    ("one theorem fewer listed", "yes", YES, 0, Y, "theorem: x\n", ""),
    ("a yes with an assumed member", "yes", YES, 0, Y, "theorem: A.a\n", "ASSUMED inductive type T (a member of a declined block: w)\ntheorem: A.a\n"),
    ("a yes without axioms", "yes", YES, 0, Y, YES.split("\n")[0], "ACCEPTED: all 9 records of the file (theorems: 3), universe levels below 4"),
    ("only propext wanted, more named", "yes", YES, 0, ["roots", "propext", "no-quotients"], "", ""),
    ("two declined", "declines", DEC, 2, D, "", ""),
    ("the same, exit code 1", "declines", DEC, 1, D, "", ""),
    ("an assumed block, in a line", "declines", DEC, 2, D, "DECLINED theorem", "ASSUMED inductive type T (a member of a declined block: w)\nDECLINED theorem"),
    ("an assumed block, in the first line", "declines", DEC, 2, D, "0 members of 0", "3 members of 1"),
    ("a declined member of a block", "declines", DEC, 2, D, "DECLINED theorem", "DECLINED recursor T.rec: w\nDECLINED theorem"),
    ("a rejected declaration", "declines", DEC, 2, D, "DECLINED theorem", "REJECTED theorem A.z: w\nDECLINED theorem"),
    ("another declaration declined", "declines", DEC, 2, D, "A.d:", "A.e:"),
    ("one more declined", "declines", DEC, 2, D, "DECLINED theorem", "DECLINED theorem A.z: budget: w\nDECLINED theorem"),
    ("one named is not declined", "declines", DEC, 2, ["A.a,A.d,A.e", "budget"], "", ""),
    ("one for another reason", "declines", DEC, 2, D, "A.a: budget", "A.a: structure"),
    ("a bound all the same", "declines", DEC, 2, D, "bound: none", "bound: 4"),
    ("declined by the reader instead", "declines", REF, 2, D, "", ""),
    ("refused", "refuses", REF, 2, R, "", ""),
    ("refused, exit code 3", "refuses", REF, 3, R, "", ""),
    ("refused for one kind more", "refuses", REF, 2, R, "opaque", "opaque unsafe"),
    ("refused for one kind only", "refuses", REF, 2, R, "nested ", ""),
    ("refused for something else", "refuses", REF, 2, R, "outside the supported part: nested opaque", "two different names both render as x"),
    ("refused, and a declaration declined", "refuses", REF, 2, R, "opaque\n", "opaque\nDECLINED theorem A.a: w\n"),
]
fails, seen = 0, set()
for what, kind, answer, rc, args, old, new in cases:
    want = 0 if kind not in seen else 1
    seen.add(kind)
    altered = answer.replace(old, new, 1) if old else answer
    if old and altered == answer:
        sys.exit(f"{what}: nothing was altered")
    (work / "answer").write_text(altered)
    p = subprocess.run([sys.executable, "-I", str(Path(__file__).with_name("judge_answer.py")), kind, "answer", str(rc), *args], capture_output=True, text=True, cwd=work)
    ok = p.returncode == want and not p.stderr
    fails += not ok
    print(f"CASE {what}: {'pass' if ok else 'FAIL'} exit {p.returncode} (want {want}) | {(p.stdout + p.stderr).strip()[:200]}")
print(f"RESULT judge-answer {'FAIL' if fails else 'pass'} {len(cases)} cases, {fails} failed")
sys.exit(1 if fails else 0)
