#!/usr/bin/env python3
# SPDX-License-Identifier: MIT OR Apache-2.0
"""test_judge_answer.py 0.4.2 (2026-12-25): judge_answer.py on small answers and altered copies of them: every alteration has to make it say no.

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
  2 budget
DECLINED theorem A.a: budget: the work budget for this declaration ran out
DECLINED definition A.d: budget: the work budget for this declaration ran out
"""
REF = "DECLINED: outside the supported part: nested opaque\n"
PLAIN = """ACCEPTED: all 9 records of the file (theorems: 3), universe levels below 3
bound: 3
theorem: A.a
theorem: x
theorem: A.b
"""
SMALL = DEC.replace("DECLINED theorem", "  declined theorem").replace("DECLINED definition", "  declined definition")
ETA = YES.replace("ACCEPTED: all", "ACCEPTED: yes, with structure eta: all", 1).replace("bound: 4\n", "bound: 4\nwith structure eta: declined without the rule within this budget, 2 definitions and theorems: \"A.a\", \"A.b\"\n", 1)
STOP = "DECLINED: a projection could not be rewritten: translation work budget exhausted (a higher --budget raises it)\nbound: none\n"
Y, D, R = ["roots", AX.replace(" ", ""), "quotients"], ["A.a,A.d", "budget"], ["unread"]
cases = [  # what, kind, answer, exit code, arguments, the old text, the new one; the first of each kind is the answer as it is, wanted (and one more, which says so)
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
    ("a yes with structure eta", "yes-eta", ETA, 0, [*Y, "A.a,A.b"], "", ""),
    ("one more needs it", "yes-eta", ETA, 0, [*Y, "A.a"], "", ""),
    ("the line of what needs it is missing", "yes-eta", ETA, 0, [*Y, "A.a,A.b"], "with structure eta: declined without the rule within this budget, 2 definitions and theorems: \"A.a\", \"A.b\"\n", ""),
    ("another bound", "yes-eta", ETA, 0, [*Y, "A.a,A.b"], "bound: 4", "bound: 3"),
    ("a plain yes in its place", "yes-eta", YES, 0, [*Y, "A.a,A.b"], "", ""),
    ("a yes with structure eta where one without is wanted", "yes", ETA, 0, Y, "", ""),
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
    ("one more declined, in the small letters of a file without axioms", "declines", SMALL, 2, D, "  declined theorem", "  declined theorem A.z: budget: w\n  declined theorem"),
    ("a yes without axioms, bound 3", "plain", PLAIN, 0, ["roots", "3"], "", ""),
    ("the same, bound 4 wanted", "plain", PLAIN, 0, ["roots", "4"], "", ""),
    ("the same, exit code 2", "plain", PLAIN, 2, ["roots", "3"], "", ""),
    ("the same, a theorem asked for is not listed", "plain", PLAIN, 0, ["roots", "3"], "theorem: A.b\n", "theorem: A.c\n"),
    ("the same, one theorem fewer listed", "plain", PLAIN, 0, ["roots", "3"], "theorem: x\n", ""),
    ("the same, a declaration declined", "plain", PLAIN, 0, ["roots", "3"], "bound: 3\n", "bound: 3\n  declined theorem A.z: w\n"),
    ("the same, with a line about axioms", "plain", PLAIN, 0, ["roots", "3"], "bound: 3\n", "bound: 3\naxioms: propext\n"),
    ("a yes with axioms where none are wanted", "plain", YES, 0, ["roots", "4"], "", ""),
    ("over the reader's budget", "stops", STOP, 2, [], "", ""),
    ("the same, exit code 0", "stops", STOP, 0, [], "", ""),
    ("stopped at a projection for another reason", "stops", STOP, 2, [], "translation work budget exhausted", "the type has indices"),
    ("stopped, and the core has a word on it", "stops", STOP, 2, [], "exhausted", "exhausted; the core's projection rule: w"),
    ("stopped, and a bound all the same", "stops", STOP, 2, [], "bound: none", "bound: 4"),
    ("a yes where a stop is wanted", "stops", YES, 0, [], "", ""),
]
cases.append(("two declined, in small letters", "declines", SMALL, 2, D, "", "", 0))
COMMA = ETA.replace('"A.b"', '"A.b,c ""d"""')
(work / "names").write_text('A.a\nA.b,c "d"\n')
(work / "longer").write_text("A.a\nA.d: budget\n")
TWO = DEC.replace("  2 budget", "  1 η\n  1 structure η").replace("A.a: budget: the work", "A.a: η: structure η: the work").replace("A.d: budget:", "A.d: structure η:")
(work / "colon").write_text("A.a\nA.d: x\n")
cases += [
    ("a name with a comma, in quotes", "yes-eta", COMMA, 0, [*Y, 'A.a,"A.b,c ""d"""'], "", "", 0),
    ("the same names in a file", "yes-eta", COMMA, 0, [*Y, "@names"], "", "", 0),
    ("the same without quotes: three names", "yes-eta", COMMA, 0, [*Y, "A.a,A.b,c"], "", "", 1),
    ("names that cannot be read", "yes-eta", COMMA, 0, [*Y, 'A.a,"A.b'], "", "", 1),
    ("a declined name with a comma and a blank, in a file", "declines", DEC.replace("A.d", 'A.b,c "d"'), 2, ["@names", "budget"], "", "", 0),
    ("a name that is an expected one without its end: `A.d`, and `A.d: budget` is expected", "declines", DEC, 2, ["@longer", "any"], "", "", 1),
    ("a name that holds a colon and is the expected one", "declines", DEC.replace("A.d", "A.d: x"), 2, ["@colon", "any"], "", "", 0),
    ("the same, and `A.d` is expected", "declines", DEC.replace("A.d", "A.d: x"), 2, ["A.a,A.d", "any"], "", "", 1),
    ("a name that ends as a reason begins, and `A.d` is expected", "declines", DEC.replace("A.d", "A.d: budget"), 2, ["A.a,A.d", "any"], "", "", 1),
    ("a reason that holds another one, both counted", "declines", TWO, 2, ["A.a,A.d", "any"], "", "", 0),
    ("the same, with the counts of the other reading", "declines", TWO, 2, ["A.a,A.d", "any"], "  1 η\n  1 structure η", "  2 structure η", 1),
    ("the same, a count that is not right", "declines", TWO, 2, ["A.a,A.d", "any"], "  1 η", "  2 η", 1),
    ("the same, not among the names", "declines", DEC.replace("A.d", 'A.b,c "d"'), 2, D, "", "", 1),
]
fails, seen = 0, set()
for what, kind, answer, rc, args, old, new, *wanted in cases:
    want = wanted[0] if wanted else 0 if kind not in seen else 1
    seen.add(kind)
    altered = answer.replace(old, new, 1) if old else answer
    if old and altered == answer:
        sys.exit(f"{what}: nothing was altered")
    (work / "answer").write_text(altered)
    p = subprocess.run([sys.executable, "-I", str(Path(__file__).with_name("judge_answer.py")), kind, "answer", str(rc), *args], capture_output=True, text=True, cwd=work)
    ok = p.returncode == want and (not p.stderr or p.stderr.startswith("NOT AS WANTED"))
    fails += not ok
    print(f"CASE {what}: {'pass' if ok else 'FAIL'} exit {p.returncode} (want {want}) | {(p.stdout + p.stderr).strip()[:200]}")
print(f"RESULT judge-answer {'FAIL' if fails else 'pass'} {len(cases)} cases, {fails} failed")
sys.exit(1 if fails else 0)
