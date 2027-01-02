#!/usr/bin/env python3
"""test_check_reading.py 1.2.0: does check_reading.py notice what it is there to notice? Each case changes one thing in what it reads, with the sums of the four files switched off, and expects the line named here to say NO.
The unchanged files have to pass, and a missing file or one with another sum has to end with 2.
usage: test_check_reading.py PM_RAMIFIED_MM      Exit 0: every case comes out as expected."""
import concurrent.futures, contextlib, io, os, sys, tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import check_reading as c

S, P, F, R, D = "setting.mm", "proofs.mm", "the file", "reading.txt", "declarations.tsv"
RULES, FORMS, DEFS, READS = "the twelve named here", "each of these is a rule", "each of a new sign", "that the eight statements need"
BEFORE = "$( W is a function on the inductive numbers"   # a line is put before this comment in setting.mm
CASES = [  # (what is changed, in which text, [(old, new)], a piece of the line that has to say NO)
    ("nothing", None, [], None),
    ("the theorems ✱2·02 and ✱2·03 of the file exchange their functions", F, [('"str":"s2_02"', '"str":"s2_xx"'), ('"str":"s2_03"', '"str":"s2_02"'), ('"str":"s2_xx"', '"str":"s2_03"')], "the statement of each of the 169"),
    ("two primitive propositions of the small system, taut and add, exchange their names", F, [('"str":"taut"', '"str":"xx"'), ('"str":"add"', '"str":"taut"'), ('"str":"xx"', '"str":"add"')], "what Tcl asks"),
    ("infinity is assumed", S, [(BEFORE, "cheat $a |- Infin $.\n" + BEFORE)], RULES),
    ("a judgment makes infinity the same as a theorem", S, [(BEFORE, "cheat $a |- [ ( p -> p ) =Df Infin ] $.\n" + BEFORE)], "judgment rules, those named here"),
    ("the same, called a definition", S, [(BEFORE, "df-cheat $a |- [ ( p -> p ) =Df Infin ] $.\n" + BEFORE)], DEFS),
    ("Zero is defined a second time", S, [(BEFORE, "df-zero2 $a |- [ ( Zero N!' ) =Df Infin ] $.\n" + BEFORE)], DEFS),
    ("a definition has a letter on its right alone", S, [("[ ( Eqc f! g! ) =Df ( all ( \\ u . ( ( f! u ) <-> ( g! u ) ) ) ) ]", "[ ( Eqc f! g! ) =Df ( all ( \\ u . ( ( f! u ) <-> ( g! y ) ) ) ) ]")], DEFS),
    ("a definition lacks a condition on its bound letter", S, [("$d y u $. df-rem", "df-rem")], DEFS),
    ("a rule of reducibility says `all` for `ex`", S, [("( ex ( \\ N!' . ( all ( \\ f! . ( p <-> ( N!' f! ) ) ) ) ) )", "( all ( \\ N!' . ( all ( \\ f! . ( p <-> ( N!' f! ) ) ) ) ) )")], FORMS),
    ("a rule of reducibility lacks a condition on its letters", S, [("${ $d N!' p $. $d N!' f! $. ax-12.1-q1", "${ $d N!' f! $. ax-12.1-q1")], FORMS),
    ("a rule of ✱10 says more than the book's", S, [("ax-10.1-q2 $a |- ( ( all PH2 ) -> ( PH2 S!'' ) )", "ax-10.1-q2 $a |- ( ( ex PH2 ) -> ( PH2 S!'' ) )")], FORMS),
    ("the premise of a rule of ✱10 is only a formula, not a true one", S, [("ax-10.11-q1.1 $e |- ( PH1 M!' ) $.", "ax-10.11-q1.1 $e wff ( PH1 M!' ) $.")], FORMS),
    ("a judgment rule lacks a condition on its letters", S, [("${ $d M!' p $. cv-bvac-q1", "${ cv-bvac-q1")], FORMS),
    ("the code of not-p is the pair of 0 and p", S, [("( ( One O!' ) /\\ ( Pair O!' P!' C!' ) )", "( ( Zero O!' ) /\\ ( Pair O!' P!' C!' ) )")], "definitions of reading.txt"),
    ("a rule is assumed among the proofs", P, [("${\n  $d N!' PH1 $.", "cheat $a |- Infin $.\n${\n  $d N!' PH1 $.")], "assumes nothing"),
    ("one theorem's value is only said to be a formula", P, [("( Sc21 P!' C!' ) ) -> ( Thm C!' ) ) ) ) ) ) ) $=", "( Sc21 P!' C!' ) ) -> ( Fml C!' ) ) ) ) ) ) ) $=")], "the statement of each of the 169"),
    ("`notall` says that each letter is a theorem", P, [("-> -. ( Thm C!' ) ) ) ) ) ) /\\ ( ( ex", "-> ( Thm C!' ) ) ) ) ) ) /\\ ( ( ex")], "`notall`"),
    ("reading.txt lacks the definition of Infin", R, [("Infin := ∀ N, Nci N → ∃ f, N f\n", "")], READS),
    ("the definition of Rem in reading.txt is a wrong abbreviation at its end", R, [("Rem g f y := ∀ u, g u ↔ (f u ∧ ¬ u = y)\n", ""), ("notall : ", "short Rem g f y := Infin\nnotall : ")], READS),
    ("an abbreviation of reading.txt is not there, and no line uses it", R, [("short Fn4 ", "# ")], READS),
    ("reading.txt has a wrong `codes` before the right one", R, [("codes : Infin", "codes : Infin → Infin\ncodes : Infin")], READS),
    ("reading.txt has a line that is neither a definition nor a statement", R, [("codes : Infin", "slice : Infin\ncodes : Infin")], READS),
    ("reading.txt says something else of zero", R, [("Zero N := ∀ f, N f ↔ ¬ ∃ u, f u", "Zero N := ∀ f, N f ↔ ∃ u, f u")], "definitions of reading.txt"),
    ("declarations.tsv gives Nat the statement of another declaration", D, [("Nat\tdata type\t-\tslice", "Nat\tdata type\t-\tsl-j1")], "the three data types are put down"),
    ("a file is missing", "missing", [], 2),
    ("the proofs are another file", "sum", [], 2),
]
plain_text = c.text


def run(case):
    what, where, changes, expected = case; c.bad = 0; sums = dict(c.SHA); out = io.StringIO()
    def text(name, path):
        if where == "missing" and name == D: path += ".not-there"
        if where == "sum": c.SHA = {**sums, P: "0" * 64}
        elif where != "missing": c.SHA = {}
        t = plain_text(name, path)
        for a, b in changes if name == where else []: assert a in t, (what, a); t = t.replace(a, b, 1)
        return t
    c.text = text
    with tempfile.TemporaryDirectory() as d, contextlib.redirect_stdout(out):
        sys.argv = ["check_reading.py", sys.argv[1], d]
        try: c.main(); rc = None
        except SystemExit as e: rc = e.code
    c.SHA = sums; no = [l for l in out.getvalue().splitlines() if l.startswith("NO")]
    ok = rc == 2 if expected == 2 else rc == 0 and not no if expected is None else rc == 1 and any(expected in l for l in no)
    return ok, f"{'as expected' if ok else 'NOT AS EXPECTED'}: {what} -> " + ("ends with 2" if rc == 2 else "all yes" if not no else "NO: " + " | ".join(l[5:95] for l in no)) + ("" if ok else "\n" + out.getvalue()[-900:])


if __name__ == "__main__":
    if len(sys.argv) != 2: sys.exit(__doc__)
    with concurrent.futures.ProcessPoolExecutor(min(4, os.cpu_count() or 1)) as pool: results = list(pool.map(run, CASES))
    for _, line in results: print(line)
    print(f"{sum(ok for ok, _ in results)} of {len(CASES)} cases as expected"); sys.exit(not all(ok for ok, _ in results))
