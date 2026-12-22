#!/usr/bin/env python3
"""comprehension_audit.py 0.1.1 (2026-12-22): what pm-ramified-compr.mm assumes, against pm-ramified.mm.

usage: comprehension_audit.py OLD_RAMIFIED_MM NEW_RAMIFIED_MM COMPR_MM OUT_DIR

Reads the files with mmlib and, by script and not by proof:
  1. compares OLD and NEW with comments removed, token for token (0.1.1: skipped when OLD is `-`);
  2. compares COMPR with NEW statement by statement: what is gone, what is new, what is the same;
  3. sorts every $a of COMPR by its typecode and label into six kinds (OUT_DIR/assumptions-sorted.tsv);
  4. looks for reducibility: which assumptions assert that a predicative function exists, and under what hypothesis;
     whether a letter for a formula or function of no stated order can enter a formula under `Lowest`; whether anything
     but a variable is of a sort that a quantifier ranges over;
  5. checks the counts and lists that the companion project's docs/PM_RAMIFIED.md gives, one line each.
Prints one line per check, `ok` or `NO`; exit 1 if any is NO. It checks no proof (the verifiers do) and decides
nothing about what has no proof. Self-test: --self-test runs check 4 on planted files, each of which it must catch.
Run only inside a throwaway container.
"""
import collections, os, re, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mmlib  # noqa: E402
from axiom_dependence import closures, text  # noqa: E402

GONE = ["ax-12.1", "ax-12.11", "q12_1", "q12_11", "q13_101"]
LETTER_SORTS = {"wff", "ab0", "ab00", "ab000", "ab1", "ab2"}   # what may stand for a formula or function of any order
VARIABLE_SORTS = {"ind", "p1", "p2"}
bad = 0


def say(ok, what):
    global bad
    bad |= not ok
    print(("ok  " if ok else "NO  ") + what)
    return ok


def load(path):
    src = open(path, encoding="utf-8").read()
    return src, mmlib.DB(src, allow_d=True)


def frame(db, s):
    return (s.kind, text(s), tuple((h, text(db.stmts[h])) for h in s.mand), s.dvs, tuple(s.proof or ()))


def kind(s):
    if s.typecode == "Lowest":
        return "4 clause of the lowest order"
    if s.typecode != "|-":
        return "1 builds an expression"
    return {"df": "2 definition of PM", "ax": "3 primitive proposition of PM", "cmp": "5 comprehension",
            "cv": "6 judgment rule"}.get(s.label.split("-")[0], "7 UNSORTED")


def letters(db, expr):
    sort = {db.stmts[l].expr[0]: db.stmts[l].typecode for l in db.order if db.stmts[l].kind == "f"}
    return {t for t in expr if sort.get(t) in LETTER_SORTS}


def reducibility(db):
    """Check 4. Returns the assumptions that assert a predicative function exists."""
    axs = db.assertions("a")
    built = [s.label for s in axs if s.typecode in VARIABLE_SORTS]
    say(not built, f"no assumption builds a term of a sort a quantifier ranges over (ind, p1, p2) {built}")
    p_vars = {db.stmts[l].expr[0] for l in db.order if db.stmts[l].kind == "f" and db.stmts[l].typecode in ("p1", "p2")}
    exist = [s for s in axs if s.typecode == "|-" and s.expr[:3] == ["(", "ex", "("] and s.expr[4] in p_vars]
    # any other place where an assumption asserts, not under a sign or a judgment, an existence
    other = [s.label for s in axs if s.typecode == "|-" and s not in exist and "ex" in s.expr and s.expr[0] != "["]
    say(not other, f"no other assumption than those asserts an existence outside a judgment {other}")
    for s in exist:
        hyps = [db.stmts[h] for h in s.mand if db.stmts[h].kind == "e"]
        low = {t for h in hyps if h.typecode == "Lowest" for t in letters(db, h.expr)}
        free = letters(db, s.expr) - low
        say(not free, f"{s.label}: every letter in it is under a `Lowest` hypothesis"
            + (f"; NOT {sorted(free)}: this is reducibility for them" if free else ""))
    # Can a letter enter a formula under Lowest? By a clause, or by a judgment one of whose sides has a letter the
    # other lacks. Letters that a hypothesis mentions together count as one letter here (cv-trans: its two sides have
    # different letters, linked by its hypotheses). So "on one side only", printed below, is said of such groups of letters.
    for s in axs:
        hyps = [db.stmts[h] for h in s.mand if db.stmts[h].kind == "e"]
        if s.typecode == "Lowest":
            under = set().union(*[letters(db, h.expr) for h in hyps] or [set()])
            if letters(db, s.expr) - under:
                say(False, f"{s.label}: brings in the letter {sorted(letters(db, s.expr) - under)}")
    unbalanced = []
    for s in axs:
        if s.typecode != "|-" or s.expr[0] != "[":
            continue
        link = {}

        def root(t):
            while link.get(t, t) != t:
                t = link[t]
            return t
        for h in s.mand:
            if db.stmts[h].kind == "e":
                ls = sorted(letters(db, db.stmts[h].expr))
                for t in ls[1:]:
                    link[root(t)] = root(ls[0])
        cut = s.expr.index("=Df")
        a, b = ({root(t) for t in letters(db, side)} for side in (s.expr[:cut], s.expr[cut:]))
        if a != b:
            unbalanced.append(s.label)
    say(not unbalanced, f"no judgment rule or definition has a letter on one side only {unbalanced}")
    return [s.label for s in exist]


def main(old, new, compr, out):
    os.makedirs(out, exist_ok=True)
    (ns, ndb), (cs, cdb) = load(new), load(compr)
    if old != "-":
        os_ = load(old)[0]
        print("-- 1. the two pm-ramified.mm files")
        say(os_ != ns, "the two files differ as text")
        a, b = mmlib.tokens(os_), mmlib.tokens(ns)
        say(a == b, f"with comments removed they are the same: {len(a)} and {len(b)} tokens")

    print("-- 2. pm-ramified-compr.mm against pm-ramified.mm")
    gone = [l for l in ndb.order if l not in cdb.stmts and ndb.stmts[l].kind in ("a", "p")]
    added = [l for l in cdb.order if l not in ndb.stmts and cdb.stmts[l].kind in ("a", "p")]
    say(gone == GONE or sorted(gone) == sorted(GONE), f"gone: {' '.join(gone)}")
    same = [l for l in cdb.order if l in ndb.stmts and cdb.stmts[l].kind in ("a", "p")]
    diff = [l for l in same if frame(cdb, cdb.stmts[l]) != frame(ndb, ndb.stmts[l])]
    say(not diff, f"{len(same)} assumptions and theorems are in both, each with the same hypotheses, statement, $d and proof {diff}")
    say(set(cdb.consts) - set(ndb.consts) == {"Lowest"} and set(cdb.vars) == set(ndb.vars), "the one new symbol is the typecode Lowest")
    new_a = [l for l in added if cdb.stmts[l].kind == "a"]
    new_p = [l for l in added if cdb.stmts[l].kind == "p"]
    print(f"    new assumptions ({len(new_a)}): {' '.join(new_a)}\n    new theorems ({len(new_p)}): {' '.join(new_p)}")

    print("-- 3. the assumptions of pm-ramified-compr.mm, sorted")
    axs, thms = cdb.assertions("a"), cdb.assertions("p")
    direct, clo, _ = closures(cdb)
    _, nclo, _ = closures(ndb)
    use = collections.Counter(x for t in clo for x in clo[t])
    nuse = collections.Counter(x for t in nclo for x in nclo[t])
    kinds = {s.label: kind(s) for s in axs}
    with open(os.path.join(out, "assumptions-sorted.tsv"), "w") as f:
        print("kind\tlabel\thypotheses\tstatement\tdisjoint pairs\ttheorems resting on it", file=f)
        for s in sorted(axs, key=lambda s: (kinds[s.label], s.seq)):
            print(kinds[s.label][2:], s.label, " ; ".join(text(cdb.stmts[h]) for h in s.mand if cdb.stmts[h].kind == "e"),
                  text(s), ", ".join(sorted(" ".join(sorted(d)) for d in s.dvs)), use[s.label], sep="\t", file=f)
    n = collections.Counter(kinds.values())
    for k in sorted(n):
        print(f"    {k[2:]}: {n[k]}")
    say("7 UNSORTED" not in n, "every assumption falls in one of the six kinds")

    print("-- 4. reducibility in pm-ramified-compr.mm")
    exist = reducibility(cdb)
    say(exist == ["cmp-1", "cmp-2"], f"the assumptions that assert that a predicative function exists: {exist}")
    s1, s2 = cdb.stmts["cmp-1"], ndb.stmts["ax-12.1"]
    put = " ".join(s2.expr).replace(" ph ", " ( \\ x . p ) ").split()
    say(put == s1.expr, "cmp-1's conclusion is ax-12.1's with ( \\ x . p ) put for ph: it is *12.1 kept to formulas under Lowest")

    print("-- 5. what docs/PM_RAMIFIED.md counts and lists")
    na = ndb.assertions("a")
    asserts = [s for s in na if s.typecode == "|-"]
    say((len(na), len(na) - len(asserts), len(asserts)) == (110, 35, 75), "pm-ramified.mm: 110 assumptions, 35 build, 75 assert")
    pre = collections.Counter(s.label.split("-")[0] for s in asserts)
    say((pre["ax"], pre["df"], pre["cv"]) == (14, 17, 44), f"of the 75: 14 primitive propositions, 17 definitions, 44 judgment rules {dict(pre)}")
    pairs = sum(len(s.dvs) for s in na)
    say(pairs == 83, f"the assumptions of pm-ramified.mm have 83 $d pairs (counted {pairs}, among variables in the statement or its hypotheses)")
    un = {s.label for s in na if not nuse[s.label] and s.typecode == "|-"}
    eleven = set("cv-beta0 cv-bsh0 cv-ball01 cv-beta1 cv-ball11 cv-bsh1 cv-eta1 cv-bap2b cv-bap3b cv-bap3c cv-bap3d".split())
    say(un == eleven | {"df-fiff-p1"}, f"pm-ramified.mm, asserted and used by no proof: the 11 rules listed and df-fiff-p1 {sorted(un ^ (eleven | {'df-fiff-p1'}))}")
    uc = {s.label for s in axs if not use[s.label] and s.typecode in ("|-", "Lowest")}
    want = (eleven - {"cv-bap2b"}) | set("lo-or lo-conv cmp-2 df-ex-p2 cv-all-p2 cv-red-p2".split())
    say(uc == want, f"pm-ramified-compr.mm, asserted and used by no proof: the 16 the page lists {sorted(uc ^ want)}")
    say(len([s for s in axs if s.typecode in ("|-", "Lowest")]) == 81, "pm-ramified-compr.mm: 81 assumptions that assert something, clauses of Lowest included")
    say([text(s) for s in axs if s.typecode not in ("|-", "Lowest")] == [text(s) for s in na if s.typecode != "|-"],
        "pm-ramified-compr.mm adds no way to build a formula")
    # Part 6: from its first theorem on
    marks = {k: ns.index(f"$( ==== Part {k}") for k in (5, 6)}
    part6 = [s.label for s in ndb.assertions("p") if re.search(r"\s%s\s+\$p\s" % re.escape(s.label), ns[marks[6]:])]
    before = len(ndb.assertions("p")) - len(part6)
    say(len(part6) == 152 and before == 207, f"pm-ramified.mm: Part 6 has {len(part6)} theorems (page: 119 + 33), {before} before it (page: 193 + 5 + 9)")
    say(len([l for l in part6 if l in cdb.stmts]) == 149, "149 of those 152 are in pm-ramified-compr.mm")
    red = sorted(t for t in nclo if nclo[t] & {"ax-12.1", "ax-12.11"})
    say(red == ["q12_1", "q12_11", "q13_101"], f"pm-ramified.mm, theorems resting on *12.1 or *12.11: {' '.join(red)}")
    part7 = {l for l in new_a}
    rest = [t for t in new_p if clo[t] & part7]
    ten = "c13.101 c13.12 c13.101-left c13.101-right c13.101-both c13.101-all c13.12-all c13.12-all-p1 c13.12-ident c13.16".split()
    say(rest == ten and all(not clo[s.label] & part7 for s in thms if s.label not in ten),
        f"theorems resting on Part 7: the ten of the page's table and no other ({len(rest)} of {len(thms)})")
    say(all("cmp-1" in clo[t] for t in ten), "each of the ten rests on cmp-1")
    say([t for t in clo if "lo-all" in clo[t]] == ["c13.101-all"], f"lo-all: used by {[t for t in clo if 'lo-all' in clo[t]]}")
    ident = [s.label for s in axs if s.typecode == "|-" and "=" in s.expr]
    say(ident == ["df-ident"], f"assumptions that assert something and mention identity: {ident}")
    with open(os.path.join(out, "new-theorems.tsv"), "w") as f:
        print("theorem\thypotheses\tstatement\tPart 7 assumptions it rests on\tcites", file=f)
        for t in new_p:
            s = cdb.stmts[t]
            print(t, " ; ".join(text(cdb.stmts[h]) for h in s.mand if cdb.stmts[h].kind == "e") or "-", text(s),
                  " ".join(l for l in new_a if l in clo[t]) or "-", " ".join(sorted(direct[t] & set(new_a + new_p + ["ax-12.1"]))) or "-", sep="\t", file=f)
    print(f"comprehension_audit 0.1.1: {'SOMETHING IS NOT AS STATED' if bad else 'every check ok'}")
    return int(bad)


def self_test(compr, new):
    """Check 4 must say NO on each planted file, and on pm-ramified.mm itself, whose ax-12.1 is reducibility."""
    global bad
    src, missed = open(compr, encoding="utf-8").read(), []
    plants = {"none": "", "letter clause": "\nzz $a Lowest ( ph x ) $.\n", "unguarded": "\n${ $d f! p $. cmp-zz $a |- ( ex ( \\ f! . ( fiff ( \\ x . p ) ( \\ x . ( f! x ) ) ) ) ) $. $}\n",
              "letter by judgment": "\ncv-zz $a |- [ ( f! x ) =Df ( ph x ) ] $.\n", "term of sort p1": "\ntzz $a p1 ( \\ x . p ) $.\n",
              "existence under an implication": "\nax-zz $a |- ( p -> ( ex ( \\ f! . ( fiff ph ( \\ x . ( f! x ) ) ) ) ) ) $.\n"}
    for name, add in list(plants.items()) + [("pm-ramified.mm", None)]:
        bad = 0
        print(f"-- self-test: {name}")
        reducibility(mmlib.DB(src + add if add is not None else open(new, encoding="utf-8").read(), allow_d=True))
        if bool(bad) != (name != "none"):
            missed.append(name)
    print(f"self-test: {len(plants) + 1} cases, wrong on {missed}")
    return int(bool(missed))


if __name__ == "__main__":
    if sys.argv[1] == "--self-test":
        sys.exit(self_test(*sys.argv[2:4]))
    sys.exit(main(*sys.argv[1:5]))
