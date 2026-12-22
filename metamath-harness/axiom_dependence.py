#!/usr/bin/env python3
"""axiom_dependence.py 0.1.0 (2026-12-22): which $a statements the theorems of a Metamath file rest on (one that mmlib.py can read: no file inclusion).

usage: axiom_dependence.py DB_MM OUT_DIR [--roots FILE [--strip PREFIX]] [--focus LABEL ...]
                           [--metamath EXE] [--knife EXE]

The general form of axiom_audit.py, which knows pm.mm's 21 assumptions by their text. This one knows no
file: it sorts the $a statements by typecode (`|-` asserts, any other is listed as "builds expressions") and by the
label's part before the first `-` , and does not say whose they are or whether they are true. A file with a second
judgment beside `|-` is listed wrongly there: of the 41 that pm-ramified-compr.mm has under "builds expressions", 35 do,
and six are clauses that assert that a formula is of the lowest order (`Lowest`).
--roots names the theorems reported on (one per line, `#` comments; PREFIX is removed); default: every $p.
--focus names assumptions to follow: which theorems rest on each, which cite it in their own proof, and one
chain of citations from each root down to it.
Cross-checks, each over every $p: metamath.exe `show trace_back L /axioms` against the whole list, and
metamath-knife -X, which lists only labels starting `ax-`, against that part.
Writes OUT_DIR/{assumptions,per-theorem,focus}.tsv and prints a summary. Exit 1 if a cross-check disagrees,
a root or focus label is missing, or a proof does not re-encode to its own letters. It checks no proof: the
verifiers do. Tests: test_mmlib_and_axiom_dependence.py. Run only inside a throwaway container.
"""
import argparse, collections, os, re, subprocess, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mmlib  # noqa: E402


def text(st):
    return " ".join([st.typecode] + st.expr)


def closures(db):
    """(direct, closure, number of proofs that re-encode): per $p, the assertions its proof cites, and the $a
    it rests on through every $p it cites. A cited $p must come earlier in the file (else KeyError)."""
    direct, closure, ok = {}, {}, 0
    for st in db.assertions("p"):
        comp = mmlib.split_compressed(st)
        ok += comp is None or mmlib.encode_nums(mmlib.decode_letters(comp[1])) == comp[1]
        d = {l for l in mmlib.used_labels(mmlib.proof_tree(db, st)) if db.stmts[l].kind in "ap"}
        direct[st.label] = d
        closure[st.label] = set().union(*[{l} if db.stmts[l].kind == "a" else closure[l] for l in d]) if d else set()
    return direct, closure, ok


def chain(direct, closure, lab, goal):
    """One chain of citations from the theorem `lab` to the assumption `goal`, or None."""
    if goal not in closure[lab]:
        return None
    out = [lab]
    while goal not in direct[lab]:
        lab = next(l for l in sorted(direct[lab]) if goal in closure.get(l, ()))
        out.append(lab)
    return out + [goal]


def metamath_traces(exe, path, thms, out):
    cmds = [f'read "{path}"', "set width 99999"] + [f"show trace_back {t} /axioms" for t in thms] + ["quit"]
    log = subprocess.run([exe] + cmds, capture_output=True, text=True).stdout
    open(os.path.join(out, "metamath-trace-back.txt"), "w").write(log)
    mm = {m[1]: set(m[2].split()) - {"(None)"} for m in re.finditer(
        r'Statement "([^"]+)" assumes the following axioms \(\$a statements\):\n((?:  .*\n?)*)', log)}
    mm.update({m[1]: set() for m in re.finditer(r'Statement "([^"]+)" assumes no axioms', log)})
    return mm


def knife_uses(exe, path, out):
    f = os.path.join(out, "knife-axiom-use.txt")
    r = subprocess.run([exe, path, "-X", f], capture_output=True, text=True)
    if r.returncode or not os.path.exists(f):
        print(f"metamath-knife -X failed, rc={r.returncode}: {(r.stdout + r.stderr).strip()[:600]}")
        return {}
    pairs = [line.partition(":") for line in open(f, encoding="utf-8")]
    return {a.strip(): set(b.split()) for a, sep, b in pairs if sep}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("db"); ap.add_argument("out")
    ap.add_argument("--roots"); ap.add_argument("--strip", default="")
    ap.add_argument("--focus", nargs="*", default=[])
    ap.add_argument("--metamath"); ap.add_argument("--knife")
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    db = mmlib.DB(open(a.db, encoding="utf-8").read(), allow_d=True)
    axs, thms = db.assertions("a"), [s.label for s in db.assertions("p")]
    direct, closure, ok = closures(db)
    bad = 0
    print(f"{len(axs)} assumptions, {len(thms)} theorems; compressed-proof round trip {ok} of {len(thms)}")
    bad |= ok != len(thms)
    roots = thms
    if a.roots:
        lines = [l.strip() for l in open(a.roots, encoding="utf-8")]
        roots = [l.removeprefix(a.strip) for l in lines if l and not l.startswith("#")]
        gone = [r for r in roots if r not in closure]
        print(f"roots: {len(roots)} named ({len(set(roots))} distinct), {len(roots) - len(gone)} are theorems of the file"
              + (f"; MISSING {gone}" if gone else ""))
        bad |= bool(gone) or len(set(roots)) != len(roots)
        roots = [r for r in roots if r in closure]

    def cls(s):
        return s.label.split("-")[0] + "-" if s.typecode == "|-" and "-" in s.label else (
            "asserts, no prefix" if s.typecode == "|-" else "builds expressions")
    kinds = {s.label: cls(s) for s in axs}
    use_all, use_roots = collections.Counter(), collections.Counter()
    for t in thms:
        use_all.update(closure[t])
    for t in roots:
        use_roots.update(closure[t])
    with open(os.path.join(a.out, "assumptions.tsv"), "w") as f:
        print("label\tkind\thypotheses\tstatement\tdisjoint pairs\troots resting on it\ttheorems resting on it", file=f)
        for s in axs:
            hyps = " ; ".join(text(db.stmts[h]) for h in s.mand if db.stmts[h].kind == "e")
            dv = ", ".join(sorted(" ".join(sorted(d)) for d in s.dvs))
            print(s.label, kinds[s.label], hyps, text(s), dv, use_roots[s.label], use_all[s.label], sep="\t", file=f)
    order = sorted(set(kinds.values()))
    with open(os.path.join(a.out, "per-theorem.tsv"), "w") as f:
        print("theorem", "statement", *order, sep="\t", file=f)
        for t in roots:
            print(t, text(db.stmts[t]), *[" ".join(s.label for s in axs if s.label in closure[t] and kinds[s.label] == k)
                                          or "-" for k in order], sep="\t", file=f)
    for k in order:
        ls = [s.label for s in axs if kinds[s.label] == k]
        print(f"  {k}: {len(ls)}; used by some root {sum(use_roots[l] > 0 for l in ls)}; used by no theorem "
              f"{sum(not use_all[l] for l in ls)}: {' '.join(l for l in ls if not use_all[l]) or '-'}")
    with open(os.path.join(a.out, "focus.tsv"), "w") as f:
        print("assumption\ttheorem\tis a root\tcites it itself\tone chain", file=f)
        for g in a.focus:
            if g not in kinds:
                print(f"focus {g}: NOT AN ASSUMPTION OF THE FILE"); bad = 1; continue
            on = [t for t in thms if g in closure[t]]
            for t in on:
                print(g, t, "yes" if t in roots else "no", "yes" if g in direct[t] else "no",
                      " > ".join(chain(direct, closure, t, g)), sep="\t", file=f)
            print(f"focus {g}: {text(db.stmts[g])}\n  rest on it: {len(on)} theorems ({' '.join(on) or '-'}), "
                  f"{sum(t in roots for t in on)} of them roots")
    if a.metamath:
        mm = metamath_traces(a.metamath, a.db, thms, a.out)
        diff = [t for t in thms if mm.get(t) != closure[t]]
        print(f"metamath.exe trace_back: read for {len(mm)}; equal for {len(thms) - len(diff)} of {len(thms)} {diff[:5]}")
        bad |= bool(diff)
    if a.knife:
        kn = knife_uses(a.knife, a.db, a.out)
        diff = [t for t in thms if kn.get(t) != {l for l in closure[t] if l.startswith("ax-")}]
        print(f"metamath-knife -X (ax- labels only): read for {len(kn)}; equal for {len(thms) - len(diff)} of {len(thms)} {diff[:5]}")
        bad |= bool(diff)
    print(f"axiom_dependence 0.1.0: {'SOMETHING DISAGREES' if bad else 'OK'}")
    return int(bad)


if __name__ == "__main__":
    sys.exit(main())
