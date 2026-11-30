#!/usr/bin/env python3
"""unfold_db.py 0.1.0 (2026-11-29): pm.mm with every definition unfolded, so the verifiers check
argument (A) of the companion project's docs/PM_MM.md instead of anyone taking it on trust.

usage: unfold_db.py PM_MM OUT_MM

Written for this audit. The output database has only ~ and v (wn, wo), PM's rule *1.1 and its five
primitive propositions *1.2-*1.6, all written with p -> q unfolded to ( -. p \\/ q ) by *1.01:
no ->, /\\, <->, no judgment [ A =Df B ], no df- and no cv- statement. Each $p and $e of pm.mm is
restated with ->, /\\, <-> unfolded by *1.01, *3.01, *4.01, and each proof is translated step for
step: a syntax step for ->, /\\, <-> becomes the ~/v steps of its unfolding; a cv-mp step is
replaced by the proof of its first premise (its formula and its conclusion have the same
unfolding: checked here, and again by every verifier, since the statements are not taken from the
translated proofs); every other step is kept. The translation stops if any other judgment, df- or
cv- step is reached outside a dropped cv-mp premise (so it also checks that no ax- step and no
cited theorem is instantiated with a judgment). The translator is not trusted for derivability:
a translated proof that does not prove its restated statement makes a verifier reject. A
different valid proof of that statement would pass, so step-for-step correspondence with pm.mm's
proof is not checked by the verifiers. Trusted: the unfolding of the statements (function
`unfold`) and the eight $a statements written below. Run only inside a throwaway container.
"""
import os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mmlib  # noqa: E402

src_path, out_path = sys.argv[1:3]
SRC = open(src_path, encoding="utf-8").read()
db = mmlib.DB(SRC)
VARS = set(db.vars)


# ---- formulas: parse a statement's token list, unfold, print
def parse(toks):
    pos = 0

    def f():
        nonlocal pos
        t = toks[pos]; pos += 1
        if t == "-.":
            return ("-.", f())
        if t == "(":
            a = f(); op = toks[pos]; pos += 1; b = f()
            assert toks[pos] == ")", toks; pos += 1
            return (op, a, b)
        if t == "[":
            a = f(); assert toks[pos] == "=Df"; pos += 1; b = f()
            assert toks[pos] == "]"; pos += 1
            return ("Df", a, b)
        assert t in VARS, t
        return t

    r = f()
    assert pos == len(toks), toks
    return r


def unfold(x):
    if isinstance(x, str):
        return x
    if x[0] == "-.":
        return ("-.", unfold(x[1]))
    if x[0] == "Df":
        raise SystemExit("a statement contains a judgment")
    a, b = unfold(x[1]), unfold(x[2])
    if x[0] == "\\/":
        return ("\\/", a, b)
    if x[0] == "->":
        return ("\\/", ("-.", a), b)
    if x[0] == "/\\":
        return ("-.", ("\\/", ("-.", a), ("-.", b)))
    if x[0] == "<->":
        return unfold(("/\\", ("->", x[1], x[2]), ("->", x[2], x[1])))
    raise SystemExit(f"unknown connective {x[0]}")


def show(x):
    if isinstance(x, str):
        return x
    if x[0] == "-.":
        return "-. " + show(x[1])
    return f"( {show(x[1])} {x[0]} {show(x[2])} )"


def ustmt(st):
    return st.typecode + " " + show(unfold(parse(st.expr)))


# ---- proofs
N = mmlib.Node
KEEP = {"wn", "wo", "ax-mp", "ax-taut", "ax-add", "ax-perm", "ax-assoc", "ax-sum"}
memo, fmemo = {}, {}


def formula(n):  # the formula a translated syntax node builds
    k = id(n)
    if k not in fmemo:
        if n.label == "wn":
            fmemo[k] = ("-.", formula(n.kids[0]))
        elif n.label == "wo":
            fmemo[k] = ("\\/", formula(n.kids[0]), formula(n.kids[1]))
        elif db.stmts[n.label].kind == "f":
            fmemo[k] = db.varof[n.label]
        else:
            raise SystemExit(f"not a syntax node: {n.label}")
    return fmemo[k]


def tr(n, ctx):
    k = id(n)
    if k in memo:
        return memo[k]
    lab, s = n.label, db.stmts[n.label]
    if s.kind in ("f", "e"):
        r = n
    elif lab == "wi":
        a, b = tr(n.kids[0], ctx), tr(n.kids[1], ctx)
        r = N("wo", [N("wn", [a]), b])
    elif lab == "wa":
        a, b = tr(n.kids[0], ctx), tr(n.kids[1], ctx)
        r = N("wn", [N("wo", [N("wn", [a]), N("wn", [b])])])
    elif lab == "wb":
        a, b = tr(n.kids[0], ctx), tr(n.kids[1], ctx)
        ab, ba = N("wo", [N("wn", [a]), b]), N("wo", [N("wn", [b]), a])
        r = N("wn", [N("wo", [N("wn", [ab]), N("wn", [ba])])])
    elif lab == "cv-mp":
        fa, fb = tr(n.kids[0], ctx), tr(n.kids[1], ctx)
        if formula(fa) != formula(fb):
            raise SystemExit(f"{ctx}: a cv-mp joins two formulas with different unfoldings: "
                             f"{show(formula(fa))} / {show(formula(fb))}")
        r = tr(n.kids[2], ctx)
    elif lab in KEEP or s.kind == "p":
        r = N(lab, [tr(c, ctx) for c in n.kids])
    else:
        raise SystemExit(f"{ctx}: step {lab} reached outside a dropped cv-mp premise")
    memo[k] = r
    return r


def compress(root, mand):
    """Compressed proof letters for the tree ROOT (shared nodes saved with Z)."""
    refs, seen, todo = {}, set(), [root]
    while todo:
        x = todo.pop()
        refs[id(x)] = refs.get(id(x), 0) + 1
        if id(x) in seen:
            continue
        seen.add(id(x)); todo.extend(x.kids)
    labels = []
    for lab in sorted({x for x in collect(root)} - set(mand), key=lambda l: (db.stmts[l].kind != "f", db.stmts[l].seq)):
        labels.append(lab)
    m, L = len(mand), len(labels)
    num = {l: i + 1 for i, l in enumerate(mand)}
    num.update({l: m + i + 1 for i, l in enumerate(labels)})
    saved, out = {}, []
    stack = [(root, False)]
    while stack:  # post-order, iteratively
        x, done = stack.pop()
        if id(x) in saved:
            out.append(saved[id(x)]); continue
        if not done and x.kids:
            stack.append((x, True))
            for c in reversed(x.kids):
                stack.append((c, False))
            continue
        out.append(num[x.label])
        if refs[id(x)] > 1 and x.kids:
            out.append(0); saved[id(x)] = m + L + len(saved) + 1
    return labels, mmlib.encode_nums(out)


def collect(root):
    seen, labs, todo = set(), set(), [root]
    while todo:
        x = todo.pop()
        if id(x) in seen:
            continue
        seen.add(id(x)); labs.add(x.label); todo.extend(x.kids)
    return labs


# A saved step that is a leaf (a hypothesis) is never saved: it is re-pushed by its number.
# The post-order above marks a node done the first time it is emitted, so a shared subtree
# reached again is emitted as its saved number (a node is saved only when it has children).

lines = ["$( pm-unfolded.mm: pm.mm with every definition unfolded, written by unfold_db.py 0.1.0",
         "   (metamath-harness/ of proof-checking-across-foundations). Only ~ and v,",
         "   PM's *1.1 and *1.2-*1.6 with p -> q written as ( -. p \\/ q ) (*1.01). $)",
         "$c ( ) -. \\/ wff |- $.",
         "$v " + " ".join(db.vars) + " $."]
for lab in db.order:  # pm.mm declares every $f at the top level, before any assertion
    st = db.stmts[lab]
    if st.kind == "f":
        lines.append(f"{st.label} $f {st.typecode} {' '.join(st.expr)} $.")
lines += ["wn $a wff -. p $.", "wo $a wff ( p \\/ q ) $."]
base = {}
for lab in ["ax-mp", "ax-taut", "ax-add", "ax-perm", "ax-assoc", "ax-sum"]:
    st = db.stmts[lab]
    es = [db.stmts[h] for h in st.mand if db.stmts[h].kind == "e"]
    if es:
        lines.append("${")
        lines += [f"  {e.label} $e {ustmt(e)} $." for e in es]
        lines.append(f"  {lab} $a {ustmt(st)} $.")
        lines.append("$}")
    else:
        lines.append(f"{lab} $a {ustmt(st)} $.")
    base[lab] = ustmt(st)

n_thm = 0
for st in db.assertions("p"):
    memo.clear(); fmemo.clear()  # keyed by id(): only valid while this theorem's trees are alive
    tree = mmlib.proof_tree(db, st)
    t = tr(tree, st.label)
    labels, letters = compress(t, st.mand)
    es = [db.stmts[h] for h in st.scope_e]
    body = f"{st.label} $p {ustmt(st)} $={mmlib.format_compressed(labels, letters, indent='  ' * (2 if es else 1))}$."
    if es:
        lines.append("${")
        lines += [f"  {e.label} $e {ustmt(e)} $." for e in es]
        lines.append("  " + body)
        lines.append("$}")
    else:
        lines.append(body)
    n_thm += 1
open(out_path, "w", encoding="utf-8").write("\n".join(lines) + "\n")
print("unfolded base:")
for lab, s in base.items():
    print(f"  {lab}: {s}")
print(f"unfold_db: wrote {out_path}: {n_thm} theorems; $a statements: wn wo " + " ".join(base))
