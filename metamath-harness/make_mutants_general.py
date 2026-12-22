#!/usr/bin/env python3
"""make_mutants_general.py 0.2.0 (2026-12-22; 0.2.0 adds --swap): altered copies of a Metamath file.

The file must be one that mmlib.py can read (no file inclusion), and the proofs altered must be compressed. The script
stops with an error where a theorem named has no place for a fault.

usage: make_mutants_general.py DB_MM OUT_DIR --target LABEL --hyp-target LABEL [--symbols OLD NEW]
         [--drop-dv LABEL:VAR:VAR ...] [--swap TAG:THEOREM:OLD:NEW ...]
         [--remove TAG:EXPECT:THEOREM:LABEL,LABEL ...] [--append TAG:EXPECT:THEOREM:FILE ...]

make_mutants.py names pm.mm's own theorems; this one takes the theorem to alter. At --target: g1 a cited
assertion replaced by another of the same typecode and the same pattern of hypotheses, g3 the first OLD of its statement made
NEW, g4 the first step that cites an assertion deleted, g5 the first use of a variable replaced by another of
its sort, g6 another theorem's proof pasted in (one with the same mandatory hypotheses; if --target has none before it, the
fault is made in the last earlier theorem that has one with another conclusion, and the manifest names it). At --hyp-target: g2
its first two $e exchanged in the proof. All must be rejected. --drop-dv deletes one `$d VAR VAR $.` written
in the innermost block around LABEL, whose proof must need it (must be rejected). --swap makes a proof cite NEW wherever it cited OLD (must be rejected). --remove deletes statements
whole; --append adds a file's text at the end; their expected verdict is the caller's: a copy may still be valid.
Every edit must change the file, or this stops. Prints the manifest make_mutants.py prints. Tests: the run
itself, where each verifier must reject each fault. Run only inside a throwaway container.
"""
import argparse, os, re, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mmlib  # noqa: E402

ap = argparse.ArgumentParser()
ap.add_argument("db"); ap.add_argument("out")
ap.add_argument("--target", required=True); ap.add_argument("--hyp-target", required=True)
ap.add_argument("--symbols", nargs=2, default=["->", "<->"])
for o in ("--drop-dv", "--swap", "--remove", "--append"):
    ap.add_argument(o, nargs="*", default=[])
a = ap.parse_args()
os.makedirs(a.out, exist_ok=True)
SRC = open(a.db, encoding="utf-8").read()
db = mmlib.DB(SRC, allow_d=True)
manifest = []


def write(tag, text, expect, thm, what):
    if text == SRC:
        sys.exit(f"{tag}: the copy is identical to the original")
    open(os.path.join(a.out, tag + ".mm"), "w", encoding="utf-8").write(text)
    manifest.append((tag, expect, thm, what))


def with_proof(label, labels, nums):
    i, j = mmlib.proof_span(SRC, label)
    return SRC[:i] + mmlib.format_compressed(labels, mmlib.encode_nums(nums)) + SRC[j:]


def shape(s):
    """What a proof step needs of an assertion: the sort of each floating hypothesis, each $e, its typecode."""
    return tuple(db.stmts[h].typecode if db.stmts[h].kind == "f" else "e" for h in s.mand), s.typecode


T = a.target
st = db.stmts[T]
labels, letters = mmlib.split_compressed(st)
labels, nums = list(labels), mmlib.decode_letters(letters)
m = len(st.mand)

swap = next(((l, s.label) for l in labels if db.stmts[l].kind in "ap" and db.stmts[l].typecode == "|-"
             for s in db.assertions() if s.seq < st.seq and s.label != l and s.expr != db.stmts[l].expr
             and s.label not in labels and shape(s) == shape(db.stmts[l])), None) or sys.exit("g1: no candidate")
write("g1-wrong-label", with_proof(T, [swap[1] if l == swap[0] else l for l in labels], nums), "reject", T,
      f"label list: {swap[0]} replaced by {swap[1]}")

h = db.stmts[a.hyp_target]
hl, hn = mmlib.split_compressed(h)
hn = mmlib.decode_letters(hn)
i, j = [k + 1 for k, l in enumerate(h.mand) if db.stmts[l].kind == "e"][:2]
assert i in hn and j in hn
write("g2-swapped-hypotheses", with_proof(h.label, list(hl), [j if n == i else i if n == j else n for n in hn]),
      "reject", h.label, f"proof: {h.mand[i - 1]} and {h.mand[j - 1]} exchanged")

i, j = mmlib.statement_span(SRC, T)
old, new = (f" {s} " for s in a.symbols)
write("g3-statement-symbol", SRC[:i] + SRC[i:j].replace(old, new, 1) + SRC[j:], "reject", T,
      f"statement: the first{old}made{new}".rstrip())

k = next(k for k, n in enumerate(nums) if m < n <= m + len(labels) and db.stmts[labels[n - m - 1]].kind in "ap")
write("g4-deleted-step", with_proof(T, labels, nums[:k] + nums[k + 1:]), "reject", T,
      f"proof: the first step citing {labels[nums[k] - m - 1]} deleted")

k, other = next((k, q + 1) for k, n in enumerate(nums) if 0 < n <= m and db.stmts[st.mand[n - 1]].kind == "f"
                for q, l in enumerate(st.mand) if q + 1 != n and db.stmts[l].typecode == db.stmts[st.mand[n - 1]].typecode)
write("g5-float-mismatch", with_proof(T, labels, nums[:k] + [other] + nums[k + 1:]), "reject", T,
      f"proof: the first use of {st.mand[nums[k] - 1]} replaced by {st.mand[other - 1]}")

src = next((s for s in db.assertions("p") if s.seq < st.seq and s.mand == st.mand), None)
dst = T
if src is None:         # no theorem has the target's hypotheses: paste between the last two that share theirs
    ps = [s for s in db.assertions("p") if s.seq < st.seq]
    src, dst = next((x, y.label) for y in reversed(ps) for x in ps if x.seq < y.seq and x.mand == y.mand and x.expr != y.expr)
i, j = mmlib.proof_span(SRC, src.label)
p, q = mmlib.proof_span(SRC, dst)
write("g6-proof-pasted", SRC[:p] + SRC[i:j] + SRC[q:], "reject", dst, f"proof of {src.label} put under {dst}")

for n, spec in enumerate(a.drop_dv, 7):
    lab, x, y = spec.split(":")
    at = mmlib.statement_span(SRC, lab)[0]
    b = SRC.rindex("${", 0, at)
    assert "$}" not in re.sub(r"\$\(.*?\$\)", "", SRC[b:at], flags=re.S)
    block, c = re.subn(r"\$d\s+(?:%s\s+%s|%s\s+%s)\s+\$\." % (*map(re.escape, (x, y)), *map(re.escape, (y, x))), "", SRC[b:at])
    assert c == 1, f"{spec}: {c} such $d"
    write(f"g{n}-missing-dv-{lab}", SRC[:b] + block + SRC[at:], "reject", lab, f"$d {x} {y} deleted from {lab}'s block")

for spec in a.swap:
    tag, lab, old, new = spec.split(":")
    ls, ln = mmlib.split_compressed(db.stmts[lab])
    assert old in ls and new not in ls and db.stmts[new].seq < db.stmts[lab].seq, spec
    write(tag, with_proof(lab, [new if l == old else l for l in ls], mmlib.decode_letters(ln)), "reject", lab,
          f"label list: {old} replaced by {new}")

for spec in a.remove:
    tag, want, thm, labs = spec.split(":")
    t = SRC
    for l in labs.split(","):
        t, c = re.subn(r"(?<=\s)%s\s+\$[ap]\s[^$]*(?:\$=[^$]*)?\$\." % re.escape(l), "", t)
        assert c == 1, f"{tag}: {l}: {c} statements"
    write(tag, t, want, thm, f"statements removed: {labs}")

for spec in a.append:
    tag, want, thm, f = spec.split(":")
    write(tag, SRC + "\n" + open(f, encoding="utf-8").read(), want, thm, f"added at the end: {os.path.basename(f)}")

print("BEGIN-MUTANTS")
print("tag\texpected\ttheorem\twhat")
for row in manifest:
    print("\t".join(row))
print("END-MUTANTS")
