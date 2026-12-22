#!/usr/bin/env python3
"""make_mutants.py 0.1.1 (2026-12-22): defective copies of pm.mm, each with one kind of defect.

usage: make_mutants.py PM_MM OUT_DIR

Written for this audit, independently of the companion project's `pm_mm.py plant`. Each mutant changes one
place of the source text (a proof or a statement) and keeps the file well formed, so a verifier
that rejects it has to find the defect in the logic, not in the syntax. Writes OUT_DIR/<tag>.mm and
prints a manifest (tag, expected verdict, theorem, what changed). One extra file, d1-false-scaffold,
is EXPECTED TO BE ACCEPTED: it adds a false scaffolding rule and proves a contradiction of *2.11
with it, to show what "all six accept" cannot see. Run only inside a throwaway container.
"""
import os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mmlib  # noqa: E402

src_path, out = sys.argv[1:3]
os.makedirs(out, exist_ok=True)
SRC = open(src_path, encoding="utf-8").read()
db = mmlib.DB(SRC, allow_d=True)  # 0.1.1: also for a file with $d that contains pm.mm (pm-ramified.mm)
manifest = []


def write(tag, text, expect, thm, what):
    if text == SRC:
        raise SystemExit(f"{tag}: the mutant is identical to the original")
    open(os.path.join(out, tag + ".mm"), "w", encoding="utf-8").write(text)
    manifest.append((tag, expect, thm, what))


def with_proof(label, labels, nums):
    a, b = mmlib.proof_span(SRC, label)
    return SRC[:a] + mmlib.format_compressed(labels, mmlib.encode_nums(nums)) + SRC[b:]


def comp(label):
    st = db.stmts[label]
    labels, letters = mmlib.split_compressed(st)
    return st, list(labels), mmlib.decode_letters(letters)


# m1: a wrong step label. ax-perm and ax-add both take (p, q) and no hypothesis, so the proof still
# has the right shape; every step that was *1.4 now asserts *1.3's formula instead.
st, labels, nums = comp("t2_03")
assert "ax-perm" in labels and db.stmts["ax-perm"].mand == db.stmts["ax-add"].mand
labels[labels.index("ax-perm")] = "ax-add"
write("m1-wrong-label", with_proof("t2_03", labels, nums), "reject", "t2_03",
      "label list: ax-perm (*1.4) replaced by ax-add (*1.3)")

# m2: hypotheses swapped in a proof: every use of syl.1 becomes syl.2 and back.
st, labels, nums = comp("syl")
i1, i2 = st.mand.index("syl.1") + 1, st.mand.index("syl.2") + 1
assert i1 in nums and i2 in nums
nums2 = [i2 if n == i1 else i1 if n == i2 else n for n in nums]
write("m2-swapped-hypotheses", with_proof("syl", labels, nums2), "reject", "syl",
      "proof: the references to syl.1 and syl.2 exchanged")

# m3: a changed symbol in a statement. The new statement p -> (q -> (p v q)) is still a tautology,
# so a rejection shows the proof is checked against the statement, not the statement's truth.
a, b = mmlib.statement_span(SRC, "t3_2")
old = SRC[a:b]
assert old.strip() == "|- ( p -> ( q -> ( p /\\ q ) ) )", old
write("m3-statement-symbol", SRC[:a] + old.replace("/\\", "\\/") + SRC[b:], "reject", "t3_2",
      "statement: ( p /\\ q ) changed to ( p \\/ q ) (still a tautology)")

# m4: a deleted step: the first step that cites t2_04 (it proves a premise of the ax-mp) removed.
st, labels, nums = comp("t2_06")
n04 = len(st.mand) + labels.index("t2_04") + 1
k = nums.index(n04)
write("m4-deleted-step", with_proof("t2_06", labels, nums[:k] + nums[k + 1:]), "reject", "t2_06",
      "proof: the step citing t2_04 deleted")

# m5: a floating-hypothesis mismatch (pm.mm has no $d, so the disjoint-variable kind cannot be made):
# the first use of w.q in the proof replaced by w.p, so one subformula is built from the wrong variable.
st, labels, nums = comp("t2_06")
ip, iq = st.mand.index("w.p") + 1, st.mand.index("w.q") + 1
k = nums.index(iq)
write("m5-float-mismatch", with_proof("t2_06", labels, nums[:k] + [ip] + nums[k + 1:]), "reject", "t2_06",
      "proof: the first use of the floating hypothesis w.q replaced by w.p")

# m6: the proof of one theorem pasted under another's statement (same mandatory hypotheses).
assert db.stmts["t2_02"].mand == db.stmts["t2_03"].mand
a2, b2 = mmlib.proof_span(SRC, "t2_02")
a3, b3 = mmlib.proof_span(SRC, "t2_03")
write("m6-proof-pasted", SRC[:a3] + SRC[a2:b2] + SRC[b3:], "reject", "t2_03",
      "proof of t2_02 (*2.02) put under the statement of t2_03 (*2.03)")

# m7: a wrong definition cited: df-and (*3.01) replaced by df-imp (*1.01) in a proof that uses df-and.
cand = [s.label for s in db.assertions("p") if s.label not in ("t3_2",)
        and mmlib.split_compressed(s) and "df-and" in mmlib.split_compressed(s)[0]]
t7 = cand[0]
st, labels, nums = comp(t7)
labels[labels.index("df-and")] = "df-imp"
write("m7-wrong-definition", with_proof(t7, labels, nums), "reject", t7,
      "label list: df-and (*3.01) replaced by df-imp (*1.01)")

# d1: EXPECTED ACCEPT. A false scaffolding rule [ p =Df -. p ] and, from it and *2.11 (p v ~p), a
# proof of ~(p v ~p). Every step is valid in the database it is in, so every verifier must accept.
assert " ".join(db.stmts["t2_11"].expr) == "( p \\/ -. p )" and db.stmts["t2_11"].mand == ["w.p"]
extra = ("\n$( d1 (audit demo, not the companion project's): a FALSE scaffolding rule, and a contradiction proved"
         " with it. $)\ncv-bad $a |- [ p =Df -. p ] $.\n"
         "bogus $p |- -. ( p \\/ -. p ) $=\n"
         "  w.p w.p wn wo w.p w.p wn wo wn w.p t2_11 w.p w.p wn wo cv-bad cv-mp $.\n")
write("d1-false-scaffold", SRC + extra, "accept", "bogus",
      "added: cv-bad $a |- [ p =Df -. p ], and bogus $p |- -. ( p \\/ -. p ) from it and t2_11")

print("BEGIN-MUTANTS")
print("tag\texpected\ttheorem\twhat")
for row in manifest:
    print("\t".join(row))
print("END-MUTANTS")
