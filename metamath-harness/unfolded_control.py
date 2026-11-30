#!/usr/bin/env python3
"""unfolded_control.py 0.1.0 (2026-11-29): one defective copy of the unfolded database, the negative
control for it (every verifier must reject it, as they accept the unfolded database itself).

usage: unfolded_control.py PM_UNFOLDED_MM OUT_MM
The defect is m1's: in t2_03's proof, ax-perm (*1.4) replaced by ax-add (*1.3). Run only inside a
throwaway container.
"""
import os, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mmlib  # noqa: E402

src, out = sys.argv[1:3]
SRC = open(src, encoding="utf-8").read()
db = mmlib.DB(SRC)
labels, letters = mmlib.split_compressed(db.stmts["t2_03"])
labels = list(labels)
assert "ax-perm" in labels and db.stmts["ax-perm"].mand == db.stmts["ax-add"].mand
labels[labels.index("ax-perm")] = "ax-add"
a, b = mmlib.proof_span(SRC, "t2_03")
open(out, "w", encoding="utf-8").write(SRC[:a] + mmlib.format_compressed(labels, letters) + SRC[b:])
print("unfolded_control: wrote", out, "(t2_03: ax-perm replaced by ax-add)")
