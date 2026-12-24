/-
SPDX-License-Identifier: MIT OR Apache-2.0
RecursiveStructure.lean 0.1.0 (2026-12-23): a structure with a recursive field, whose recursor's premise has three binders for two fields. Exported by lean4export (cd26dd8, Lean 4.36.0) as rs-right.ndjson,
the declarations `other`, `W.a` and `W.w`. rs-rec-is-proj.ndjson is that file with one theorem more, written by hand (README.md).
-/
inductive E : Type
inductive N : Type | z : N | s (n : N) : N
structure W : Type where
  a : (E → N) → N
  w : E → W
def other : W → N := fun _ => N.z
