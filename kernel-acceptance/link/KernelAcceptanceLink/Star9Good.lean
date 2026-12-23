/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptanceLink.Star9
import KernelAcceptanceLink.Annotations
import BoundedFragmentLink.EveryFile

/-!
# ✱9 without ✱9·31: the statement of the theorem for every file, with no hypothesis

`star9_good` is `BoundedFragmentLink.Good` (`BoundedFragmentLink/EveryFile.lean`, where each clause is explained) at the
bound 3, in Mathlib's `ZFSet.{3}`, about `Star9.decls`. No program is involved: that the declarations follow con-leche's
rules (`star9_checks`), that the blocks' records agree with the blocks stored (`star9_blocks`), that the consumed
annotations are identities, and that the levels stay below 3 from every constant at level values 0 (`star9_census`,
`star9_coversZero`) are theorems Lean's kernel checked, on these very declarations.

**New against `star9_model_proved` and `star9_no_proof_of_false_proved`**: the model covers each constant at every choice of level
values at which it, and everything it is built from, uses only sorts below 3, not at those of a list; it gives different values to
closed, well-typed terms that are `Apart`, if both are within the bound; and more false statements are excluded than `∀ p : Prop, p`.
Which, and under which conditions, is in the docstring of `Good`.

**Limits**, as for the older theorems (`Star9.lean`): the bound is 3; Lean's own universes supply the model's; `String`
is swapped for `Nat`; that the list is the reading of the export file, and the cut from the formalization, are checked
outside Lean.
-/

namespace KernelAcceptanceLink

open BoundedFragmentLink ProvedCore

set_option maxHeartbeats 0 in
/-- The levels of this subject are asked from every stored constant at level values 0: each is in `Star9.A`, by kernel
evaluation. (That the list is closed and every sort met is below 3 is `star9_census`.) -/
theorem star9_coversZero : coversZero Star9.A (fileDecls Star9.decls) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- Every annotation a block of this subject consumes is stored as the identity before the block (no block consumes
one), by kernel evaluation. -/
theorem star9_annotationsIdentB : annotationsIdentB Fragment.Env.empty Star9.decls = true := by
  decide +kernel

/-- **✱9 without ✱9·31, in full**: 27 of its 28 propositions, with everything they use. All of `Good` at the bound 3, with
the model in `ZFSet.{3}` and no hypothesis; what that says is in the docstring of `Good`, clause by clause. -/
theorem star9_good : Good 3 ZFSet.{3} Star9.decls :=
  good_of_checks 3 ZFSet.{3} Star9.decls Star9.A star9_checks star9_blocks
    (annotations_identity_of _ star9_annotationsIdentB) star9_census star9_coversZero

end KernelAcceptanceLink
