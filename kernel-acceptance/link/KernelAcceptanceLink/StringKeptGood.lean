/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptanceLink.StringKept
import KernelAcceptanceLink.Annotations
import BoundedFragmentLink.EveryFile

/-!
# The first subject with String kept: the statement of the theorem for every file, with no hypothesis

`stringKept_good` is `BoundedFragmentLink.Good` (`BoundedFragmentLink/EveryFile.lean`, where each clause is explained)
at the bound 3, in Mathlib's `ZFSet.{3}`, about `StringKept.decls`. No program is involved: that the declarations follow
con-leche's rules (`stringKept_checks`), that the blocks' records agree with the blocks stored (`stringKept_blocks`),
that the consumed annotations are identities, and that the levels stay below 3 from every constant at level values 0
(`stringKept_census`, `stringKept_coversZero`) are theorems Lean's kernel checked, on these very declarations.

**New against `stringKept_model_proved` and `stringKept_no_proof_of_false_proved`**: the model covers each constant at every choice of level
values at which it, and everything it is built from, uses only sorts below 3, not at those of a list; it gives different values to
closed, well-typed terms that are `Apart`, if both are within the bound; and more false statements are excluded than `∀ p : Prop, p`.
Which, and under which conditions, is in the docstring of `Good`.

**Limits**, as for the older theorems (`StringKept.lean`): the bound is 3; Lean's own universes supply the model's; that
the list is the reading of the export file, and the cut from the formalization, are checked outside Lean.
-/

namespace KernelAcceptanceLink

open BoundedFragmentLink ProvedCore

set_option maxHeartbeats 0 in
/-- The levels of this subject are asked from every stored constant at level values 0: each is in `StringKept.A`, by
kernel evaluation. (That the list is closed and every sort met is below 3 is `stringKept_census`.) -/
theorem stringKept_coversZero : coversZero StringKept.A (fileDecls StringKept.decls) = true := by
  decide +kernel

/-- **The first subject with `String` kept, in full**: 195 of the 218 theorems on this project's list for ✱1 to ✱5,
with everything they use. All of `Good` at the bound 3, with
the model in `ZFSet.{3}` and no hypothesis; what that says is in the docstring of `Good`, clause by clause. -/
theorem stringKept_good : Good 3 ZFSet.{3} StringKept.decls :=
  good_of_checks 3 ZFSet.{3} StringKept.decls StringKept.A stringKept_checks stringKept_blocks
    stringKept_annotations_identity_proved stringKept_census stringKept_coversZero

end KernelAcceptanceLink
