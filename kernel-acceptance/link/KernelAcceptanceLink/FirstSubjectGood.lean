/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptanceLink.FirstSubject
import KernelAcceptanceLink.Annotations
import BoundedFragmentLink.EveryFile

/-!
# The first subject: the statement of the theorem for every file, with no hypothesis

`firstSubject_good` is `BoundedFragmentLink.Good` (`BoundedFragmentLink/EveryFile.lean`, where each clause is explained)
at the bound 3, in Mathlib's `ZFSet.{3}`, about `FirstSubject.decls`. No program is involved: that the declarations
follow con-leche's rules (`firstSubject_checks`), that the blocks' records agree with the blocks stored
(`firstSubject_blocks`), that the consumed annotations are identities, and that the levels stay below 3 from every
constant at level values 0 (`firstSubject_census`, `firstSubject_coversZero`) are theorems Lean's kernel checked, on
these very declarations.

**New against `firstSubject_model_proved` and `firstSubject_no_proof_of_false_proved`**: the model covers each constant at every choice of level
values at which it, and everything it is built from, uses only sorts below 3, not at those of a list; it gives different values to
closed, well-typed terms that are `Apart`, if both are within the bound; and more false statements are excluded than `∀ p : Prop, p`.
Which, and under which conditions, is in the docstring of `Good`.

**Limits**, as for the older theorems (`FirstSubject.lean`): the bound is 3; Lean's own universes supply the model's;
`String` is swapped for `Nat`; that the list is the reading of the export file, and the cut from the formalization, are
checked outside Lean. The file declares no type without constructors and no `Eq`, so of the false statements only
`∀ p : Prop, p` and the equations written `∀ P : A → Prop, P a → P b` say something about it.
-/

namespace KernelAcceptanceLink

open BoundedFragmentLink ProvedCore

set_option maxHeartbeats 0 in
/-- The levels of this subject are asked from every stored constant at level values 0: each is in `FirstSubject.A`, by
kernel evaluation. (That the list is closed and every sort met is below 3 is `firstSubject_census`.) -/
theorem firstSubject_coversZero : coversZero FirstSubject.A (fileDecls FirstSubject.decls) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- Every annotation a block of this subject consumes is stored as the identity before the block (no block consumes
one), by kernel evaluation. -/
theorem firstSubject_annotationsIdentB : annotationsIdentB Fragment.Env.empty FirstSubject.decls = true := by
  decide +kernel

/-- **The first subject, in full**: 195 of the 218 theorems on this project's list for ✱1 to ✱5, with everything they
use. All of `Good` at the bound 3, with
the model in `ZFSet.{3}` and no hypothesis; what that says is in the docstring of `Good`, clause by clause. -/
theorem firstSubject_good : Good 3 ZFSet.{3} FirstSubject.decls :=
  good_of_checks 3 ZFSet.{3} FirstSubject.decls FirstSubject.A firstSubject_checks firstSubject_blocks
    (annotations_identity_of _ firstSubject_annotationsIdentB) firstSubject_census firstSubject_coversZero

end KernelAcceptanceLink
