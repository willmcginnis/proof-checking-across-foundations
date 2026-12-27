/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of zf-wider 0.4.0, the package zf-wider/link/ 0.1.0. As zf-stages/link/ZfStagesLink/FirstSubjectStageSet.lean, for another file.
-/
import ZfStagesLink.StageSet
import ZfWiderSubject.Closed

/-!
# The 188 propositions of ✱2 to ✱5 in `V_(ω³)`, with no hypothesis

The theorems of `zf-wider/subject/ZfWiderSubject/Closed.lean` at `V := StageSet`, the members of the set `V_(ω³)` of Mathlib's `ZFSet.{0}`. That the file passes
con-leche's rules, that it has the condition, and the 28 laws are all proved. About con-leche's rules and this list of declarations; not about Lean, and not a proof in
plain ZF: Lean is the metatheory.
-/

namespace ZfWiderLink

open Fragment ZfWiderSubject ZfStagesSubject ZfStagesLink

/-- **Every declared type, every definition's value and every theorem's proof of the file has its value in `V_(ω³)`.** -/
theorem star2_5_types_have_values_stageSet :
    (∃ M : Name → List Nat → StageSet, ZfStages.IsModel StageSet M (constantsOf star2_5) ∧ TypesHaveValues StageSet M (constantsOf star2_5) ∧
        BodiesHaveValues StageSet M star2_5) ∧ SortsHaveValues StageSet :=
  star2_5_types_have_values StageSet

/-- **No constant of the file has the declared type `∀ p : Prop, p`.** The statement names no structure. -/
theorem star2_5_consistent_constant_stageSet : ∀ c ci, constantsOf star2_5 c ci → ci.type ≠ .pi (.sort .zero) (.bvar 0) :=
  star2_5_consistent_constant StageSet

/-- **No closed term over the file that may stand as a value has a type that con-leche's rules make equal to `∀ p : Prop, p`**, at every level oracle. The
statement names no structure; the restriction to `Val` is part of it. -/
theorem star2_5_consistent_stageSet [LevelOracle] (t T : Expr) (hv : ZfStages.Wider.Val endLists t)
    (ht : Infer (applyAll star2_5 Env.empty) [] t T) (hd : DefEq (applyAll star2_5 Env.empty) [] T (.pi (.sort .zero) (.bvar 0))) : False :=
  star2_5_consistent StageSet t T hv ht hd

end ZfWiderLink

#print axioms ZfWiderLink.star2_5_types_have_values_stageSet
#print axioms ZfWiderLink.star2_5_consistent_constant_stageSet
#print axioms ZfWiderLink.star2_5_consistent_stageSet
