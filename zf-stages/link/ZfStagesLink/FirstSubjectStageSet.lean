/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of zf-stages-link 0.1.0.

-/
import ZfStagesLink.StageSet
import ZfStagesSubject.Closed

/-!
# The first subject in `V_(ω³)`, with no hypothesis

The closed theorems of `zf-stages/subject/ZfStagesSubject/Closed.lean` at the structure `V := StageSet`, the members of
the set `V_(ω³)` of Mathlib's `ZFSet.{0}` (`StageSet.lean`, instance `StageSet.instIndLib`). Nothing is assumed any
more: the acceptance, the shape and the structure are all proved.

What this is about: the declared types of the subject's own constants, and the check as con-leche's fragment states it
(`Fragment.Checks`, `Fragment.Infer`, `Fragment.DefEq`). The structure's laws are ZF-style axioms stated in Lean, and
Lean is the metatheory: nothing here is about Lean in general, and nothing is a proof in plain ZF. That
`FirstSubject.decls` is the reading of the subject's file is checked outside Lean.
-/

namespace ZfStagesLink

open BoundedFragmentLink

/-- **Every type the first subject declares has a value in `V_(ω³)`**, no hypothesis: one assignment of members of
`V_(ω³)` is a model of the subject, and under it every stored constant's declared type has a value (`TypesHaveValues`),
every theorem's and definition's body has one in it (`BodiesHaveValues`), and so has every sort (`SortsHaveValues`).
ZF-style axioms stated in Lean; about con-leche's check, not about Lean or plain ZF. -/
theorem firstSubject_types_have_values_stageSet :
    (∃ M : Fragment.Name → List Nat → StageSet,
        ZfStages.IsModel StageSet M
          (Fragment.constantsOf (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted)) ∧
        ZfStagesSubject.TypesHaveValues StageSet M
          (Fragment.constantsOf (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted)) ∧
        ZfStagesSubject.BodiesHaveValues StageSet M
          (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted)) ∧
      ZfStagesSubject.SortsHaveValues StageSet :=
  ZfStagesSubject.firstSubject_types_have_values StageSet

/-- **The first subject has a model in `V_(ω³)`**, no hypothesis, and every inductive block of it is stored as its
records describe. ZF-style axioms stated in Lean; about con-leche's check, not about Lean or plain ZF. -/
theorem firstSubject_has_model_stageSet :
    (∃ M : Fragment.Name → List Nat → StageSet,
        ZfStages.IsModel StageSet M
          (Fragment.constantsOf (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted))) ∧
      ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ FirstSubject.decls →
        ∃ S, ProvedCore.specOfE types ctors recs = .ok S ∧
          ProvedCore.BlockMatches types ctors recs S :=
  ZfStagesSubject.firstSubject_has_model StageSet

/-- **No constant the first subject stores has the declared type `∀ p : Prop, p`.** No hypothesis, and the statement
names no structure: `V_(ω³)` is used in the proof only. About the subject's stored constants, not about Lean or plain
ZF. -/
theorem firstSubject_consistent_constant_stageSet :
    ∀ c ci, Fragment.constantsOf
        (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) c ci →
      ci.type ≠ .pi (.sort .zero) (.bvar 0) :=
  ZfStagesSubject.firstSubject_consistent_constant StageSet

/-- **The first subject proves no `∀ p : Prop, p`** in con-leche's fragment: over the environment its declarations end
in, no closed term that may stand as a value (`ZfStages.Val`) is inferred a type definitionally equal to
`∀ p : Prop, p`, at every level oracle. No structure and no acceptance is assumed; the restriction to `Val` terms is
part of the statement. About con-leche's check, not about Lean or plain ZF. -/
theorem firstSubject_consistent_stageSet [Fragment.LevelOracle]
    (t T : Fragment.Expr) (hv : ZfStages.Val t)
    (ht : Fragment.Infer (Fragment.applyAll
      (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] t T)
    (hd : Fragment.DefEq (Fragment.applyAll
      (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] T
      (.pi (.sort .zero) (.bvar 0))) :
    False :=
  ZfStagesSubject.firstSubject_consistent StageSet t T hv ht hd

end ZfStagesLink
