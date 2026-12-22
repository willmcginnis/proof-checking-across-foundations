/- SPDX-License-Identifier: Apache-2.0
Part of zf-stages 0.1.0, the package zf-stages/subject/ 0.1.0. The statements follow
bounded-fragment/link/BoundedFragmentLink/{EndToEnd,NoProofOfFalse}.lean, with no bound on universe levels and no list of
admitted valuations. One step of a proof is that of con-leche's `no_empty_prop_inhabitant`, adapted from con-leche's whitepaper/Fragment at 4d39834 (Apache-2.0, a copy in zf-stages/LICENSE-con-leche), modified. -/
import ZfStages.Main
import ZfStagesSubject.Shape
import ZfStagesSubject.NoProofOfFalseModel

/-!
# End to end: the first subject over stages of the cumulative hierarchy

For every structure `V` with the stage interface (`ZfStages.IndLib`: ZF-style axioms stated in Lean, with no
inaccessible cardinal and no replacement; `ZfStages/Stages.lean`), at EVERY level valuation:

* `run_model_stages`: if the proved core accepts every declaration of a run whose declarations have the shape
  (`declsShapeB … = true`), they have a model in `V`; and every inductive block is stored as the block its records
  describe (`ProvedCore.run_model`'s second conjunct, verbatim).
* `firstSubject_model_stages`: the first subject. Its shape is proved inside (`firstSubject_shape`), so only acceptance
  is a hypothesis.
* `firstSubject_no_constant_false`, `firstSubject_no_proof_of_false`: no stored constant has the type `∀ p : Prop, p`,
  and no closed `Val` term over the subject has a type definitionally equal to it. They name a `V` only because the
  proof needs one structure; one, `StageSet`, is built in `../link/`.
* the same three with `Checks Env.empty …` (the fragment's own check) in place of acceptance by the compiled proved
  core: `firstSubject_model_of_checks`, `firstSubject_no_constant_false_of_checks`,
  `firstSubject_no_proof_of_false_of_checks`. `Accepted.lean` proves that `Checks` inside Lean, and `Closed.lean`
  states the three with no hypothesis but `V`.

**What is not said.** In this file acceptance `h` is a hypothesis, established outside Lean by running the compiled
proved core on the subject's file; that `FirstSubject.decls` is the reading of that file is checked outside Lean too.
Nothing is said about Lean in general, about input that fails the shape, or about "plain ZF": Lean is the metatheory.
-/

namespace ZfStagesSubject

open BoundedFragmentLink

universe w

/-- **The top theorem over stages.** If the proved core accepts every declaration of the run, and the run's fragment
declarations have the shape, then they have a model of their constants, at every level valuation, in every `V` with the
stage interface; and every inductive block of the input is stored as the block its records describe. -/
theorem run_model_stages (V : Type w) [ZfStages.IndLib V]
    (decls : List Checker.Translate.FDecl) (budget : Nat)
    (h : ∀ it ∈ (ProvedCore.run decls budget).items, it.outcome = .accepted)
    (hshape : ZfStages.declsShapeB (decls.flatMap fun d => ProvedCore.toDecls d .accepted) = true) :
    (∃ M : Fragment.Name → List Nat → V,
        ZfStages.IsModel V M (Fragment.constantsOf (decls.flatMap fun d => ProvedCore.toDecls d .accepted))) ∧
      ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ decls →
        ∃ S, ProvedCore.specOfE types ctors recs = .ok S ∧
          ProvedCore.BlockMatches types ctors recs S := by
  letI : Fragment.LevelOracle := ProvedCore.classicalOracle
  exact ⟨ZfStages.model_exists V (ProvedCore.run_accepts decls budget h ProvedCore.classicalOracle).1
      (ZfStages.declsShapeB_iff.1 hshape),
    ProvedCore.run_blocks_faithful decls budget h⟩

/-! ## The first subject, from acceptance by the proved core -/

/-- **The first subject has a model over stages.** If the proved core accepts every declaration of the first subject,
its declarations have a model of their constants, at every level valuation, in every `V` with the stage interface; and
every inductive block of it is stored as its records describe. -/
theorem firstSubject_model_stages (budget : Nat)
    (h : ∀ it ∈ (ProvedCore.run FirstSubject.decls budget).items, it.outcome = .accepted)
    (V : Type w) [ZfStages.IndLib V] :
    (∃ M : Fragment.Name → List Nat → V,
        ZfStages.IsModel V M
          (Fragment.constantsOf (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted))) ∧
      ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ FirstSubject.decls →
        ∃ S, ProvedCore.specOfE types ctors recs = .ok S ∧
          ProvedCore.BlockMatches types ctors recs S :=
  run_model_stages V FirstSubject.decls budget h firstSubject_shape

/-! ## The first subject, from the fragment's check -/

/-- The same model from the fragment's own check `Checks` as the hypothesis, at any level oracle. -/
theorem firstSubject_model_of_checks [Fragment.LevelOracle]
    (h : Fragment.Checks Fragment.Env.empty
      (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted))
    (V : Type w) [ZfStages.IndLib V] :
    ∃ M : Fragment.Name → List Nat → V,
      ZfStages.IsModel V M
        (Fragment.constantsOf (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted)) :=
  ZfStages.model_exists V h (ZfStages.declsShapeB_iff.1 firstSubject_shape)

/-- **No stored constant of the first subject has the type `∀ p : Prop, p`**, from the fragment's check. -/
theorem firstSubject_no_constant_false_of_checks [Fragment.LevelOracle]
    (h : Fragment.Checks Fragment.Env.empty
      (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted))
    (V : Type w) [ZfStages.IndLib V] :
    ∀ c ci, Fragment.constantsOf
        (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) c ci →
      ci.type ≠ .pi (.sort .zero) (.bvar 0) := by
  intro c ci hc
  obtain ⟨M, hM⟩ := firstSubject_model_of_checks h V
  exact no_constant_forallProp hM hc

/-- **The first subject proves no `∀ p : Prop, p` by a term of the value shape**, from the fragment's check: in the
environment its declarations end in, no closed term that may stand as a value is inferred a type definitionally equal
to `∀ p : Prop, p`. -/
theorem firstSubject_no_proof_of_false_of_checks [Fragment.LevelOracle]
    (h : Fragment.Checks Fragment.Env.empty
      (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted))
    (V : Type w) [ZfStages.IndLib V] (t T : Fragment.Expr) (hv : ZfStages.Val t)
    (ht : Fragment.Infer (Fragment.applyAll
      (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] t T)
    (hd : Fragment.DefEq (Fragment.applyAll
      (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] T
      (.pi (.sort .zero) (.bvar 0))) :
    False := by
  have hs := ZfStages.declsShapeB_iff.1 firstSubject_shape
  obtain ⟨m, -, -, -⟩ := ZfStages.Checks.blockModel (V := V) h
    Fragment.Env.Scoped.empty ZfStages.envShape_empty hs
    (ZfStages.BlockModel.empty (V := V) fun _ _ => ZfStages.SetLib.pt)
    (fun _ _ hf => by simp at hf) (ZfStages.Holds.empty _)
  exact no_closed_proof_of_forallProp m.toEnvModel (ZfStages.envShape_applyAll_empty hs) hv ht hd

/-! ## The two consistency statements, from acceptance -/

/-- **No stored constant of the first subject has the type `∀ p : Prop, p`**, if the proved core accepts it. -/
theorem firstSubject_no_constant_false (budget : Nat)
    (h : ∀ it ∈ (ProvedCore.run FirstSubject.decls budget).items, it.outcome = .accepted)
    (V : Type w) [ZfStages.IndLib V] :
    ∀ c ci, Fragment.constantsOf
        (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) c ci →
      ci.type ≠ .pi (.sort .zero) (.bvar 0) := by
  letI : Fragment.LevelOracle := ProvedCore.classicalOracle
  exact firstSubject_no_constant_false_of_checks
    (ProvedCore.run_accepts FirstSubject.decls budget h ProvedCore.classicalOracle).1 V

/-- **The first subject proves no `∀ p : Prop, p` by a term of the value shape**, if the proved core accepts it: in
the environment its declarations end in, no closed term that may stand as a value (`Val`) is inferred a type that the
fragment's definitional equality relates to `∀ p : Prop, p`. At every level oracle. -/
theorem firstSubject_no_proof_of_false [Fragment.LevelOracle] (budget : Nat)
    (h : ∀ it ∈ (ProvedCore.run FirstSubject.decls budget).items, it.outcome = .accepted)
    (V : Type w) [ZfStages.IndLib V] (t T : Fragment.Expr) (hv : ZfStages.Val t)
    (ht : Fragment.Infer (Fragment.applyAll
      (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] t T)
    (hd : Fragment.DefEq (Fragment.applyAll
      (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] T
      (.pi (.sort .zero) (.bvar 0))) :
    False :=
  firstSubject_no_proof_of_false_of_checks
    (ProvedCore.run_accepts FirstSubject.decls budget h ‹Fragment.LevelOracle›).1 V t T hv ht hd

end ZfStagesSubject
