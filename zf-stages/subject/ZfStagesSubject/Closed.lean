/- SPDX-License-Identifier: MIT OR Apache-2.0
Part of zf-stages 0.1.0, the package zf-stages/subject/ 0.1.0. New (not a copy). -/
import ZfStagesSubject.EndToEnd
import ZfStagesSubject.TypesHaveValues
import ZfStagesSubject.Accepted

/-!
# The first subject over stages, with no acceptance hypothesis

`EndToEnd.lean`'s theorems with their hypothesis proved inside Lean (`Accepted.lean`: the kernel checked a derivation for
every declaration) and the shape proved inside Lean (`Shape.lean`). What is left is the structure: `V` with the stage
interface `ZfStages.IndLib`, ZF-style axioms stated in Lean, with no inaccessible cardinal and no replacement.

* `firstSubject_has_model`: the subject has a model in `V`, at every level valuation, and its blocks are stored as its
  records describe;
* `firstSubject_types_have_values`: milestone U's question: in one such model every constant's declared type has a value and
  the constant is in it, every definition's value and every theorem's proof has a value in its declared type, the types
  inside them included except the annotation of a `let`, and every sort denotes a set of `V` that is a member of the
  next (`TypesHaveValues.lean` says
  what is not restated);
* `firstSubject_consistent_constant`, `firstSubject_consistent`: no stored constant has the type `∀ p : Prop, p`, and no
  closed `Val` term over the subject has a type definitionally equal to it.

That `FirstSubject.decls` is the reading of the subject's file is still checked outside Lean. Nothing is said about Lean
in general, and nothing about "plain ZF": Lean is the metatheory.
-/

namespace ZfStagesSubject

open BoundedFragmentLink

universe w

/-- **The first subject has a model over stages**, at every level valuation, in every `V` with the stage interface; and
every inductive block of it is stored as its records describe. No acceptance hypothesis. -/
theorem firstSubject_has_model (V : Type w) [ZfStages.IndLib V] :
    (∃ M : Fragment.Name → List Nat → V,
        ZfStages.IsModel V M
          (Fragment.constantsOf (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted))) ∧
      ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ FirstSubject.decls →
        ∃ S, ProvedCore.specOfE types ctors recs = .ok S ∧
          ProvedCore.BlockMatches types ctors recs S := by
  letI : Fragment.LevelOracle := ProvedCore.classicalOracle
  exact ⟨firstSubject_model_of_checks (firstSubject_checks _) V, firstSubject_blocks⟩

/-- **The first subject's types have values** (milestone U): one assignment `M` is a model of the subject, and under it, at
every list of level values of the right length,
* every stored constant's DECLARED type (the former, constructors and recursor of every inductive block included) is
  well-denoted, denotes a type, and has the constant's set as a member;
* every definition's value and every theorem's proof is well-denoted, so that every `λ` and `∀` domain inside it (the
  annotation of a `let` is not read) denotes
  a type, and it denotes a member of its declared type's set;
and every sort denotes a set of the structure that is a type and a member of the next one. -/
theorem firstSubject_types_have_values (V : Type w) [ZfStages.IndLib V] :
    (∃ M : Fragment.Name → List Nat → V,
        ZfStages.IsModel V M
          (Fragment.constantsOf (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted)) ∧
        TypesHaveValues V M
          (Fragment.constantsOf (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted)) ∧
        BodiesHaveValues V M (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted)) ∧
      SortsHaveValues V := by
  letI : Fragment.LevelOracle := ProvedCore.classicalOracle
  exact ⟨model_exists_types V (firstSubject_checks _) (ZfStages.declsShapeB_iff.1 firstSubject_shape),
    sorts_have_values V⟩

/-- **No stored constant of the first subject has the type `∀ p : Prop, p`.** -/
theorem firstSubject_consistent_constant (V : Type w) [ZfStages.IndLib V] :
    ∀ c ci, Fragment.constantsOf
        (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) c ci →
      ci.type ≠ .pi (.sort .zero) (.bvar 0) := by
  letI : Fragment.LevelOracle := ProvedCore.classicalOracle
  exact firstSubject_no_constant_false_of_checks (firstSubject_checks _) V

/-- **The first subject proves no `∀ p : Prop, p` by a term of the value shape**: in the environment its declarations
end in, no closed term that may stand as a value (`Val`) is inferred a type that the fragment's definitional equality
relates to `∀ p : Prop, p`. At every level oracle. -/
theorem firstSubject_consistent [o : Fragment.LevelOracle] (V : Type w) [ZfStages.IndLib V]
    (t T : Fragment.Expr) (hv : ZfStages.Val t)
    (ht : Fragment.Infer (Fragment.applyAll
      (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] t T)
    (hd : Fragment.DefEq (Fragment.applyAll
      (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] T
      (.pi (.sort .zero) (.bvar 0))) :
    False :=
  firstSubject_no_proof_of_false_of_checks (firstSubject_checks o) V t T hv ht hd

end ZfStagesSubject
