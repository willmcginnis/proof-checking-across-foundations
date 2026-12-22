/-
SPDX-License-Identifier: Apache-2.0
Part of kernel-acceptance/link. One step of a proof here, the call of `Checks.blockModel` and its arguments, is that of con-leche's `no_empty_prop_inhabitant` (whitepaper/Fragment/Main.lean at 4d39834, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche), modified.
-/
import BoundedFragmentLink.EndToEnd
import BoundedFragmentLink.NoProofOfFalseModel
import BoundedFragmentLink.NoProofOfFalseConstant

/-!
# The general theorems, from the judgments instead of the run

`run_model_bounded_of`, `run_model_bounded` (`BoundedFragmentLink/EndToEnd.lean`) and
`run_no_proof_of_false_bounded`, `run_no_proof_of_False_constant_bounded`
(`BoundedFragmentLink/NoProofOfFalseRun.lean`) assume `h`: every item of
`ProvedCore.run decls budget` is accepted. Their proofs use `h` only through `ProvedCore.run_accepts` and
`ProvedCore.run_blocks_faithful`. The theorems here take those consequences as hypotheses:

* `hc`: the declarations pass con-leche's `Checks` from the empty environment, at every level oracle;
* `hB`: every inductive block's specification reads off its records, and the records agree with the constants
  generated from it, the recursor's type and rules only after the consumed annotations are removed from the
  generated ones (`BlockMatches`). That a consumed annotation is stored as the identity is not part of it
  (`Annotations.lean`).

The two theorems about proofs of a false statement need only `hc`, which by itself does not notice a block that cannot
be read (their docstrings). `run` and `budget` are not mentioned.
Everything else, the proofs included, is as there. As there, the model clause can be vacuous on its own (an `adm` or
`A` that admits nothing): coverage is a separate check, and `run_model_bounded_covered`, which states it, is not
restated here.
-/

namespace KernelAcceptanceLink

universe w

-- `letI` (inlined), as in BoundedFragmentLink/EndToEnd.lean: the instance passed to `model_exists` is then
-- literally the bridge's structure; Mathlib's style linter would prefer `let` in a proof
set_option linter.style.haveILetI false in
/-- `BoundedFragmentLink.run_model_bounded_of` with `hc` and `hB` in place of acceptance by the run: if the
declarations pass con-leche's checks and satisfy the level invariant `DeclsBelow adm N`, they have a model of
their constants at the admitted valuations in every `V` with bounded-chain's classes up to `N`; the second
conjunct is `hB` itself. -/
theorem checked_model_bounded_of (N : Nat) (V : Type w) [BoundedChain.IndLibB N V]
    (decls : List Checker.Translate.FDecl)
    (hc : ∀ o : Fragment.LevelOracle, @Fragment.Checks o Fragment.Env.empty
      (decls.flatMap fun d => ProvedCore.toDecls d .accepted))
    (hB : ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ decls →
      ∃ S, ProvedCore.specOfE types ctors recs = .ok S ∧
        ProvedCore.BlockMatches types ctors recs S)
    (adm : Fragment.Name → List Nat → Prop)
    (hlev : BoundedFragment.DeclsBelow adm N
      (decls.flatMap fun d => ProvedCore.toDecls d .accepted)) :
    (∃ M : Fragment.Name → List Nat → V,
        @BoundedFragment.IsModel V (BoundedFragment.IndLib.ofIndLibB N V).toSetLib adm M
          (Fragment.constantsOf (decls.flatMap fun d => ProvedCore.toDecls d .accepted))) ∧
      ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ decls →
        ∃ S, ProvedCore.specOfE types ctors recs = .ok S ∧
          ProvedCore.BlockMatches types ctors recs S := by
  letI : Fragment.LevelOracle := ProvedCore.classicalOracle
  letI : BoundedFragment.IndLib V := BoundedFragment.IndLib.ofIndLibB N V
  exact ⟨BoundedFragment.model_exists V (hc ProvedCore.classicalOracle)
      adm hlev (BoundedFragmentLink.toDecls_accepted_plain decls), hB⟩

/-- `BoundedFragmentLink.run_model_bounded` with `hc` and `hB` in place of acceptance by the run: the level
invariant checked by the decidable census `levelCensus N A`, the admitted valuations those `A` lists. -/
theorem checked_model_bounded (N : Nat) (V : Type w) [BoundedChain.IndLibB N V]
    (decls : List Checker.Translate.FDecl)
    (hc : ∀ o : Fragment.LevelOracle, @Fragment.Checks o Fragment.Env.empty
      (decls.flatMap fun d => ProvedCore.toDecls d .accepted))
    (hB : ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ decls →
      ∃ S, ProvedCore.specOfE types ctors recs = .ok S ∧
        ProvedCore.BlockMatches types ctors recs S)
    (A : List (Fragment.Name × List Nat))
    (hlev : BoundedFragment.levelCensus N A
      (decls.flatMap fun d => ProvedCore.toDecls d .accepted) = true) :
    (∃ M : Fragment.Name → List Nat → V,
        @BoundedFragment.IsModel V (BoundedFragment.IndLib.ofIndLibB N V).toSetLib
          (fun c vs => (c, vs) ∈ A) M
          (Fragment.constantsOf (decls.flatMap fun d => ProvedCore.toDecls d .accepted))) ∧
      ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ decls →
        ∃ S, ProvedCore.specOfE types ctors recs = .ok S ∧
          ProvedCore.BlockMatches types ctors recs S :=
  checked_model_bounded_of N V decls hc hB _ (BoundedFragment.levelCensus_sound hlev)

-- stated for every level oracle on purpose, as in BoundedFragmentLink/NoProofOfFalse.lean
set_option linter.concreteInstances false

set_option linter.style.haveILetI false in
/-- `BoundedFragmentLink.run_no_proof_of_false_bounded` with `hc` in place of acceptance by the run: if the
declarations pass con-leche's checks and the census `levelCensus N A` holds of them, then, given a `V` with
bounded-chain's classes up to `N` (`0 < N`), no closed term that is `Below` `N` at a valuation `φ` is inferred,
in the environment the declarations end in, a type that the fragment's definitional equality relates to
`∀ p : Prop, p`. `hc` alone does not notice an inductive block that cannot be read: `toDecls` gives nothing for one, and
the theorem then speaks of the environment without it. Acceptance by the run did notice; here `hB`, which this theorem
does not take, does. -/
theorem checked_no_proof_of_false_bounded [Fragment.LevelOracle] (N : Nat) (V : Type w)
    [BoundedChain.IndLibB N V] (hN : 0 < N)
    (decls : List Checker.Translate.FDecl)
    (hc : ∀ o : Fragment.LevelOracle, @Fragment.Checks o Fragment.Env.empty
      (decls.flatMap fun d => ProvedCore.toDecls d .accepted))
    (A : List (Fragment.Name × List Nat))
    (hlev : BoundedFragment.levelCensus N A
      (decls.flatMap fun d => ProvedCore.toDecls d .accepted) = true)
    (φ : Fragment.Name → Nat) (t T : Fragment.Expr)
    (hb : BoundedFragment.Below (fun c vs => (c, vs) ∈ A) N φ t)
    (ht : Fragment.Infer (Fragment.applyAll
      (decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] t T)
    (hd : Fragment.DefEq (Fragment.applyAll
      (decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] T
      (.pi (.sort .zero) (.bvar 0))) :
    False := by
  letI : BoundedFragment.IndLib V := BoundedFragment.IndLib.ofIndLibB N V
  -- the level invariant from the census
  have hlev' := BoundedFragment.levelCensus_sound hlev
  -- the model of the environment the declarations end in, in `V`, at the oracle in scope
  obtain ⟨m, -, -, -⟩ := BoundedFragment.Checks.blockModel (V := V) (hc ‹Fragment.LevelOracle›)
    Fragment.Env.Scoped.empty BoundedFragment.envBelow_empty hlev'
    (BoundedFragmentLink.toDecls_accepted_plain _)
    (BoundedFragment.BlockModel.empty (V := V) (fun c vs => (c, vs) ∈ A)
      fun _ _ => BoundedFragment.SetLib.pt)
    (fun _ _ hf => by simp at hf) (BoundedFragment.Holds.empty _ _)
  exact BoundedFragmentLink.no_closed_proof_of_forallProp m.toEnvModel
    (BoundedFragment.envBelow_applyAll_empty hlev') hN φ ht hb hd

/-- `BoundedFragmentLink.run_no_proof_of_False_constant_bounded` with `hc` in place of acceptance by the run: if
moreover the environment the declarations end in stores `False` and `False.rec` (`FalseStored`) and `A` admits
`False` at `[]` and `False.rec` at `[0]`, then no closed term that is `Below` `N` at a valuation `φ` is inferred
there a type that the fragment's definitional equality relates to the constant `False`. It covers the same terms as
`checked_no_proof_of_false_bounded`, no more, and as there `hc` alone does not notice an inductive block that cannot be
read. -/
theorem checked_no_proof_of_False_constant_bounded [Fragment.LevelOracle] (N : Nat) (V : Type w)
    [BoundedChain.IndLibB N V] (hN : 0 < N)
    (decls : List Checker.Translate.FDecl)
    (hc : ∀ o : Fragment.LevelOracle, @Fragment.Checks o Fragment.Env.empty
      (decls.flatMap fun d => ProvedCore.toDecls d .accepted))
    (A : List (Fragment.Name × List Nat))
    (hlev : BoundedFragment.levelCensus N A
      (decls.flatMap fun d => ProvedCore.toDecls d .accepted) = true)
    (hF : BoundedFragmentLink.FalseStored (Fragment.applyAll
      (decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty))
    (hA : ("False", ([] : List Nat)) ∈ A ∧ ("False.rec", [0]) ∈ A)
    (φ : Fragment.Name → Nat) (t T : Fragment.Expr)
    (hb : BoundedFragment.Below (fun c vs => (c, vs) ∈ A) N φ t)
    (ht : Fragment.Infer (Fragment.applyAll
      (decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] t T)
    (hd : Fragment.DefEq (Fragment.applyAll
      (decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] T
      (.const "False" [])) :
    False :=
  BoundedFragmentLink.no_proof_of_False_constant_of (adm := fun c vs => (c, vs) ∈ A) hN hF hA.1 hA.2
    (fun φ t T hb ht hd => checked_no_proof_of_false_bounded N V hN decls hc A hlev φ t T hb ht hd)
    φ t T hb ht hd

end KernelAcceptanceLink
