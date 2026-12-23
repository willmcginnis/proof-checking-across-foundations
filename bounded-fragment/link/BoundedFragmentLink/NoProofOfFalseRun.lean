/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: one step of a proof below, the call of `Checks.blockModel` and its arguments, is that of con-leche's
`no_empty_prop_inhabitant`, whitepaper/Fragment/Main.lean at con-leche 4d39834, Apache-2.0, a copy in
bounded-fragment/LICENSE-con-leche, modified.)
Part of bounded-fragment, the link package bounded-fragment/link/.
New in link 0.3.0: the no-proof-of-False corollary for any run the proved
core accepts, over any bounded chain with a passing census; `NoProofOfFalse.lean`'s first-subject proof,
with the subject, the bound and the set universe as parameters (that file is unchanged).

-/
import BoundedFragmentLink.NoProofOfFalseModel
import BoundedFragmentLink.NoProofOfFalseConstant
import BoundedFragmentLink.EndToEnd

/-!
# A run the proved core accepts proves no `∀ p : Prop, p`, over a bounded chain

`run_no_proof_of_false_bounded`: if the proved core accepts every declaration of `decls`, and the level
census `levelCensus N A` passes on their fragment declarations, then in the environment those
declarations end in no closed term that is `Below` `N` at the valuations `A` admits is inferred a type
that the fragment's definitional equality (`Fragment.DefEq`) relates to `∀ p : Prop, p`
(`.pi (.sort .zero) (.bvar 0)`); for any `V` with bounded-chain's classes `IndLibB N V`, `0 < N`, at the
level oracle in scope. The proof is `firstSubject_no_proof_of_false`'s (`NoProofOfFalse.lean`): the model
of the environment in `V` (`Checks.blockModel` at the bridge's instance `IndLib.ofIndLibB N V`), then
`no_closed_proof_of_forallProp`. `V` appears only in the hypotheses' instance argument: the conclusion is
about the fragment's judgments alone.

`run_no_proof_of_False_constant_bounded` (0.4.2) is the same for the constant `False`, where the environment
stores it with its recursor and `A` admits both (`NoProofOfFalseConstant.lean`).

What it does not say: as for the first subject (`NoProofOfFalse.lean`'s module docstring). Acceptance `h`
is a hypothesis; the statement covers only terms `Below` `N` at the admitted valuations; it does not say
that Lean is consistent.
-/

namespace BoundedFragmentLink

universe w

-- stated for every level oracle on purpose, as in NoProofOfFalse.lean (the linter that asks for a global
-- instance in place of an instance assumption does not apply)
set_option linter.concreteInstances false

-- `letI` (inlined), as in NoProofOfFalse.lean: the instance the proof passes to `Checks.blockModel` is then
-- literally the bridge's structure; Mathlib's style linter would prefer `let` in a proof.
set_option linter.style.haveILetI false in
/-- **A run the proved core accepts proves no `∀ p : Prop, p`, over a bounded chain.** If the proved core
accepts every declaration of `decls` and the census `levelCensus N A` passes on their fragment
declarations, then, in any `V` with bounded-chain's classes up to `N` (`0 < N`), no closed term `t` that
is `Below` `N` at a valuation `φ` (sorts below `N`, constants only at valuations `A` admits) is inferred,
in the environment the declarations end in, a type `T` that the fragment's definitional equality relates
to `∀ p : Prop, p`. -/
theorem run_no_proof_of_false_bounded [Fragment.LevelOracle] (N : Nat) (V : Type w)
    [BoundedChain.IndLibB N V] (hN : 0 < N)
    (decls : List Checker.Translate.FDecl) (budget : Nat)
    (h : ∀ it ∈ (ProvedCore.run decls budget).items, it.outcome = .accepted)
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
  -- the check, at the oracle in scope, and the level invariant from the census
  have hc := (ProvedCore.run_accepts decls budget h ‹Fragment.LevelOracle›).1
  have hlev' := BoundedFragment.levelCensus_sound hlev
  -- the model of the environment the declarations end in, in `V`
  obtain ⟨m, -, -, -⟩ := BoundedFragment.Checks.blockModel (V := V) hc
    Fragment.Env.Scoped.empty BoundedFragment.envBelow_empty hlev' (toDecls_accepted_plain _)
    (BoundedFragment.BlockModel.empty (V := V) (fun c vs => (c, vs) ∈ A)
      fun _ _ => BoundedFragment.SetLib.pt)
    (fun _ _ hf => by simp at hf) (BoundedFragment.Holds.empty _ _)
  exact no_closed_proof_of_forallProp m.toEnvModel (BoundedFragment.envBelow_applyAll_empty hlev')
    hN φ ht hb hd

/-- **An accepted run whose environment stores its own `False` proves no `False`, over a bounded chain**
(0.4.2). As `run_no_proof_of_false_bounded`, for the constant `False` in place of `∀ p : Prop, p`: if moreover
the environment the declarations end in stores `False` and `False.rec` (`FalseStored`) and `A` admits `False`
at `[]` and `False.rec` at `[0]`, then no closed term `t` `Below` `N` at a valuation `φ` is inferred there a
type `T` that the fragment's definitional equality relates to the constant `False`. It covers the same terms
as that theorem, no more (`no_proof_of_False_constant_of`, from it). -/
theorem run_no_proof_of_False_constant_bounded [Fragment.LevelOracle] (N : Nat) (V : Type w)
    [BoundedChain.IndLibB N V] (hN : 0 < N)
    (decls : List Checker.Translate.FDecl) (budget : Nat)
    (h : ∀ it ∈ (ProvedCore.run decls budget).items, it.outcome = .accepted)
    (A : List (Fragment.Name × List Nat))
    (hlev : BoundedFragment.levelCensus N A
      (decls.flatMap fun d => ProvedCore.toDecls d .accepted) = true)
    (hF : FalseStored (Fragment.applyAll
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
  no_proof_of_False_constant_of (adm := fun c vs => (c, vs) ∈ A) hN hF hA.1 hA.2
    (fun φ t T hb ht hd => run_no_proof_of_false_bounded N V hN decls budget h A hlev φ t T hb ht hd)
    φ t T hb ht hd

end BoundedFragmentLink
