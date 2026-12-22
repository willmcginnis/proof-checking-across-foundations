-- SPDX-License-Identifier: MIT OR Apache-2.0
-- bounded-fragment link negative control NoProofOfFalseMockProof: the twin (…Twin.lean) compiles; the must-fail file fails.
-- New (not a copy); part of the link package bounded-fragment/link/, run by this project's unpublished build script.
-- The no-proof-of-False corollary's statement, made false: `mockEnv` stores one assumed constant `ax` whose
-- type is `∀ p : Prop, p`, so it HAS a closed proof of the proposition. Outside the marked span, both files
-- prove (and so the build checks) that `CandStmt.{4} mockEnv` is false (`candStmt_mockEnv_false`: the witness
-- `ax`, Below and inferred `∀ p : Prop, p`, refutes it; so the corollary's hypotheses are not vacuous) and
-- that `mockEnv` has no model at the valuations `admAx` admits (which include `ax`'s use), bound at least 1
-- (`mockEnv_no_model`, by the corollary's lemma). In the span, `cand` proves `CandStmt.{4} candEnv` (the same
-- universe) by `no_closed_proof_of_forallProp` at the empty environment's model. The twin's `candEnv` is the
-- empty environment (the statement holds, `cand` compiles); the must-fail file differs in the one line
-- `candEnv := mockEnv`, where the statement is false, so no proof can compile, and this one must not: the empty
-- environment's model is not a model of `mockEnv`. The span's failure itself only shows that the twin's proof
-- needs a model of `candEnv` (it would fail for any non-empty environment); that the statement is false at
-- `mockEnv` is carried by `candStmt_mockEnv_false`, outside the span.
-- EXPECT: mismatch
-- EXPECT: EnvModel.empty
import BoundedFragmentLink.NoProofOfFalse

namespace BoundedFragmentLinkMustFail.NoProofOfFalseMockProof

universe u

-- stated for every level oracle on purpose (as in BoundedFragmentLink/NoProofOfFalse.lean), and `letI` for
-- the bridge's instance (as there); the two Mathlib linters would only add warnings to this control
set_option linter.concreteInstances false
set_option linter.style.haveILetI false

/-- `∀ p : Prop, p`. -/
abbrev forallProp : Fragment.Expr := .pi (.sort .zero) (.bvar 0)

/-- The one stored constant of the mock environment: no level parameter, type `∀ p : Prop, p`,
assumed (no value). -/
def axInfo : Fragment.ConstInfo := ⟨[], forallProp, .assumed⟩

/-- An environment that has a closed proof of `∀ p : Prop, p`: the constant `ax`. -/
def mockEnv : Fragment.Env := Fragment.Env.empty.add "ax" axInfo

/-- Admits `ax` at `[]` and nothing else. -/
abbrev admAx : Fragment.Name → List Nat → Prop := fun c vs => c = "ax" ∧ vs = []

/-- The shape of `no_closed_proof_of_forallProp`'s conclusion at the environment `env` (for every `V` with
the bounded set library, bound at least 1, and every level oracle), with `adm := admAx`. -/
def CandStmt (env : Fragment.Env) : Prop :=
  ∀ (V : Type u) [BoundedFragment.SetLib V] [Fragment.LevelOracle],
    0 < BoundedFragment.SetLib.bound (V := V) →
    BoundedFragment.EnvBelow admAx (BoundedFragment.SetLib.bound (V := V)) env →
    ∀ (φ : Fragment.Name → Nat) (t T : Fragment.Expr),
      BoundedFragment.Below admAx (BoundedFragment.SetLib.bound (V := V)) φ t →
      Fragment.Infer env [] t T → Fragment.DefEq env [] T forallProp → False

theorem mockEnv_find : mockEnv.find? "ax" = some axInfo := rfl

/-- `ax` is inferred the type `∀ p : Prop, p` in `mockEnv`. -/
theorem mockEnv_infer [Fragment.LevelOracle] :
    Fragment.Infer mockEnv [] (.const "ax" []) forallProp :=
  Fragment.Infer.const (ci := axInfo) mockEnv_find rfl

/-- `mockEnv`'s stored syntax is below every bound above 0 at every admitted use. -/
theorem mockEnv_envBelow {N : Nat} (hN : 0 < N) : BoundedFragment.EnvBelow admAx N mockEnv := by
  intro c ci hf φ ls hlen _
  unfold mockEnv at hf
  rw [Fragment.Env.find?_add] at hf
  split at hf
  · cases hf
    have hls : ls = [] := List.eq_nil_of_length_eq_zero hlen
    subst hls
    refine ⟨?_, ?_, ?_⟩
    · exact BoundedFragment.below_pi.2 ⟨BoundedFragment.below_sort.2 hN, BoundedFragment.below_bvar.2 trivial⟩
    · intro v hv
      cases hv
    · intro _ _ _ _ _ hk
      cases hk
  · simp at hf

/-- **The statement is false at `mockEnv`**: at `ZFSet.{3}` (bound 3), the witness `ax` (Below, inferred
`∀ p : Prop, p`, related to it by reflexivity) refutes it. So the hypotheses of the corollary's lemma can
all hold together, and what excludes them is the model. -/
theorem candStmt_mockEnv_false : ¬ CandStmt.{4} mockEnv := by
  intro hc
  letI : BoundedFragment.IndLib ZFSet.{3} := BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}
  letI : Fragment.LevelOracle := ProvedCore.classicalOracle
  exact hc ZFSet.{3} (show 0 < 3 by decide) (mockEnv_envBelow (show 0 < 3 by decide)) (fun _ => 0)
    (.const "ax" []) forallProp (BoundedFragment.below_const.2 ⟨rfl, rfl⟩) mockEnv_infer .refl

/-- **`mockEnv` has no model** at the valuations `admAx` admits (`ax` at `[]`), bound at least 1. -/
theorem mockEnv_no_model {V : Type u} [BoundedFragment.SetLib V] [Fragment.LevelOracle]
    (hpos : 0 < BoundedFragment.SetLib.bound (V := V)) (m : BoundedFragment.EnvModel V admAx mockEnv) :
    False :=
  BoundedFragmentLink.no_closed_proof_of_forallProp m (mockEnv_envBelow hpos) hpos (fun _ => 0)
    mockEnv_infer (BoundedFragment.below_const.2 ⟨rfl, rfl⟩) .refl

-- MUST-FAIL-BEGIN
abbrev candEnv : Fragment.Env := Fragment.Env.empty
theorem cand : CandStmt.{4} candEnv := by
  intro _ _ _ hpos hE φ _ _ hb ht hd
  exact BoundedFragmentLink.no_closed_proof_of_forallProp (env := candEnv)
    (BoundedFragment.EnvModel.empty admAx fun _ _ => BoundedFragment.SetLib.pt) hE hpos φ ht hb hd
-- MUST-FAIL-END

end BoundedFragmentLinkMustFail.NoProofOfFalseMockProof
