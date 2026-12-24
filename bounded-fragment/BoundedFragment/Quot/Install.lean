/-
SPDX-License-Identifier: Apache-2.0
Part of bounded-fragment 0.3.0. New, but the proof of `install_const` and its statement restate con-leche's
`install_def` and `install_def'` (the files InstallDef.lean and BlockModel.lean of its proof fragment at 4d39834, Apache-2.0, a copy in
bounded-fragment/LICENSE-con-leche) as bounded-fragment has them; modified: the constant's set is given, and it may be a recursor.
-/
import BoundedFragment.ModularModel

/-!
# Installing one constant whose set is given

`install_const`: a model of an environment extends by any one constant that is no inductive type, if its laws hold at a given set: its type has the
set as a member; a definition's value is it; a recursor's rules, which are plain (no stored instance, no K flag), satisfy con-leche's ι law and
slot law. Every stored constant keeps its set.

`proofsPt_of_model`: con-leche's "proofs are the point" (`ProofsPt`) holds in every model of an environment.
-/

namespace BoundedFragment
open Fragment
open BoundedFragment.SetLib

universe u

variable {V : Type u} [IndLib V]

/-- **One constant with a given set installs.** -/
theorem install_const {adm : Name → List Nat → Prop} {env : Env} {c : Name} {ci : ConstInfo}
    (hs : Env.Scoped env) (m : BlockModel V adm env) (hfresh : env.find? c = none)
    (hT : Expr.Scoped env ci.lparams 0 ci.type)
    (hind : ∀ nP nI cs S, ci.kind ≠ .induct nP nI cs S)
    (hrule : ∀ nP nM nMin nI rules, ci.kind = .recursor nP nM nMin nI rules → ∀ rl ∈ rules,
      (env.find? rl.ctor).isSome ∧ rl.inst = none ∧ rl.k = false)
    (hval : ∀ v, ci.value? = some v → Expr.Scoped env ci.lparams 0 v)
    (x : List Nat → V)
    (hx : ∀ (φ : Name → Nat) (ρ : Nat → V) (ls : List Level), ls.length = ci.lparams.length →
      adm c (ls.map (Level.eval φ)) →
      WellDenoted m.M φ ρ (ci.type.instL ci.lparams ls) ∧ IsTy (interp m.M φ ρ (ci.type.instL ci.lparams ls)) ∧
        x (ls.map (Level.eval φ)) ∈ˢ interp m.M φ ρ (ci.type.instL ci.lparams ls))
    (hu : ∀ v, ci.value? = some v → ∀ (φ : Name → Nat) (ρ : Nat → V) (ls : List Level),
      ls.length = ci.lparams.length → adm c (ls.map (Level.eval φ)) →
      WellDenoted m.M φ ρ (v.instL ci.lparams ls) ∧ interp m.M φ ρ (v.instL ci.lparams ls) = x (ls.map (Level.eval φ)))
    (hR : ∀ M' : Name → List Nat → V, AgreeOn env m.M M' → (∀ ls, M' c ls = x ls) →
      ∀ nP nM nMin nI rules, ci.kind = .recursor nP nM nMin nI rules → ∀ rl ∈ rules, ∀ cij, env.find? rl.ctor = some cij →
        RecRuleLaw adm M' c ci nP (nP + nM + nMin) (nP + nM + nMin + nI) rl cij ∧
        RecRuleSlotLaw adm M' c ci (nP + nM + nMin + nI) rl cij) :
    ∃ m' : BlockModel V adm (env.add c ci), AgreeOn env m.M m'.M ∧ ∀ ls, m'.M c ls = x ls := by
  obtain ⟨M', hM'c, hM'n⟩ : ∃ M' : Name → List Nat → V,
      (∀ ls, M' c ls = x ls) ∧ (∀ n, n ≠ c → ∀ ls, M' n ls = m.M n ls) :=
    ⟨fun n ls => if n = c then x ls else m.M n ls, fun ls => by simp, fun n hn ls => by simp [hn]⟩
  have hM' : ∀ n, (env.find? n).isSome → ∀ ls, m.M n ls = M' n ls :=
    fun n hn ls => (hM'n n (Env.ne_of_isSome_find? hn hfresh) ls).symm
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : EnvModel V adm env, m₀.M = M' := ⟨m.toEnvModel.transport hs M' hM', rfl⟩
  -- a rule of the new constant fires on an old one
  have hold : ∀ nP nM nMin nI rules, ci.kind = .recursor nP nM nMin nI rules → ∀ rl ∈ rules, ∀ cij,
      (env.add c ci).find? rl.ctor = some cij → env.find? rl.ctor = some cij := by
    intro nP nM nMin nI rules hk rl hrl cij h
    rwa [Env.find?_add_of_ne env _ (Env.ne_of_isSome_find? (hrule nP nM nMin nI rules hk rl hrl).1 hfresh)] at h
  let m₁ : EnvModel V adm (env.add c ci) :=
    { M := M'
      type_ok := by
        intro n ci' hfind φ ρ ls hlen hadm
        rw [Env.find?_add] at hfind
        split at hfind
        · rename_i h
          cases hfind
          subst h
          rw [hM'c]
          have hc := consts_agree hT hM' ls
          have := hx φ ρ ls hlen hadm
          rwa [WellDenoted_consts hc, interp_consts hc] at this
        · have := m₀.type_ok n ci' hfind φ ρ ls hlen hadm
          rwa [hm₀] at this
      unfold := by
        intro n ci' v' hfind hv' φ ρ ls hlen hadm
        rw [Env.find?_add] at hfind
        split at hfind
        · rename_i h
          cases hfind
          subst h
          rw [hM'c]
          have hc := consts_agree (hval v' hv') hM' ls
          have := hu v' hv' φ ρ ls hlen hadm
          rwa [WellDenoted_consts hc, interp_consts hc] at this
        · have := m₀.unfold n ci' v' hfind hv' φ ρ ls hlen hadm
          rwa [hm₀] at this
      rec_rules := by
        intro n ci' nP nM nMin nI rules hfind hk rl hrl hinst cij hcij
        rw [Env.find?_add] at hfind
        split at hfind
        · rename_i h
          cases hfind
          subst h
          exact (hR M' hM' hM'c nP nM nMin nI rules hk rl hrl cij (hold nP nM nMin nI rules hk rl hrl cij hcij)).1
        · have hctor := ((hs n ci' hfind).2.2 nP nM nMin nI rules hk rl hrl).2
          rw [Env.find?_add_of_ne env _ (Env.ne_of_isSome_find? hctor hfresh)] at hcij
          have := m₀.rec_rules n ci' nP nM nMin nI rules hfind hk rl hrl hinst cij hcij
          rwa [hm₀] at this
      rec_rules_nested := by
        intro n ci' nP nM nMin nI rules hfind hk rl hrl lvs pinst hinst cij I nPc nf hcij hcijk
        rw [Env.find?_add] at hfind
        split at hfind
        · cases hfind
          rw [(hrule nP nM nMin nI rules hk rl hrl).2.1] at hinst
          cases hinst
        · have hctor := ((hs n ci' hfind).2.2 nP nM nMin nI rules hk rl hrl).2
          rw [Env.find?_add_of_ne env _ (Env.ne_of_isSome_find? hctor hfresh)] at hcij
          have := m₀.rec_rules_nested n ci' nP nM nMin nI rules hfind hk rl hrl lvs pinst hinst cij I nPc nf hcij hcijk
          rwa [hm₀] at this
      ind_fib := by
        intro n ci' nP nI cs S' hfind hk
        rw [Env.find?_add] at hfind
        split at hfind
        · cases hfind
          exact absurd hk (hind nP nI cs S')
        · have := m₀.ind_fib n ci' nP nI cs S' hfind hk
          rwa [hm₀] at this
      rec_rules_slot := by
        intro n ci' nP nM nMin nI rules hfind hk rl hrl cij hcij
        rw [Env.find?_add] at hfind
        split at hfind
        · rename_i h
          cases hfind
          subst h
          exact (hR M' hM' hM'c nP nM nMin nI rules hk rl hrl cij (hold nP nM nMin nI rules hk rl hrl cij hcij)).2
        · have hctor := ((hs n ci' hfind).2.2 nP nM nMin nI rules hk rl hrl).2
          rw [Env.find?_add_of_ne env _ (Env.ne_of_isSome_find? hctor hfresh)] at hcij
          have := m₀.rec_rules_slot n ci' nP nM nMin nI rules hfind hk rl hrl cij hcij
          rwa [hm₀] at this
      rec_rules_k := by
        intro n ci' nP nM nMin nI rules hfind hk rl hrl hkr
        rw [Env.find?_add] at hfind
        split at hfind
        · cases hfind
          rw [(hrule nP nM nMin nI rules hk rl hrl).2.2] at hkr
          cases hkr
        · have := m₀.rec_rules_k n ci' nP nM nMin nI rules hfind hk rl hrl hkr
          rwa [hm₀] at this }
  refine ⟨{ toEnvModel := m₁, blocks := ?_ }, hM', hM'c⟩
  intro K ci' nP nI cs spec hfind hkind
  rw [Env.find?_add] at hfind
  split at hfind
  · cases hfind
    exact absurd hkind (hind nP nI cs spec)
  · exact IndSpec.BlockLaw_add spec
      (IndSpec.BlockLaw_transport spec hM' (m.blocks K ci' nP nI cs spec hfind hkind)) c _ hfresh

/-- **In every model proofs are the point**: a stored constant whose type is a truth value is that truth value's only possible member. -/
theorem proofsPt_of_model {adm : Name → List Nat → Prop} {E : Env} (m : EnvModel V adm E) : ProofsPt adm E m.M :=
  fun _ _ hf _ hp ls hls hadm => eq_pt_of_mem_univ_zero (hp ls hadm) (m.modelOf_mem hf ls hls hadm).1

/-- One more constant that holds: every constant holds. -/
theorem Holds.add {adm : Name → List Nat → Prop} {E : Env} {M M' : Name → List Nat → V} {c : Name} {ci : ConstInfo}
    (hs : Env.Scoped E) (h : Holds adm E M) (hag : AgreeOn E M M') (hnew : ModelOf adm M' c ci) :
    Holds adm (E.add c ci) M' := by
  intro n ci' hf
  rw [Env.find?_add] at hf
  split at hf
  · rename_i hn
    cases hf
    subst hn
    exact hnew
  · exact ModelOf.congr_env hs hf hag (h n ci' hf)

/-- One more constant within the bound: the environment is. -/
theorem EnvBelow.add {adm : Name → List Nat → Prop} {N : Nat} {E : Env} {c : Name} {ci : ConstInfo} (h : EnvBelow adm N E)
    (hc : CIBelow adm N c ci) : EnvBelow adm N (E.add c ci) := by
  intro n ci' hf
  rw [Env.find?_add] at hf
  split at hf
  · rename_i hn
    cases hf
    subst hn
    exact hc
  · exact h n ci' hf

end BoundedFragment
