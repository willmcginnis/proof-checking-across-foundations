/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: the statement and the proof of `install_value` restate con-leche's `install_def` and `install_def'`, InstallDef.lean and BlockModel.lean of its proof fragment at 4d39834, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche, MODIFIED: what the rules give is a hypothesis about values.)
New in bounded-fragment. Made from BoundedFragment/InstallDef.lean by a script.
-/
import BoundedFragment.Axioms.Layer

/-!
# A definition installs, whatever rules it was checked by

con-leche's `install_def` reads two things off its judgments: the type is a type, and the value is a member of it. Here they are hypotheses, said of values. So one theorem serves every set of rules that is sound.
-/

namespace BoundedFragment
open Fragment
open BoundedFragment.SetLib

universe u

variable {V : Type u} [IndLib V]

/-- **A definition whose value is a member of its type installs**: its set is its value's (`defVal`), every stored constant keeps its set. -/
theorem install_value {adm : Name → List Nat → Prop} {env : Env} {c : Name} {ci : ConstInfo} {v : Expr}
    (hs : Env.Scoped env) (m : BlockModel V adm env) (hfresh : env.find? c = none) (hkind : ci.kind = .defn v)
    (hts : Expr.Scoped env ci.lparams 0 ci.type) (hvs : Expr.Scoped env ci.lparams 0 v)
    (hx : ∀ (φ : Name → Nat) (ρ : Nat → V) (ls : List Level), ls.length = ci.lparams.length → adm c (ls.map (Level.eval φ)) →
      WellDenoted m.M φ ρ (ci.type.instL ci.lparams ls) ∧ IsTy (interp m.M φ ρ (ci.type.instL ci.lparams ls)) ∧
      WellDenoted m.M φ ρ (v.instL ci.lparams ls) ∧ interp m.M φ ρ (v.instL ci.lparams ls) ∈ˢ interp m.M φ ρ (ci.type.instL ci.lparams ls)) :
    ∃ m' : BlockModel V adm (env.add c ci), (∀ n, (env.find? n).isSome → ∀ ls, m'.M n ls = m.M n ls) ∧ ∀ ls, m'.M c ls = defVal m.M ci v ls := by
  obtain ⟨M', hM'c, hM'n⟩ : ∃ M' : Name → List Nat → V,
      (∀ ls, M' c ls = defVal m.M ci v ls) ∧ (∀ n, n ≠ c → ∀ ls, M' n ls = m.M n ls) :=
    ⟨fun n ls => if n = c then defVal m.M ci v ls else m.M n ls, fun ls => by simp, fun n hn ls => by simp [hn]⟩
  have hM' : ∀ n, (env.find? n).isSome → ∀ ls, m.M n ls = M' n ls :=
    fun n hn ls => (hM'n n (Env.ne_of_isSome_find? hn hfresh) ls).symm
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : EnvModel V adm env, m₀.M = M' := ⟨m.toEnvModel.transport hs M' hM', rfl⟩
  have hval : ∀ (φ : Name → Nat) (ρ : Nat → V) (ls : List Level), ls.length = ci.lparams.length →
      M' c (ls.map (Level.eval φ)) = interp M' φ ρ (v.instL ci.lparams ls) :=
    fun φ ρ ls hlen => by rw [hM'c, defVal_eq hvs hM' φ ρ hlen]
  have hnew : ∀ (φ : Name → Nat) (ρ : Nat → V) (ls : List Level), ls.length = ci.lparams.length → adm c (ls.map (Level.eval φ)) →
      WellDenoted M' φ ρ (ci.type.instL ci.lparams ls) ∧ IsTy (interp M' φ ρ (ci.type.instL ci.lparams ls)) ∧
      WellDenoted M' φ ρ (v.instL ci.lparams ls) ∧ interp M' φ ρ (v.instL ci.lparams ls) ∈ˢ interp M' φ ρ (ci.type.instL ci.lparams ls) := by
    intro φ ρ ls hlen hadm
    have hT := consts_agree hts hM' ls
    have hv := consts_agree hvs hM' ls
    have := hx φ ρ ls hlen hadm
    rwa [WellDenoted_consts hT, interp_consts hT, WellDenoted_consts hv, interp_consts hv] at this
  obtain ⟨m₁, h₁, h₂⟩ : ∃ m' : EnvModel V adm (env.add c ci), (∀ n, (env.find? n).isSome → ∀ ls, m'.M n ls = m.M n ls) ∧
      ∀ ls, m'.M c ls = defVal m.M ci v ls := by
    refine ⟨{ M := M', type_ok := ?_, unfold := ?_, rec_rules := ?_,
                rec_rules_nested := ?_, ind_fib := ?_, rec_rules_slot := ?_, rec_rules_k := ?_ },
      fun n hn ls => hM'n n (Env.ne_of_isSome_find? hn hfresh) ls,
      hM'c⟩
    · -- `type_ok`
      intro n ci' hfind φ ρ ls hlen hadm
      rw [Env.find?_add] at hfind
      split at hfind
      · rename_i h
        cases hfind
        subst h
        have := hnew φ ρ ls hlen hadm
        rw [hval φ ρ ls hlen]
        exact ⟨this.1, this.2.1, this.2.2.2⟩
      · have := m₀.type_ok n ci' hfind φ ρ ls hlen hadm
        rwa [hm₀] at this
    · -- `unfold`
      intro n ci' v' hfind hv' φ ρ ls hlen hadm
      rw [Env.find?_add] at hfind
      split at hfind
      · rename_i h
        cases hfind
        subst h
        simp only [ConstInfo.value?, hkind, ConstKind.value?, Option.some.injEq] at hv'
        subst hv'
        exact ⟨(hnew φ ρ ls hlen hadm).2.2.1, (hval φ ρ ls hlen).symm⟩
      · have := m₀.unfold n ci' v' hfind hv' φ ρ ls hlen hadm
        rwa [hm₀] at this
    · -- `rec_rules`: the new constant is a definition, not a recursor
      intro n ci' nP nM nMin nI rules hfind hk rl hrl hinst cij hcij
      rw [Env.find?_add] at hfind
      split at hfind
      · cases hfind
        rw [hkind] at hk
        cases hk
      · have hctor := ((hs n ci' hfind).2.2 nP nM nMin nI rules hk rl hrl).2
        rw [Env.find?_add_of_ne env ci (Env.ne_of_isSome_find? hctor hfresh)] at hcij
        have := m₀.rec_rules n ci' nP nM nMin nI rules hfind hk rl hrl hinst cij hcij
        rwa [hm₀] at this
    · -- `rec_rules_nested`: likewise
      intro n ci' nP nM nMin nI rules hfind hk rl hrl lvs pinst hinst cij I nPc nf hcij hcijk
      rw [Env.find?_add] at hfind
      split at hfind
      · cases hfind
        rw [hkind] at hk
        cases hk
      · have hctor := ((hs n ci' hfind).2.2 nP nM nMin nI rules hk rl hrl).2
        rw [Env.find?_add_of_ne env ci (Env.ne_of_isSome_find? hctor hfresh)] at hcij
        have := m₀.rec_rules_nested n ci' nP nM nMin nI rules hfind hk rl hrl lvs pinst hinst cij I
          nPc nf hcij hcijk
        rwa [hm₀] at this
    · -- `ind_fib`: the new constant is a definition, not a type former
      intro n ci' nP nI cs S' hfind hk
      rw [Env.find?_add] at hfind
      split at hfind
      · cases hfind
        rw [hkind] at hk
        cases hk
      · have := m₀.ind_fib n ci' nP nI cs S' hfind hk
        rwa [hm₀] at this
    · -- `rec_rules_slot`: likewise
      intro n ci' nP nM nMin nI rules hfind hk rl hrl cij hcij
      rw [Env.find?_add] at hfind
      split at hfind
      · cases hfind
        rw [hkind] at hk
        cases hk
      · have hctor := ((hs n ci' hfind).2.2 nP nM nMin nI rules hk rl hrl).2
        rw [Env.find?_add_of_ne env ci (Env.ne_of_isSome_find? hctor hfresh)] at hcij
        have := m₀.rec_rules_slot n ci' nP nM nMin nI rules hfind hk rl hrl cij hcij
        rwa [hm₀] at this
    · -- `rec_rules_k`: the new constant is a definition, not a recursor
      intro n ci' nP nM nMin nI rules hfind hk rl hrl hkr
      rw [Env.find?_add] at hfind
      split at hfind
      · cases hfind
        rw [hkind] at hk
        cases hk
      · have := m₀.rec_rules_k n ci' nP nM nMin nI rules hfind hk rl hrl hkr
        rwa [hm₀] at this
  refine ⟨{ toEnvModel := m₁, blocks := ?_ }, h₁, h₂⟩
  intro K ci' nP nI cs spec hfind hk
  rw [Env.find?_add] at hfind
  split at hfind
  · cases hfind
    rw [hkind] at hk
    cases hk
  · exact IndSpec.BlockLaw_add spec
      (IndSpec.BlockLaw_transport spec (fun n hn ls => (h₁ n hn ls).symm) (m.blocks K ci' nP nI cs spec hfind hk)) c ci hfresh

end BoundedFragment
