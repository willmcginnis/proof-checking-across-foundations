/-
SPDX-License-Identifier: Apache-2.0
Part of zf-wider 0.3.0. The part of zf-stages' InstallDef.lean and InstallThm.lean and BlockModel.lean that speaks of the condition, for the wider one; adapted there from
con-leche (github.com/leanprover/con-leche), whitepaper/Fragment at 4d39834, Apache License 2.0, a copy in zf-stages/LICENSE-con-leche.
CHANGED: the shape is the wider one, and the model keeps `OneLaw`.
-/
import ZfWider.Sound
import ZfWider.Law
import ZfStages.BlockModel

/-!
# Installing a definition or a theorem

-/

namespace ZfStages.Wider
open Fragment
open ZfStages ZfStages.SetLib ZfStages.IndLib

universe u

variable {V : Type u} [IndLib V] [LevelOracle] {H : Heads}

/-- **Installing a definition preserves having a model**: the old
environment's stored syntax has the shape (`hE`), and so has the new constant's (`hci`: its type may stand as a type
and its value as a value).  The new constant's set is its value's (`defVal`); every stored constant
keeps its set. -/
theorem install_def {env : Env} {c : Name} {ci : ConstInfo}
    (hs : Env.Scoped env) (m : EnvModel V env)
    (hE : EnvShape H env) (hO : OneLaw H m) (hci : CIShape H ci)
    (hok : DefOk env c ci) :
    ∃ m' : EnvModel V (env.add c ci), (∀ n, (env.find? n).isSome → ∀ ls, m'.M n ls = m.M n ls) ∧
      ∀ v, ci.kind = .defn v → ∀ ls, m'.M c ls = defVal m.M ci v ls := by
  have hvs' := hok.value_scoped
  obtain ⟨hfresh, ⟨s, u, hT, hsu⟩, ⟨v, T, hkind, hv, hd, _⟩, _⟩ := hok
  have hvs := hvs' v hkind
  -- The new assignment: the value's set at `c`, the old sets elsewhere.
  obtain ⟨M', hM'c, hM'n⟩ : ∃ M' : Name → List Nat → V,
      (∀ ls, M' c ls = defVal m.M ci v ls) ∧ (∀ n, n ≠ c → ∀ ls, M' n ls = m.M n ls) :=
    ⟨fun n ls => if n = c then defVal m.M ci v ls else m.M n ls, fun ls => by simp,
      fun n hn ls => by simp [hn]⟩
  have hM' : ∀ n, (env.find? n).isSome → ∀ ls, m.M n ls = M' n ls :=
    fun n hn ls => (hM'n n (Env.ne_of_isSome_find? hn hfresh) ls).symm
  -- The old laws, at the new assignment.
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : EnvModel V env, m₀.M = M' := ⟨m.transport hs M' hM', rfl⟩
  have hO₀ : OneLaw H m₀ := hO.of_agree (fun c hc ls => by rw [hm₀]; exact (hM' c hc ls).symm) fun _ _ _ hf _ => hf
  -- The new constant's laws, from soundness at the transported model.
  have hval : ∀ (φ : Name → Nat) (ρ : Nat → V) (ls : List Level), ls.length = ci.lparams.length →
      M' c (ls.map (Level.eval φ)) = interp M' φ ρ (v.instL ci.lparams ls) :=
    fun φ ρ ls hlen => by rw [hM'c, defVal_eq hvs hM' φ ρ hlen]
  have hnew : ∀ (φ : Name → Nat) (ρ : Nat → V) (ls : List Level), ls.length = ci.lparams.length →
      WellDenoted M' φ ρ (ci.type.instL ci.lparams ls) ∧
      IsTy (interp M' φ ρ (ci.type.instL ci.lparams ls)) ∧
      WellDenoted M' φ ρ (v.instL ci.lparams ls) ∧
      interp M' φ ρ (v.instL ci.lparams ls) ∈ˢ interp M' φ ρ (ci.type.instL ci.lparams ls) := by
    intro φ ρ ls hlen
    have hTt : Typ H ci.type := hci.1
    have hvb : Val H v := by
      have h := hci.2
      rw [hkind] at h
      exact h
    have hTs := type_sound m₀ (Level.substVal φ ci.lparams ls) hE hO₀ ctxTyp_nil hTt hT hsu
    have hTw := hTs.wd ρ (Sat_nil _ _ _)
    have hTty := hTs.ty ρ (Sat_nil _ _ _)
    have hvsem := (infer_sound (m := m₀) (φ := Level.substVal φ ci.lparams ls) hE hO₀ hv ctxTyp_nil
      (typ_of_val hvb)).val hvb ρ (Sat_nil _ _ _)
    have heq := defeq_sound (m := m₀) (φ := Level.substVal φ ci.lparams ls) hE hO₀ hd ctxTyp_nil
      (infer_typ hE hv ctxTyp_nil (typ_of_val hvb)) hTt ρ (Sat_nil _ _ _)
      hvsem.2.1 hTw hvsem.2.2.1.ne_pt hTty.ne_pt
    rw [hm₀] at hTw hTty hvsem heq
    rw [WellDenoted_instL, WellDenoted_instL, interp_instL, interp_instL, ← heq]
    exact ⟨hTw, heq ▸ hTty, hvsem.1, hvsem.2.2.2⟩
  refine ⟨{ M := M', type_ok := ?_, unfold := ?_, rec_rules := ?_,
              ind_fib := ?_, rec_rules_slot := ?_, rec_rules_k := ?_ },
    fun n hn ls => hM'n n (Env.ne_of_isSome_find? hn hfresh) ls,
    fun v' hv' ls => by rw [hkind] at hv'; cases hv'; exact hM'c ls⟩
  · -- `type_ok`
    intro n ci' hfind φ ρ ls hlen
    rw [Env.find?_add] at hfind
    split at hfind
    · rename_i h
      cases hfind
      subst h
      have := hnew φ ρ ls hlen
      rw [hval φ ρ ls hlen]
      exact ⟨this.1, this.2.1, this.2.2.2⟩
    · have := m₀.type_ok n ci' hfind φ ρ ls hlen
      rwa [hm₀] at this
  · -- `unfold`
    intro n ci' v' hfind hv' φ ρ ls hlen
    rw [Env.find?_add] at hfind
    split at hfind
    · rename_i h
      cases hfind
      subst h
      simp only [ConstInfo.value?, hkind, ConstKind.value?, Option.some.injEq] at hv'
      subst hv'
      exact ⟨(hnew φ ρ ls hlen).2.2.1, (hval φ ρ ls hlen).symm⟩
    · have := m₀.unfold n ci' v' hfind hv' φ ρ ls hlen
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

omit [LevelOracle] in
/-- **A theorem's definition has the shape**: the definition with the
proof as its value, as `install_thm` installs it. -/
theorem ciShape_defn_of_thm {c : Name} {ci : ConstInfo} {v : Expr} (hD : DeclShape H (.thm c ci v)) :
    CIShape H { ci with kind := .defn v } := ⟨hD.1.1.1, hD.2⟩

/-- **Installing a definition preserves having a block model** (the shape of the stored syntax as in
`install_def`). -/
theorem install_def' {env : Env} {c : Name} {ci : ConstInfo}
    (hs : Env.Scoped env) (m : BlockModel V env)
    (hE : EnvShape H env) (hO : OneLaw H m.toEnvModel) (hci : CIShape H ci)
    (hok : DefOk env c ci) :
    ∃ m' : BlockModel V (env.add c ci), (∀ n, (env.find? n).isSome → ∀ ls, m'.M n ls = m.M n ls) ∧
      ∀ v, ci.kind = .defn v → ∀ ls, m'.M c ls = defVal m.M ci v ls := by
  obtain ⟨m', hm', hval⟩ := install_def hs m.toEnvModel hE hO hci hok
  refine ⟨{ toEnvModel := m', blocks := ?_ }, hm', hval⟩
  intro K ci' nP nI cs spec hfind hkind
  rw [Env.find?_add] at hfind
  split at hfind
  · cases hfind
    obtain ⟨v, T, hk, -⟩ := hok.2.2.1
    rw [hk] at hkind
    cases hkind
  · exact IndSpec.BlockLaw_add spec
      (IndSpec.BlockLaw_transport spec (fun n hn ls => (hm' n hn ls).symm)
        (m.blocks K ci' nP nI cs spec hfind hkind)) c ci hok.1

/-- **Installing a theorem preserves having a block model** (con-leche's `install_thm`): install its
proof as a definition, then hide the value.  Every stored constant
keeps its set, and the theorem's is its proof's (`defVal`). -/
theorem install_thm' {env : Env} {c : Name} {ci : ConstInfo} {v : Expr}
    (hs : Env.Scoped env) (m : BlockModel V env) (hE : EnvShape H env) (hO : OneLaw H m.toEnvModel)
    (hD : DeclShape H (.thm c ci v)) (hok : ThmOk env c ci v) :
    ∃ m' : BlockModel V (env.add c ci), (∀ n, (env.find? n).isSome → ∀ ls, m'.M n ls = m.M n ls) ∧
      ∀ ls, m'.M c ls = defVal m.M { ci with kind := .defn v } v ls := by
  obtain ⟨m₁, hagree, hval⟩ := install_def' hs m hE hO (ciShape_defn_of_thm hD) hok.2.1
  exact ⟨(m₁.hide (· == c)).congr (find?_hide_add_defn hok.1), hagree, hval v rfl⟩

end ZfStages.Wider
