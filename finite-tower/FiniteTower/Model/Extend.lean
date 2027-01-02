/-
SPDX-License-Identifier: Apache-2.0
Changed copy, by way of BoundedFragment/InstallDef.lean, of con-leche's whitepaper/Fragment/InstallDef.lean (github.com/leanprover/con-leche at 4d39834,
Apache License 2.0). Part of finite-tower 0.4.0.
-/
import FiniteTower.Model.Hygiene
import FiniteTower.Model.Tele
import Fragment.Holds
import Fragment.InstallDef


/-!
# One more constant

The laws of an environment's model read a constant only through its type, its value and its rules, so they pass from one assignment to
another that agrees on what is stored (`transport`); and a model is extended by a definition or a statement (`extend`).
-/

namespace FiniteTower
open Fragment
open TowerLib TowerIndLib

universe u

/-! Class-free, so not copied (imported from the unchanged `Fragment.InstallDef`):
`Env.find?_add_self`, `Env.find?_add_of_ne`, `Env.isSome_find?_add`, `Env.ne_of_isSome_find?`,
`Expr.Scoped.add`, `Env.Scoped`, `Env.Scoped.empty`, `Env.Scoped.add`, `piBodyV_consts`,
`consts_agree`, `Env.Scoped.add_def`. -/

/-! ## The value walks read the model through the telescope -/

variable {V : Type u} [TowerIndLib V]

/-- The value walks read the model only through the telescope's
constants. -/
theorem TeleFitV_congr_model {M M' : Name → List Nat → V} {φ : Name → Nat} :
    ∀ {ρ : Nat → V} {T : Expr} {vs : List V}, (∀ c ∈ T.consts, ∀ ls, M c ls = M' c ls) →
      (TeleFitV M φ ρ T vs ↔ TeleFitV M' φ ρ T vs)
  | ρ, T, [], _ => ⟨fun _ => TeleFitV_nil M' φ ρ T, fun _ => TeleFitV_nil M φ ρ T⟩
  | ρ, T, v :: vs, h => by
    cases T with
    | pi A B =>
      rw [Expr.consts_pi] at h
      rw [TeleFitV_pi_cons, TeleFitV_pi_cons,
        interp_consts fun c hc => h c (List.mem_append_left _ hc),
        TeleFitV_congr_model fun c hc => h c (List.mem_append_right _ hc)]
    | _ => exact Iff.rfl

/-! ## Transport -/

section LawCongr

variable {adm : Name → List Nat → Prop} {M M' : Name → List Nat → V} {c : Name} {ci cij : ConstInfo}
  {rl : RecRule}

/-- The plain ι law reads the assignment at the recursor, the rule's
constructor and the constants of the two types and the rule's
right-hand side only. -/
theorem RecRuleLaw.congr {nP nB nI : Nat}
    (hT : ∀ us, ∀ d ∈ (ci.type.instL ci.lparams us).consts, ∀ ls, M d ls = M' d ls)
    (hTj : ∀ us, ∀ d ∈ (cij.type.instL cij.lparams us).consts, ∀ ls, M d ls = M' d ls)
    (hR : ∀ us, ∀ d ∈ (rl.rhs.instL ci.lparams us).consts, ∀ ls, M d ls = M' d ls)
    (hc : ∀ ls, M c ls = M' c ls) (hctor : ∀ ls, M rl.ctor ls = M' rl.ctor ls)
    (law : RecRuleLaw adm M c ci nP nB nI rl cij) : RecRuleLaw adm M' c ci nP nB nI rl cij := by
  intro φ ρ us usj xs ys h1 h2 ha hb h3 h4 hfit1 hfit2 hlv hps hidx hne
  rw [← hctor, ← TeleFitV_congr_model (hT us)] at hfit1
  rw [← TeleFitV_congr_model (hTj usj)] at hfit2
  have hidx' : ∀ (B : Expr) (ρ' : Nat → V) (I : Name) (lsI : List Level) (rps ridx : List Expr),
      piBodyV ρ (cij.type.instL cij.lparams usj) ys = some (B, ρ') →
      B = Expr.mkAppN (.const I lsI) (rps ++ ridx) → rps.length = nP →
      ∀ p ∈ (ridx.map (interp M φ ρ')).zip (xs.drop nB),
        p.1 ≠ pt → p.2 ≠ pt → p.1 = p.2 := by
    intro B ρ' I lsI rps ridx hpb hB hlen
    have hmap : ridx.map (interp M φ ρ') = ridx.map (interp M' φ ρ') := by
      apply List.map_congr_left
      intro e he
      apply interp_consts
      intro d hd ls
      apply hTj usj
      apply piBodyV_consts hpb
      rw [hB, Expr.consts_mkAppN, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨e, List.mem_append_right _ he, hd⟩
    rw [hmap]
    exact hidx B ρ' I lsI rps ridx hpb hB hlen
  have res := law φ ρ us usj xs ys h1 h2 ha hb h3 h4 hfit1 hfit2 hlv hps hidx' (by rwa [hc, hctor])
  rwa [hc, hctor, interp_consts (hR us), WellDenoted_consts (hR us)] at res

/-- The fibre law reads the assignment at the type former and its
type's constants only. -/
theorem IndFibLaw.congr {I : Name} {nP nI : Nat} {S : IndSpec}
    (hT : ∀ us, ∀ d ∈ (ci.type.instL ci.lparams us).consts, ∀ ls, M d ls = M' d ls)
    (hI : ∀ ls, M I ls = M' I ls) (law : IndFibLaw adm M I ci nP nI S) :
    IndFibLaw adm M' I ci nP nI S := by
  intro φ ρ ls vs h1 ha h2 hfit
  rw [← TeleFitV_congr_model (hT ls)] at hfit
  rw [← hI]
  exact law φ ρ ls vs h1 ha h2 hfit

/-- The slot law reads the assignment at the recursor, the rule's
constructor and the recursor's type's constants only. -/
theorem RecRuleSlotLaw.congr {nI : Nat}
    (hT : ∀ us, ∀ d ∈ (ci.type.instL ci.lparams us).consts, ∀ ls, M d ls = M' d ls)
    (hc : ∀ ls, M c ls = M' c ls) (hctor : ∀ ls, M rl.ctor ls = M' rl.ctor ls)
    (law : RecRuleSlotLaw adm M c ci nI rl cij) : RecRuleSlotLaw adm M' c ci nI rl cij := by
  intro φ ρ us usj xs ys h1 h2 ha hb h3 hfit hlv
  rw [← TeleFitV_congr_model (hT us)] at hfit
  have res := law φ ρ us usj xs ys h1 h2 ha hb h3 hfit hlv
  rwa [hc, hctor] at res

/-- The K law reads the assignment at the recursor and the constants
of its type and the rule's right-hand side only. -/
theorem RecRuleLawK.congr {nB nI : Nat}
    (hT : ∀ us, ∀ d ∈ (ci.type.instL ci.lparams us).consts, ∀ ls, M d ls = M' d ls)
    (hR : ∀ us, ∀ d ∈ (rl.rhs.instL ci.lparams us).consts, ∀ ls, M d ls = M' d ls)
    (hc : ∀ ls, M c ls = M' c ls) (law : RecRuleLawK adm M c ci nB nI rl) :
    RecRuleLawK adm M' c ci nB nI rl := by
  intro φ ρ us vs h1 ha h2 hfit hne
  rw [← TeleFitV_congr_model (hT us)] at hfit
  have res := law φ ρ us vs h1 ha h2 hfit (by rwa [hc])
  rwa [hc, interp_consts (hR us), WellDenoted_consts (hR us)] at res

end LawCongr

/-- A model's laws survive changing the assignment away from the
stored names: every stored term mentions only stored constants. -/
def EnvModel.transport {adm : Name → List Nat → Prop} {env : Env} (m : EnvModel V adm env)
    (hs : Env.Scoped env) (M' : Name → List Nat → V)
    (h : ∀ c, (env.find? c).isSome → ∀ ls, m.M c ls = M' c ls) :
    EnvModel V adm env where
  M := M'
  type_ok := fun c ci hfind φ ρ ls hlen hadm => by
    have hc := consts_agree (hs c ci hfind).1 h ls
    have := m.type_ok c ci hfind φ ρ ls hlen hadm
    rwa [WellDenoted_consts hc, interp_consts hc, h c (by simp [hfind])] at this
  unfold := fun c ci v hfind hv φ ρ ls hlen hadm => by
    have hc := consts_agree ((hs c ci hfind).2.1 v hv) h ls
    have := m.unfold c ci v hfind hv φ ρ ls hlen hadm
    rwa [WellDenoted_consts hc, interp_consts hc, h c (by simp [hfind])] at this
  rec_rules := fun c ci nP nM nMin nI rules hfind hkind rl hrl hinst cij hcij =>
    (m.rec_rules c ci nP nM nMin nI rules hfind hkind rl hrl hinst cij hcij).congr
      (consts_agree (hs c ci hfind).1 h) (consts_agree (hs rl.ctor cij hcij).1 h)
      (consts_agree ((hs c ci hfind).2.2 nP nM nMin nI rules hkind rl hrl).1 h)
      (h c (by simp [hfind])) (h rl.ctor (by simp [hcij]))
  ind_fib := fun I ci nP nI cs S' hfind hkind =>
    (m.ind_fib I ci nP nI cs S' hfind hkind).congr (consts_agree (hs I ci hfind).1 h)
      (h I (by simp [hfind]))
  rec_rules_slot := fun c ci nP nM nMin nI rules hfind hkind rl hrl cij hcij =>
    (m.rec_rules_slot c ci nP nM nMin nI rules hfind hkind rl hrl cij hcij).congr
      (consts_agree (hs c ci hfind).1 h) (h c (by simp [hfind])) (h rl.ctor (by simp [hcij]))
  rec_rules_k := fun c ci nP nM nMin nI rules hfind hkind rl hrl hk =>
    (m.rec_rules_k c ci nP nM nMin nI rules hfind hkind rl hrl hk).congr
      (consts_agree (hs c ci hfind).1 h)
      (consts_agree ((hs c ci hfind).2.2 nP nM nMin nI rules hkind rl hrl).1 h)
      (h c (by simp [hfind]))

/-- The transported model's assignment is the new one. -/
theorem EnvModel.transport_M {adm : Name → List Nat → Prop} {env : Env} (m : EnvModel V adm env)
    (hs : Env.Scoped env) (M' : Name → List Nat → V)
    (h : ∀ c, (env.find? c).isSome → ∀ ls, m.M c ls = M' c ls) :
    (m.transport hs M' h).M = M' := rfl

/-- **A model of an environment gives one of the environment with one more constant**, a definition or a statement: of a type that is well-denoted, with a
well-denoted term for its value that is a member of the type. The new constant is what the term denotes. (con-leche does this twice, in `install_def` and
`install_thm`.) -/
theorem extend {adm : Name → List Nat → Prop} {env : Env} {c : Name} {ci : ConstInfo} {v : Expr} (hs : Env.Scoped env) (m : EnvModel V adm env)
    (hfresh : env.find? c = none) (hlp : ci.lparams = []) (hk : ci.kind = .assumed ∨ ci.kind = .defn v)
    (hty : Expr.Scoped env [] 0 ci.type) (hv : Expr.Scoped env [] 0 v)
    (hsem : ∀ (φ : Name → Nat) (ρ : Nat → V), WellDenoted adm m.M φ ρ ci.type ∧ IsTy (interp m.M φ ρ ci.type) ∧ WellDenoted adm m.M φ ρ v ∧
      interp m.M φ ρ v ∈ˢ interp m.M φ ρ ci.type) :
    ∃ m' : EnvModel V adm (env.add c ci), (∀ n, (env.find? n).isSome → ∀ ls, m'.M n ls = m.M n ls) ∧
      ∀ φ ρ, m'.M c [] = interp m.M φ ρ v := by
  -- The value has no free variables or level parameters.
  let M' : Name → List Nat → V := fun n ls =>
    if n = c then interp m.M (fun _ => 0) (fun _ => pt) v else m.M n ls
  have hval (φ : Name → Nat) (ρ : Nat → V) (ls : List Nat) :
      M' c ls = interp m.M φ ρ v := by
    simp only [M', ite_eq_left rfl]
    rw [interp_lparams (φ' := φ) hv.2.2 (by simp),
      interp_closedAt (ρ' := ρ) hv.1 (fun i hi => absurd hi (Nat.not_lt_zero i))]
  have hM : ∀ n, (env.find? n).isSome → ∀ ls, m.M n ls = M' n ls := by
    intro n hn ls
    simp only [M', ite_eq_right (Env.ne_of_isSome_find? hn hfresh)]
  let m₀ := m.transport hs M' hM
  -- A recursor or inductive family must already have been stored.
  have old {n : Name} {ci' : ConstInfo} (hf : (env.add c ci).find? n = some ci')
      (hne : ci'.kind ≠ ci.kind) : env.find? n = some ci' := by
    rw [Env.find?_add] at hf
    split at hf
    · cases hf
      exact absurd rfl hne
    · exact hf
  have recOld {n : Name} {ci' : ConstInfo} {a b d e : Nat} {rs : List RecRule}
      (hf : (env.add c ci).find? n = some ci') (hr : ci'.kind = .recursor a b d e rs) :
      env.find? n = some ci' := by
    apply old hf
    rcases hk with h | h <;> rw [hr, h] <;> exact nofun
  have ctorOld {n : Name} {ci' : ConstInfo} (hn : (env.find? n).isSome)
      (hf : (env.add c ci).find? n = some ci') : env.find? n = some ci' := by
    rwa [Env.find?_add_of_ne env ci (Env.ne_of_isSome_find? hn hfresh)] at hf
  refine ⟨{ M := M', type_ok := ?_, unfold := ?_, rec_rules := ?_,
            ind_fib := ?_, rec_rules_slot := ?_, rec_rules_k := ?_ },
    fun n hn ls => (hM n hn ls).symm, fun φ ρ => hval φ ρ []⟩
  · intro n ci' hfind φ ρ ls hlen hadm
    rw [Env.find?_add] at hfind
    split at hfind
    · subst n
      cases hfind
      have ht : ∀ d ∈ ci.type.consts, ∀ us, m.M d us = M' d us :=
        fun d hd => hM d (hty.2.1 d hd)
      rw [hlp, WellDenoted_instL, interp_instL, ← WellDenoted_consts ht, ← interp_consts ht,
        hval φ ρ]
      have h := hsem φ ρ
      exact ⟨h.1, h.2.1, h.2.2.2⟩
    · exact m₀.type_ok n ci' hfind φ ρ ls hlen hadm
  · intro n ci' v' hfind hv' φ ρ ls hlen hadm
    rw [Env.find?_add] at hfind
    split at hfind
    · subst n
      cases hfind
      rcases hk with h | h
      · simp [ConstInfo.value?, h, ConstKind.value?] at hv'
      simp only [ConstInfo.value?, h, ConstKind.value?, Option.some.injEq] at hv'
      subst v'
      have hvM : ∀ d ∈ v.consts, ∀ us, m.M d us = M' d us :=
        fun d hd => hM d (hv.2.1 d hd)
      rw [hlp, WellDenoted_instL, interp_instL, ← WellDenoted_consts hvM, ← interp_consts hvM]
      exact ⟨(hsem φ ρ).2.2.1, (hval φ ρ _).symm⟩
    · exact m₀.unfold n ci' v' hfind hv' φ ρ ls hlen hadm
  · intro n ci' nP nM nMin nI rules hf hr rl hrl hinst cij hcij
    have hf' := recOld hf hr
    have hc := ((hs n ci' hf').2.2 nP nM nMin nI rules hr rl hrl).2
    exact m₀.rec_rules n ci' nP nM nMin nI rules hf' hr rl hrl hinst cij (ctorOld hc hcij)
  · intro n ci' nP nI cs S hf hi
    refine m₀.ind_fib n ci' nP nI cs S (old hf ?_) hi
    rcases hk with h | h <;> rw [hi, h] <;> exact nofun
  · intro n ci' nP nM nMin nI rules hf hr rl hrl cij hcij
    have hf' := recOld hf hr
    have hc := ((hs n ci' hf').2.2 nP nM nMin nI rules hr rl hrl).2
    exact m₀.rec_rules_slot n ci' nP nM nMin nI rules hf' hr rl hrl cij (ctorOld hc hcij)
  · intro n ci' nP nM nMin nI rules hf hr
    exact m₀.rec_rules_k n ci' nP nM nMin nI rules (recOld hf hr) hr

end FiniteTower
