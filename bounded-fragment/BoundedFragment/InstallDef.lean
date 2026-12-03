/-
SPDX-License-Identifier: Apache-2.0
Copied from con-leche (github.com/leanprover/con-leche), whitepaper/Fragment/InstallDef.lean at commit
4d3983423b57b7aa127118e1677517e5b40b959e,
Apache License 2.0, a copy in bounded-fragment/LICENSE-con-leche;
part of bounded-fragment.
CHANGED: classic file in namespace BoundedFragment, over the bounded `IndLib` and the restated
`EnvModel V adm env`; `RecRuleLaw.congr`, `RecRuleLawN.congr`, `IndFibLaw.congr`,
`RecRuleSlotLaw.congr`, `RecRuleLawK.congr`, `EnvModel.transport`, `EnvModel.transport_M` take the
parameter `adm` (the laws already carry the restriction; transport keeps `adm`); `install_def` takes
`adm`, `hE : EnvBelow adm bound env` (the old environment's stored syntax is `Below` at every
admissible use) and `hci : CIBelow adm bound c ci` (the new constant's is), and runs the bounded
soundness (BoundedFragment/Sound.lean) at the same valuation as upstream, `Level.substVal φ
ci.lparams ls`, where `Below` of each subject comes from `hci` through `below_instL`; the new
constant's laws are asked at admissible valuations only (what the restated `EnvModel` asks). The
class-free declarations are not copied (imported from the unchanged `Fragment.InstallDef`):
`Env.find?_add_self`, `Env.find?_add_of_ne`, `Env.isSome_find?_add`, `Env.ne_of_isSome_find?`,
`Expr.Scoped.add`, `Env.Scoped`, `Env.Scoped.empty`, `Env.Scoped.add`, `piBodyV_consts`,
`consts_agree`, `Env.Scoped.add_def`.
-/

import BoundedFragment.Sound
import BoundedFragment.IndCommon
import Fragment.InstallDef


/-!
# Installing a definition

The first of the two ways the environment grows: a definition the
checker accepts (`DefOk`, `Decl.lean`) is added, and having a model
(`EnvModel`, `EnvModel.lean`) is preserved.  The new constant's set is
its value's denotation at the positional valuation of its level
parameters (`defVal`); the old constants keep their sets.

Two pieces of bookkeeping carry the argument:

* **A closed environment** (`Env.Scoped`): every stored term is in
  scope of the environment itself, so no stored term mentions the
  fresh name — which is why the old laws survive the new assignment
  (`EnvModel.transport`: a model's laws read the assignment only at
  the constants the stored terms mention, `Hygiene.lean`).
* **The value's set is its denotation at every use**
  (`defVal_eq`): the value is closed, so the environment is
  irrelevant; it mentions no fresh constant, so the old and the new
  assignment agree on it; and it uses only its own level parameters,
  at which the positional valuation is the use's substituted
  valuation (`valOf_map_eval`).

The three laws for the new constant then come from soundness
(`Sound.lean`) at the transported model: the declared type is
well-denoted (`Infer`), the value is a member of it (`Infer` and
`DefEq`), and the value denotes the constant (`defVal_eq`).
Con-leche: `ConLeche/Model/Install.lean`.
-/

namespace BoundedFragment
open Fragment
open BoundedFragment.SetLib

universe u

/-! Class-free, so not copied (imported from the unchanged `Fragment.InstallDef`):
`Env.find?_add_self`, `Env.find?_add_of_ne`, `Env.isSome_find?_add`, `Env.ne_of_isSome_find?`,
`Expr.Scoped.add`, `Env.Scoped`, `Env.Scoped.empty`, `Env.Scoped.add`, `piBodyV_consts`,
`consts_agree`, `Env.Scoped.add_def`. -/

/-! ## The value walks read the model through the telescope -/

variable {V : Type u} [IndLib V]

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

/-- The nested ι law reads the assignment as the plain one. -/
theorem RecRuleLawN.congr {nPc nB nI : Nat}
    (hT : ∀ us, ∀ d ∈ (ci.type.instL ci.lparams us).consts, ∀ ls, M d ls = M' d ls)
    (hTj : ∀ us, ∀ d ∈ (cij.type.instL cij.lparams us).consts, ∀ ls, M d ls = M' d ls)
    (hR : ∀ us, ∀ d ∈ (rl.rhs.instL ci.lparams us).consts, ∀ ls, M d ls = M' d ls)
    (hc : ∀ ls, M c ls = M' c ls) (hctor : ∀ ls, M rl.ctor ls = M' rl.ctor ls)
    (law : RecRuleLawN adm M c ci nPc nB nI rl cij) : RecRuleLawN adm M' c ci nPc nB nI rl cij := by
  intro φ ρ us usj xs ys h1 h2 ha hb h3 h4 hfit1 hfit2 hidx hne
  rw [← hctor, ← TeleFitV_congr_model (hT us)] at hfit1
  rw [← TeleFitV_congr_model (hTj usj)] at hfit2
  have hidx' : ∀ (B : Expr) (ρ' : Nat → V) (I : Name) (lsI : List Level) (rps ridx : List Expr),
      piBodyV ρ (cij.type.instL cij.lparams usj) ys = some (B, ρ') →
      B = Expr.mkAppN (.const I lsI) (rps ++ ridx) → rps.length = nPc →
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
  have res := law φ ρ us usj xs ys h1 h2 ha hb h3 h4 hfit1 hfit2 hidx' (by rwa [hc, hctor])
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
  rec_rules_nested := fun c ci nP nM nMin nI rules hfind hkind rl hrl lvs pinst hinst cij I nPc nf
      hcij hcijk =>
    (m.rec_rules_nested c ci nP nM nMin nI rules hfind hkind rl hrl lvs pinst hinst cij I nPc nf
      hcij hcijk).congr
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

/-! ## The value's set -/

/-- The value's set at concrete levels: read at the positional
valuation, in the closed environment. -/
noncomputable def defVal (M : Name → List Nat → V) (ci : ConstInfo) (v : Expr) (ls : List Nat) : V :=
  interp M (valOf ci.lparams ls) base v

/-- **The value's set is its denotation at every use.**  At a use
under a valuation `φ` and levels `ls`, the value's set (at the
evaluated levels, under the old assignment) is the instantiated
value's denotation under any assignment agreeing with the old one on
the stored constants, and any environment: the value is closed,
mentions only stored constants and uses only its level parameters. -/
theorem defVal_eq {env : Env} {ci : ConstInfo} {v : Expr} {M M' : Name → List Nat → V}
    (hvs : Expr.Scoped env ci.lparams 0 v)
    (hM : ∀ d, (env.find? d).isSome → ∀ ls, M d ls = M' d ls)
    (φ : Name → Nat) (ρ : Nat → V) {ls : List Level} (hlen : ls.length = ci.lparams.length) :
    defVal M ci v (ls.map (Level.eval φ)) = interp M' φ ρ (v.instL ci.lparams ls) := by
  unfold defVal
  rw [interp_instL, interp_consts fun d hd ls => hM d (hvs.2.1 d hd) ls,
    interp_lparams hvs.2.2 fun n hn => valOf_map_eval φ hlen hn,
    interp_closedAt (ρ' := ρ) hvs.1 fun i hi => absurd hi (Nat.not_lt_zero i)]

/-! ## Installing a definition -/

variable [LevelOracle]

/-- **Installing a definition preserves having a model**, over bounded valuations: the old
environment's stored syntax is `Below` the class's `bound` at every admissible use (`hE`), and so is
the new constant's (`hci`).  The new constant's set is its value's (`defVal`); every stored constant
keeps its set; the new constant's laws hold at every valuation `adm` admits. -/
theorem install_def {adm : Name → List Nat → Prop} {env : Env} {c : Name} {ci : ConstInfo}
    (hs : Env.Scoped env) (m : EnvModel V adm env)
    (hE : EnvBelow adm (SetLib.bound (V := V)) env) (hci : CIBelow adm (SetLib.bound (V := V)) c ci)
    (hok : DefOk env c ci) :
    ∃ m' : EnvModel V adm (env.add c ci), (∀ n, (env.find? n).isSome → ∀ ls, m'.M n ls = m.M n ls) ∧
      ∀ v, ci.kind = .defn v → ∀ ls, m'.M c ls = defVal m.M ci v ls := by
  have hvs' := hok.value_scoped
  obtain ⟨hfresh, ⟨s, u, hT, hsu⟩, ⟨v, T, hkind, hv, hd, _⟩, _⟩ := hok
  have hvs := hvs' v hkind
  have hval? : ci.value? = some v := by simp only [ConstInfo.value?, hkind, ConstKind.value?]
  -- The new assignment: the value's set at `c`, the old sets elsewhere.
  obtain ⟨M', hM'c, hM'n⟩ : ∃ M' : Name → List Nat → V,
      (∀ ls, M' c ls = defVal m.M ci v ls) ∧ (∀ n, n ≠ c → ∀ ls, M' n ls = m.M n ls) :=
    ⟨fun n ls => if n = c then defVal m.M ci v ls else m.M n ls, fun ls => by simp,
      fun n hn ls => by simp [hn]⟩
  have hM' : ∀ n, (env.find? n).isSome → ∀ ls, m.M n ls = M' n ls :=
    fun n hn ls => (hM'n n (Env.ne_of_isSome_find? hn hfresh) ls).symm
  -- The old laws, at the new assignment.
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : EnvModel V adm env, m₀.M = M' := ⟨m.transport hs M' hM', rfl⟩
  -- The new constant's laws, from soundness at the transported model, at an admissible use.
  have hval : ∀ (φ : Name → Nat) (ρ : Nat → V) (ls : List Level), ls.length = ci.lparams.length →
      M' c (ls.map (Level.eval φ)) = interp M' φ ρ (v.instL ci.lparams ls) :=
    fun φ ρ ls hlen => by rw [hM'c, defVal_eq hvs hM' φ ρ hlen]
  have hnew : ∀ (φ : Name → Nat) (ρ : Nat → V) (ls : List Level), ls.length = ci.lparams.length →
      adm c (ls.map (Level.eval φ)) →
      WellDenoted M' φ ρ (ci.type.instL ci.lparams ls) ∧
      IsTy (interp M' φ ρ (ci.type.instL ci.lparams ls)) ∧
      WellDenoted M' φ ρ (v.instL ci.lparams ls) ∧
      interp M' φ ρ (v.instL ci.lparams ls) ∈ˢ interp M' φ ρ (ci.type.instL ci.lparams ls) := by
    intro φ ρ ls hlen hadm
    -- `Below` of the two subjects at the substituted valuation, from `hci` at this use.
    have hcb := hci φ ls hlen hadm
    have hTb : Below adm (SetLib.bound (V := V)) (Level.substVal φ ci.lparams ls) ci.type :=
      (below_instL ci.lparams ls ci.type).1 hcb.1
    have hvb : Below adm (SetLib.bound (V := V)) (Level.substVal φ ci.lparams ls) v :=
      (below_instL ci.lparams ls v).1 (hcb.2.1 v hval?)
    obtain ⟨hTw, hTmem⟩ := Infer.mem_typeU_of (m := m₀) (φ := Level.substVal φ ci.lparams ls)
      (infer_sound hE hT ctxBelow_nil hTb)
      (red_sound hE hsu ctxBelow_nil (infer_belowTy hE hT ctxBelow_nil hTb)) (Sat_nil _ _ ρ)
    have hTty := IsTy_of_mem_typeU hTmem
    have hvsem := infer_sound (m := m₀) (φ := Level.substVal φ ci.lparams ls) hE hv ctxBelow_nil hvb
      ρ (Sat_nil _ _ _)
    have heq := defeq_sound (m := m₀) (φ := Level.substVal φ ci.lparams ls) hE hd ctxBelow_nil
      (infer_belowTy hE hv ctxBelow_nil hvb) (belowTy_of_below hTb) ρ (Sat_nil _ _ _)
      hvsem.2.1 hTw hvsem.2.2.1.ne_pt hTty.ne_pt
    rw [hm₀] at hTw hTty hvsem heq
    rw [WellDenoted_instL, WellDenoted_instL, interp_instL, interp_instL, ← heq]
    exact ⟨hTw, heq ▸ hTty, hvsem.1, hvsem.2.2.2⟩
  refine ⟨{ M := M', type_ok := ?_, unfold := ?_, rec_rules := ?_,
              rec_rules_nested := ?_, ind_fib := ?_, rec_rules_slot := ?_, rec_rules_k := ?_ },
    fun n hn ls => hM'n n (Env.ne_of_isSome_find? hn hfresh) ls,
    fun v' hv' ls => by rw [hkind] at hv'; cases hv'; exact hM'c ls⟩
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

end BoundedFragment
