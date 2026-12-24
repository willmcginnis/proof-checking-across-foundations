/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment 0.3.0. New (not a copy).
-/
import BoundedFragment.Quot.Model

/-!
# Why `Quot.lift` is not stored directly

`Quot.lift.{u, v}` itself can be stored as a recursor of a kind the unchanged fragment has: with a rule that carries the constructor's levels and
parameters (`RecRule.inst`), the kind con-leche uses for nested inductive types. Then Lean's reduction is one step of the unchanged rules.

* `recRuleLawN_direct`: con-leche's ι law for such a rule **holds** in the bounded model.
* `no_model_of_direct`: but the environment laws ask one thing more of every stored recursor, the slot law (`RecRuleSlotLaw`), and for this entry it
  is **false**. No assignment at all is a model of an environment with this entry, once the level values `Quot.lift.{0, 1}` and
  `Quot.lift.{1, 1}` are covered.

The reason: at `u = 0` a quotient is a proposition, its members are the point, and `Quot.lift.{0, 1}` may still have data for its value. The slot law
then asks that `Quot.mk`, at **every** level and all arguments, be the point; it is not told that the constructor's level is the recursor's, since
for a nested recursor it need not be. For a plain rule it is told so, from the *last* levels of the recursor. Hence the auxiliary constant of
`Decls.lean`, whose levels are `Quot.lift`'s in the other order.
-/

namespace Fragment
open Expr

/-- The rule of the direct entry: at `Quot.mk`, whose levels are `[u]` and whose parameters are the first two arguments. -/
def directRule : RecRule :=
  { ctor := "Quot.mk", nfields := 1, rhs := liftRhs (.param "u") (.param "v"), inst := some ([.param "u"], [.bvar 1, .bvar 0]) }

/-- `Quot.lift`, stored directly as a recursor. -/
def directCI : ConstInfo := ⟨["u", "v"], liftTy (.param "u") (.param "v"), .recursor 2 1 2 0 [directRule]⟩

end Fragment

namespace BoundedFragment
open Fragment
open BoundedFragment.SetLib

universe u

variable {adm : Name → List Nat → Prop}

/-- **con-leche's nested ι law holds for the direct entry**, in every assignment that gives the constants their sets. -/
theorem recRuleLawN_direct {V : Type u} [SetLib V] {M : Name → List Nat → V} (hQ : ∀ n, M "Quot" [n] = quotS [n])
    (hK : ∀ n, M "Quot.mk" [n] = mkS [n]) (hL : ∀ n v, M "Quot.lift" [n, v] = liftS (M "Eq") [v, n])
    (hlev : ∀ n v, adm "Quot.lift" [n, v] → v ≤ bound (V := V) ∧ n ≤ bound (V := V) ∧ EqSem (M "Eq" [v]) v) :
    RecRuleLawN adm M "Quot.lift" directCI 2 5 5 directRule mkCI := by
  intro φ ρ us usj xs ys hus husj hadm _ hxs hys hfit hfitc _ _
  match us, hus, usj, husj with
  | [l, k], _, [j], _ =>
    obtain ⟨hv, hb, hE⟩ := hlev _ _ hadm
    obtain ⟨A', r', a, rfl, hA', -, ha, hval⟩ := mkFit (l := j) hK hys hfitc
    obtain ⟨A, r, B, f, p, rfl, hA, hr, hB, hf, hp, hy⟩ := liftFit (l := l) (k := k) hQ hb hxs hfit
    have hval' : appList (M directRule.ctor ([j].map (Level.eval φ))) [A', r', a] = mkV (j.eval φ) A' (rel r') a := hval
    rw [hval'] at hy ⊢
    obtain ⟨h1, h2⟩ := lift_iota (ρ := ρ) hE hb hv (hL _ _) hA hr hB hf hp hA' ha hy
    exact ⟨h1, liftRhs_ok hE hb hv, h2⟩

/-- The relation that never holds, as a set. -/
noncomputable def noRel {V : Type u} [SetLib V] (A : V) : V := lamV A fun _ => lamV A fun _ => truthVal False

/-- **The direct entry has no model.** Whatever the environment and the sets: con-leche's laws for an environment that stores Lean's `Eq`, `Quot`,
`Quot.mk` and the direct entry of `Quot.lift` contradict each other, where the level values named are covered. -/
theorem no_model_of_direct {V : Type u} [IndLib V] {E : Env} (m : EnvModel V adm E) (hp : EqPins E) (ha : EqAdm adm)
    (hQ : E.find? "Quot" = some quotCI) (hK : E.find? "Quot.mk" = some mkCI) (hL : E.find? "Quot.lift" = some directCI)
    (hb : 0 < SetLib.bound (V := V)) (aE : adm "Eq" [1]) (aQ : adm "Quot" [0]) (aK₀ : adm "Quot.mk" [0]) (aK₁ : adm "Quot.mk" [1])
    (aL₀ : adm "Quot.lift" [0, 1]) (aL₁ : adm "Quot.lift" [1, 1]) : False := by
  have hE := eqSem_of_pins m hp ha aE
  let φ : Name → Nat := fun _ => 0
  let l0 : Level := .zero
  let l1 : Level := .succ .zero
  have tQ := (m.type_ok _ _ hQ φ base [l0] rfl aQ).2.2
  have tK₀ := (m.type_ok _ _ hK φ base [l0] rfl aK₀).2.2
  have tK₁ := (m.type_ok _ _ hK φ base [l1] rfl aK₁).2.2
  have tL₀ := (m.type_ok _ _ hL φ base [l0, l1] rfl aL₀).2.2
  have tL₁ := (m.type_ok _ _ hL φ base [l1, l1] rfl aL₁).2.2
  change m.M "Quot" [0] ∈ˢ piV (typeU 0) fun A => piV (relS A) fun _ => typeU 0 at tQ
  change m.M "Quot.mk" [0] ∈ˢ piV (typeU 0) fun A => piV (relS A) fun r => piV A fun _ => app (app (m.M "Quot" [0]) A) r at tK₀
  change m.M "Quot.mk" [1] ∈ˢ piV (typeU 1) fun A => piV (relS A) fun r => piV A fun _ => app (app (m.M "Quot" [1]) A) r at tK₁
  change m.M "Quot.lift" [0, 1] ∈ˢ piV (typeU 0) fun A => piV (relS A) fun r => piV (typeU 1) fun B => piV (piV A fun _ => B) fun f =>
    piV (hypS (m.M "Eq" [1]) A r B f) fun _ => piV (app (app (m.M "Quot" [0]) A) r) fun _ => B at tL₀
  change m.M "Quot.lift" [1, 1] ∈ˢ piV (typeU 1) fun A => piV (relS A) fun r => piV (typeU 1) fun B => piV (piV A fun _ => B) fun f =>
    piV (hypS (m.M "Eq" [1]) A r B f) fun _ => piV (app (app (m.M "Quot" [1]) A) r) fun _ => B at tL₁
  -- `Prop`, a type with two members
  have hP : (typeU 0 : V) ∈ˢ typeU 1 := typeU_mem_typeU_succ 0 hb
  have hPs : Strict (typeU 0 : V) := strict_typeU 0 (Nat.zero_le _)
  have h1 : (one : V) ∈ˢ typeU 0 := mem_typeU_zero.2 one_mem_univ_zero
  have h0 : (truthVal False : V) ∈ˢ typeU 0 := mem_typeU_zero.2 (truthVal_mem_univ_zero _)
  have hrel : ∀ A : V, noRel A ∈ˢ relS A := fun A =>
    lamV_mem (fun _ _ => lamV_mem (fun _ _ => h0) fun _ _ => IsTy_typeU 0 (Nat.zero_le _)) fun _ _ => IsTy_piV
  have hyp : ∀ A f : V, pt ∈ˢ hypS (m.M "Eq" [1]) A (noRel A) (typeU 0) f := fun A f =>
    pt_mem_piV_of fun a ha => ⟨IsTy_piV, pt_mem_piV_of fun b hb => ⟨IsTy_piV, pt_mem_piV_of fun t ht => by
      rw [noRel, app_lamV ha, app_lamV hb] at ht
      exact (of_mem_truthVal ht).elim⟩⟩
  have slot := m.rec_rules_slot _ _ 2 1 2 0 [directRule] hL rfl directRule (List.mem_singleton.2 rfl) mkCI hK
  have law := m.rec_rules_nested _ _ 2 1 2 0 [directRule] hL rfl directRule (List.mem_singleton.2 rfl) _ _ rfl mkCI "Quot" 2 1 hK rfl
  -- at `u = 0`, over the true proposition, the lifted function has a truth value for its value: no point
  have hpt : (pt : V) ∈ˢ app (app (m.M "Quot" [0]) one) (noRel one) := by
    have e₁ := app_mem_piV tQ h1
    have e₂ : app (app (m.M "Quot" [0]) one) (noRel one) ∈ˢ typeU 0 := app_mem_piV e₁ (hrel one)
    have e₃ := app_mem_piV tK₀ h1
    have e₄ := app_mem_piV e₃ (hrel one)
    have e₅ : app (app (app (m.M "Quot.mk" [0]) one) (noRel one)) pt ∈ˢ app (app (m.M "Quot" [0]) one) (noRel one) :=
      app_mem_piV e₄ (mem_one.2 rfl)
    rwa [eq_pt_of_mem_univ_zero (mem_typeU_zero.1 e₂) e₅] at e₅
  have hf₀ : lamV (one : V) (fun _ => one) ∈ˢ piV one fun _ => typeU 0 := lamV_mem (fun _ _ => h1) fun _ _ => IsTy_typeU 0 (Nat.zero_le _)
  have hne₀ : appList (m.M "Quot.lift" [0, 1]) ([one, noRel one, typeU 0, lamV one fun _ => one, pt] ++ [pt]) ≠ pt := by
    have e₁ := app_mem_piV tL₀ h1
    have e₂ := app_mem_piV e₁ (hrel one)
    have e₃ := app_mem_piV e₂ hP
    have e₄ := app_mem_piV e₃ hf₀
    have e₅ := app_mem_piV e₄ (hyp one _)
    have e₆ := app_mem_piV e₅ hpt
    exact ne_pt_of_mem_strict hPs e₆
  -- so by the slot law `Quot.mk` is the point at every level
  have hmk : ∀ ys, appList (m.M "Quot.mk" [1]) ys = pt := fun ys =>
    (slot φ base [l0, l1] [l1] [one, noRel one, typeU 0, lamV one fun _ => one, pt] ys rfl rfl aL₀ aK₁ rfl
      ⟨h1, hrel one, hP, hf₀, hyp one _, hpt, trivial⟩ (fun h => by cases h)).resolve_left hne₀
  -- and then the identity on `Prop`, lifted to a quotient of `Prop` by the empty relation, takes one value at two classes
  have hf₁ : lamV (typeU 0 : V) (fun x => x) ∈ˢ piV (typeU 0) fun _ => typeU 0 := lamV_mem (fun _ h => h) fun _ _ => IsTy_typeU 0 (Nat.zero_le _)
  have val : ∀ a, a ∈ˢ (typeU 0 : V) →
      appList (m.M "Quot.lift" [1, 1]) ([typeU 0, noRel (typeU 0), typeU 0, lamV (typeU 0) fun x => x, pt] ++ [pt]) = a := by
    intro a ha
    have k₁ := app_mem_piV tK₁ hP
    have k₂ := app_mem_piV k₁ (hrel _)
    have k₃ : appList (m.M "Quot.mk" [1]) [typeU 0, noRel (typeU 0), a] ∈ˢ app (app (m.M "Quot" [1]) (typeU 0)) (noRel (typeU 0)) :=
      app_mem_piV k₂ ha
    have hfit : TeleFitV m.M φ base (directCI.type.instL directCI.lparams [l1, l1])
        ([typeU 0, noRel (typeU 0), typeU 0, lamV (typeU 0) fun x => x, pt] ++
          [appList (m.M directRule.ctor ([l1].map (Level.eval φ))) [typeU 0, noRel (typeU 0), a]]) :=
      ⟨hP, hrel _, hP, hf₁, hyp _ _, k₃, trivial⟩
    have hne : appList (m.M "Quot.lift" ([l1, l1].map (Level.eval φ)))
        ([typeU 0, noRel (typeU 0), typeU 0, lamV (typeU 0) fun x => x, pt] ++
          [appList (m.M directRule.ctor ([l1].map (Level.eval φ))) [typeU 0, noRel (typeU 0), a]]) ≠ pt := by
      have e₁ := app_mem_piV tL₁ hP
      have e₂ := app_mem_piV e₁ (hrel _)
      have e₃ := app_mem_piV e₂ hP
      have e₄ := app_mem_piV e₃ hf₁
      have e₅ := app_mem_piV e₄ (hyp _ _)
      have e₆ := app_mem_piV e₅ k₃
      exact ne_pt_of_mem_strict hPs e₆
    have h := (law φ base [l1, l1] [l1] _ [typeU 0, noRel (typeU 0), a] rfl rfl aL₁ aK₁ rfl rfl hfit ⟨hP, hrel _, ha, trivial⟩
      (fun B ρ' I lsI rps ridx _ _ _ p hp => by simp at hp) hne).1
    have hm1 : appList (m.M directRule.ctor ([l1].map (Level.eval φ))) [typeU 0, noRel (typeU 0), a] = pt := hmk _
    rw [hm1] at h
    refine h.trans ?_
    have e : appList (interp m.M φ base (liftRhs l1 l1)) [typeU 0, noRel (typeU 0), typeU 0, lamV (typeU 0) fun x => x, pt, a] =
        app (lamV (typeU 0) fun x => x) a :=
      (appList_lamV hP).trans ((appList_lamV (hrel _)).trans ((appList_lamV hP).trans ((appList_lamV hf₁).trans
        ((appList_lamV (hyp _ _)).trans (appList_lamV ha)))))
    exact e.trans (app_lamV ha)
  exact one_ne_truthVal_false ((val _ h1).symm.trans (val _ h0))

end BoundedFragment
