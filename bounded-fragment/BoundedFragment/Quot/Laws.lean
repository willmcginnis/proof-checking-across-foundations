/-
SPDX-License-Identifier: Apache-2.0
Part of bounded-fragment 0.3.0. New, but the three lines of `appList_pt'` restate con-leche's `appList_pt` (the file IndCommon.lean of its proof
fragment at 4d39834, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche), under another name.
-/
import BoundedFragment.Quot.Values
import BoundedFragment.Quot.Decls

/-!
# The quotient constants' laws in the bounded model

The sets the constants get (`quotS`, `mkS`, `liftS`), that each is a member of its type (`*_ok`), and con-leche's two laws for the stored
recursor `liftAux`: the ι law (`recRuleLaw_lift`) and the slot law (`recRuleSlotLaw_lift`).

What is used of `Eq` is `EqSem`: at the level value `v` it is a relation on the members of a set in `Sort v`, every member is related to itself,
and related members are equal. `Model.lean` reads it off the types of Lean's `Eq`, `Eq.refl` and `Eq.rec`.
-/

namespace BoundedFragment
open Fragment
open BoundedFragment.SetLib

universe u

variable {V : Type u} [SetLib V]

/-! ## The sets -/

/-- The relations on `A`: `A → A → Prop`. -/
noncomputable def relS (A : V) : V := piV A fun _ => piV A fun _ => typeU 0

/-- A relation given as a set, as a relation: it holds where its truth value holds the point. -/
def rel (r : V) (a b : V) : Prop := (pt : V) ∈ˢ app (app r a) b

/-- The set of `Quot`. -/
noncomputable def quotS : List Nat → V
  | [n] => lamV (typeU n) fun A => lamV (relS A) fun r => quotV n A (rel r)
  | _ => pt

/-- The set of `Quot.mk`. -/
noncomputable def mkS : List Nat → V
  | [n] => lamV (typeU n) fun A => lamV (relS A) fun r => lamV A fun a => mkV n A (rel r) a
  | _ => pt

/-- The statement `∀ a b, r a b → f a = f b`, for `E` the set of `Eq`. -/
noncomputable def hypS (E A r B f : V) : V :=
  piV A fun a => piV A fun b => piV (app (app r a) b) fun _ => app (app (app E B) (app f a)) (app f b)

/-- The set of `liftAux`, whose level values come as `[v, n]`, for `E` the set of `Eq`. -/
noncomputable def liftS (E : List Nat → V) : List Nat → V
  | [v, n] => lamV (typeU n) fun A => lamV (relS A) fun r => lamV (typeU v) fun B => lamV (piV A fun _ => B) fun f =>
      lamV (hypS (E [v]) A r B f) fun _ => lamV (quotV n A (rel r)) fun q => liftV n A (rel r) f q
  | _ => pt

/-- **What is used of `Eq`** at the level value `v`. -/
structure EqSem (E : V) (v : Nat) : Prop where
  ty : E ∈ˢ piV (typeU v) fun B => piV B fun _ => piV B fun _ => typeU 0
  refl : ∀ B, B ∈ˢ typeU v → ∀ x, x ∈ˢ B → pt ∈ˢ app (app (app E B) x) x
  eq : ∀ B, B ∈ˢ typeU v → ∀ x, x ∈ˢ B → ∀ y, y ∈ˢ B → ∀ t, t ∈ˢ app (app (app E B) x) y → x = y

/-! ## Values of applications -/

section Values
variable {n k : Nat} {A r B f a b q : V}

theorem quotS_app (hA : A ∈ˢ typeU n) (hr : r ∈ˢ relS A) : app (app (quotS [n]) A) r = quotV n A (rel r) := by
  unfold quotS; rw [app_lamV hA, app_lamV hr]

theorem mkS_app (hA : A ∈ˢ typeU n) (hr : r ∈ˢ relS A) (ha : a ∈ˢ A) :
    app (app (app (mkS [n]) A) r) a = mkV n A (rel r) a := by
  unfold mkS; rw [app_lamV hA, app_lamV hr, app_lamV ha]

/-- At `0` the set of `Quot.mk` is the point. -/
theorem mkS_zero : mkS (V := V) [0] = pt :=
  lamV_eq_pt fun _ _ => lamV_eq_pt fun _ _ => lamV_eq_pt fun a _ => mkV_zero a

theorem rel_mem (hr : r ∈ˢ relS A) (ha : a ∈ˢ A) (hb : b ∈ˢ A) : app (app r a) b ∈ˢ univ 0 :=
  mem_typeU_zero.1 (app_mem_piV (B := fun _ => typeU 0) (app_mem_piV (B := fun _ => piV A fun _ => typeU 0) hr ha) hb)

theorem rel_of_mem (hr : r ∈ˢ relS A) (ha : a ∈ˢ A) (hb : b ∈ˢ A) {t : V} (ht : t ∈ˢ app (app r a) b) : rel r a b := by
  have h := eq_pt_of_mem_univ_zero (rel_mem hr ha hb) ht
  subst h; exact ht

theorem IsTy_relS : IsTy (relS A) := IsTy_piV

/-- A member of `hypS` says that `f` agrees on related elements. -/
theorem hypS_spec {E : V} {v : Nat} (hE : EqSem E v) (hB : B ∈ˢ typeU v) (hf : f ∈ˢ piV A fun _ => B) {h : V}
    (hh : h ∈ˢ hypS E A r B f) : ∀ a, a ∈ˢ A → ∀ b, b ∈ˢ A → rel r a b → app f a = app f b := by
  intro a ha b hb hab
  have h1 := app_mem_piV (B := fun a => piV A fun b => piV (app (app r a) b) fun _ => app (app (app E B) (app f a)) (app f b)) hh ha
  have h2 := app_mem_piV (B := fun b => piV (app (app r a) b) fun _ => app (app (app E B) (app f a)) (app f b)) h1 hb
  have h3 := app_mem_piV (a := pt) h2 hab
  exact hE.eq B hB _ (app_mem_piV hf ha) _ (app_mem_piV hf hb) _ h3

end Values

/-! ## Abstractions applied -/

theorem appliesTo_lamV {A a : V} {F : V → V} (hA : IsTy A) (ha : a ∈ˢ A) : AppliesTo (lamV A F) a := by
  by_cases h : lamV A F = pt
  · rw [h]; exact appliesTo_pt a
  · rw [lamV_eq_graph h]; exact appliesTo_graph.2 ⟨hA, ha⟩

theorem appList_pt' : ∀ vs : List V, appList (pt : V) vs = pt
  | [] => rfl
  | v :: vs => by rw [appList_cons, app_pt, appList_pt' vs]

theorem appList_lamV {A a : V} {F : V → V} {vs : List V} (ha : a ∈ˢ A) :
    appList (lamV A F) (a :: vs) = appList (F a) vs := by rw [appList_cons, app_lamV ha]

theorem spineOk_lamV {A a : V} {F : V → V} {vs : List V} (hA : IsTy A) (ha : a ∈ˢ A) (h : SpineOk (F a) vs) :
    SpineOk (lamV A F) (a :: vs) := ⟨appliesTo_lamV hA ha, by rw [app_lamV ha]; exact h⟩

/-- The point is in a function space whose fibres are types that hold it. -/
theorem pt_mem_piV_of {A : V} {B : V → V} (h : ∀ x, x ∈ˢ A → IsTy (B x) ∧ pt ∈ˢ B x) : pt ∈ˢ piV A B := by
  have := lamV_mem (F := fun _ => pt) (fun x hx => (h x hx).2) (fun x hx => (h x hx).1)
  rwa [lamV_eq_pt fun _ _ => rfl] at this

/-! ## Well-denoted types -/

section TyOk
variable (M : Name → List Nat → V) (φ : Name → Nat)

/-- A term is well-denoted and denotes a type. -/
def TyOk (ρ : Nat → V) (e : Expr) : Prop := WellDenoted M φ ρ e ∧ IsTy (interp M φ ρ e)

variable {M φ} {ρ : Nat → V}

theorem TyOk.pi {A B : Expr} (hA : TyOk M φ ρ A) (hB : ∀ x, x ∈ˢ interp M φ ρ A → TyOk M φ (cons x ρ) B) :
    TyOk M φ ρ (.pi A B) :=
  ⟨(WellDenoted_pi M φ ρ A B).2 ⟨hA.1, hA.2, fun x h => (hB x h).1, fun x h => (hB x h).2⟩, IsTy_piV⟩

theorem TyOk.sort {l : Level} (h : l.eval φ ≤ bound (V := V)) : TyOk M φ ρ (.sort l) := ⟨trivial, IsTy_typeU _ h⟩

theorem TyOk.bvar {i : Nat} (h : IsTy (ρ i)) : TyOk M φ ρ (.bvar i) := ⟨trivial, h⟩

/-- An application of a member of a function space over a type. -/
theorem wd_app {f a : Expr} {A : V} {B : V → V} (hf : WellDenoted M φ ρ f) (ha : WellDenoted M φ ρ a)
    (hm : interp M φ ρ f ∈ˢ piV A B) (hA : IsTy A) (hx : interp M φ ρ a ∈ˢ A) : WellDenoted M φ ρ (.app f a) :=
  (WellDenoted_app M φ ρ f a).2 ⟨hf, ha, appliesTo_of_mem_piV hm hA hx⟩

theorem tyOk_relTy {i : Nat} (h : IsTy (ρ i)) : TyOk M φ ρ (relTy i) :=
  .pi (.bvar h) fun _ _ => .pi (.bvar h) fun _ _ => .sort (Nat.zero_le _)

/-- A relation applied to two variables. -/
theorem tyOk_rel {i j : Nat} (hA : IsTy (ρ i)) (hr : ρ j ∈ˢ relS (ρ i)) {a b : Nat} (ha : ρ a ∈ˢ ρ i) (hb : ρ b ∈ˢ ρ i) :
    TyOk M φ ρ (.app (.app (.bvar j) (.bvar a)) (.bvar b)) :=
  ⟨wd_app (wd_app trivial trivial hr hA ha) trivial (app_mem_piV hr ha) hA hb, .inl (rel_mem hr ha hb)⟩

/-- `Eq` between two members. -/
theorem tyOk_eq {v : Level} {B x y : Expr} (hE : EqSem (M "Eq" [v.eval φ]) (v.eval φ)) (hv : v.eval φ ≤ bound (V := V))
    (hB : WellDenoted M φ ρ B) (hBm : interp M φ ρ B ∈ˢ typeU (v.eval φ))
    (hx : WellDenoted M φ ρ x) (hxm : interp M φ ρ x ∈ˢ interp M φ ρ B)
    (hy : WellDenoted M φ ρ y) (hym : interp M φ ρ y ∈ˢ interp M φ ρ B) : TyOk M φ ρ (eqTm v B x y) := by
  have hty := IsTy_of_mem_typeU hBm
  have h1 := app_mem_piV hE.ty hBm
  have h2 := app_mem_piV h1 hxm
  exact ⟨wd_app (wd_app (wd_app trivial hB hE.ty (IsTy_typeU _ hv) hBm) hx h1 hty hxm) hy h2 hty hym,
    .inl (mem_typeU_zero.1 (app_mem_piV h2 hym))⟩

end TyOk

/-! ## The constants in their types

`M` is any assignment that gives `Quot` and `Quot.mk` the sets above; `l`, `k` are the levels of a use, `n`, `v` their values. -/

section Members
variable {M : Name → List Nat → V} {φ : Name → Nat} {ρ : Nat → V} {l k : Level}

theorem quotS_mem (hb : l.eval φ ≤ bound (V := V)) :
    quotS [l.eval φ] ∈ˢ piV (typeU (l.eval φ)) fun A : V => piV (relS A) fun _ => typeU (l.eval φ) :=
  lamV_mem (fun _ hA => lamV_mem (fun _ _ => quotV_mem_typeU hb hA) fun _ _ => IsTy_typeU _ hb) fun _ _ => IsTy_piV

theorem mkS_mem (hb : l.eval φ ≤ bound (V := V)) :
    mkS [l.eval φ] ∈ˢ piV (typeU (l.eval φ)) fun A : V => piV (relS A) fun r => piV A fun _ => quotV (l.eval φ) A (rel r) :=
  lamV_mem (fun _ hA => lamV_mem (fun _ _ => lamV_mem (fun _ ha => mkV_mem hA ha)
    fun _ _ => IsTy_of_mem_typeU (quotV_mem_typeU hb hA)) fun _ _ => IsTy_piV) fun _ _ => IsTy_piV

/-- `Quot` applied: its value, a well-denoted type. -/
theorem quotE_ok (hQ : ∀ n, M "Quot" [n] = quotS [n]) (hb : l.eval φ ≤ bound (V := V)) {i j : Nat}
    (hA : ρ i ∈ˢ typeU (l.eval φ)) (hr : ρ j ∈ˢ relS (ρ i)) :
    TyOk M φ ρ (quotE l (.bvar i) (.bvar j)) ∧
      interp M φ ρ (quotE l (.bvar i) (.bvar j)) = quotV (l.eval φ) (ρ i) (rel (ρ j)) := by
  have hm : M "Quot" [l.eval φ] ∈ˢ piV (typeU (l.eval φ)) fun A : V => piV (relS A) fun _ => typeU (l.eval φ) := by
    rw [hQ]; exact quotS_mem hb
  have hv : interp M φ ρ (quotE l (.bvar i) (.bvar j)) = quotV (l.eval φ) (ρ i) (rel (ρ j)) := by
    show app (app (M "Quot" [l.eval φ]) (ρ i)) (ρ j) = _
    rw [hQ, quotS_app hA hr]
  refine ⟨⟨wd_app (wd_app trivial trivial hm (IsTy_typeU _ hb) hA) trivial (app_mem_piV hm hA) IsTy_relS hr, ?_⟩, hv⟩
  rw [hv]; exact IsTy_of_mem_typeU (quotV_mem_typeU hb hA)

/-- `Quot.mk` applied: its value, well-denoted. -/
theorem mkE_ok (hK : ∀ n, M "Quot.mk" [n] = mkS [n]) (hb : l.eval φ ≤ bound (V := V)) {i j a : Nat}
    (hA : ρ i ∈ˢ typeU (l.eval φ)) (hr : ρ j ∈ˢ relS (ρ i)) (ha : ρ a ∈ˢ ρ i) :
    WellDenoted M φ ρ (mkE l (.bvar i) (.bvar j) (.bvar a)) ∧
      interp M φ ρ (mkE l (.bvar i) (.bvar j) (.bvar a)) = mkV (l.eval φ) (ρ i) (rel (ρ j)) (ρ a) := by
  have hm : M "Quot.mk" [l.eval φ] ∈ˢ piV (typeU (l.eval φ)) fun A : V => piV (relS A) fun r => piV A fun _ =>
      quotV (l.eval φ) A (rel r) := by
    rw [hK]; exact mkS_mem hb
  have h1 := app_mem_piV hm hA
  have h2 := app_mem_piV h1 hr
  refine ⟨wd_app (wd_app (wd_app trivial trivial hm (IsTy_typeU _ hb) hA) trivial h1 IsTy_relS hr) trivial h2
    (IsTy_of_mem_typeU hA) ha, ?_⟩
  show app (app (app (M "Quot.mk" [l.eval φ]) (ρ i)) (ρ j)) (ρ a) = _
  rw [hK, mkS_app hA hr ha]

/-- **`Quot`** is a member of its type. -/
theorem quot_ok (hb : l.eval φ ≤ bound (V := V)) :
    TyOk M φ ρ (quotTy l) ∧ quotS [l.eval φ] ∈ˢ interp M φ ρ (quotTy l) :=
  ⟨.pi (.sort hb) fun _ hA => .pi (tyOk_relTy (IsTy_of_mem_typeU hA)) fun _ _ => .sort hb, quotS_mem hb⟩

/-- **`Quot.mk`** is a member of its type. -/
theorem mk_ok (hQ : ∀ n, M "Quot" [n] = quotS [n]) (hb : l.eval φ ≤ bound (V := V)) :
    TyOk M φ ρ (mkTy l) ∧ mkS [l.eval φ] ∈ˢ interp M φ ρ (mkTy l) := by
  constructor
  · exact .pi (.sort hb) fun _ hA => .pi (tyOk_relTy (IsTy_of_mem_typeU hA)) fun _ hr =>
      .pi (.bvar (IsTy_of_mem_typeU hA)) fun _ _ => (quotE_ok hQ hb hA hr).1
  · refine lamV_mem (fun A hA => lamV_mem (fun r hr => lamV_mem (fun a ha => ?_) fun a ha => ?_) fun _ _ => IsTy_piV)
      fun _ _ => IsTy_piV
    · rw [(quotE_ok (ρ := cons a (cons r (cons A ρ))) (i := 2) (j := 1) hQ hb hA hr).2]; exact mkV_mem hA ha
    · exact (quotE_ok (ρ := cons a (cons r (cons A ρ))) (i := 2) (j := 1) hQ hb hA hr).1.2

/-- The hypothesis of `Quot.lift` is a well-denoted type, and its set is `hypS`. -/
theorem liftH_ok (hE : EqSem (M "Eq" [k.eval φ]) (k.eval φ)) (hv : k.eval φ ≤ bound (V := V))
    (hA : IsTy (ρ 3)) (hr : ρ 2 ∈ˢ relS (ρ 3)) (hB : ρ 1 ∈ˢ typeU (k.eval φ)) (hf : ρ 0 ∈ˢ piV (ρ 3) fun _ => ρ 1) :
    TyOk M φ ρ (liftH k) :=
  .pi (.bvar hA) fun a ha => .pi (.bvar hA) fun b hb =>
    .pi (tyOk_rel (ρ := cons b (cons a ρ)) (i := 5) (j := 4) (a := 1) (b := 0) hA hr ha hb) fun t _ =>
      tyOk_eq (ρ := cons t (cons b (cons a ρ))) (B := .bvar 4) hE hv trivial hB
        (wd_app (A := ρ 3) (B := fun _ => ρ 1) trivial trivial hf hA ha) (app_mem_piV hf ha)
        (wd_app (A := ρ 3) (B := fun _ => ρ 1) trivial trivial hf hA hb) (app_mem_piV hf hb)

/-- The common part of `Quot.lift` and `liftAux`: any conclusion that denotes `β`. -/
theorem liftTo_ok (hQ : ∀ n, M "Quot" [n] = quotS [n]) (hE : EqSem (M "Eq" [k.eval φ]) (k.eval φ))
    (hb : l.eval φ ≤ bound (V := V)) (hv : k.eval φ ≤ bound (V := V)) {C : Expr}
    (hC : ∀ ρ : Nat → V, ρ 3 ∈ˢ typeU (k.eval φ) → WellDenoted M φ ρ C ∧ interp M φ ρ C = ρ 3) :
    TyOk M φ ρ (liftTyTo l k C) ∧ liftS (M "Eq") [k.eval φ, l.eval φ] ∈ˢ interp M φ ρ (liftTyTo l k C) := by
  constructor
  · refine .pi (.sort hb) fun A hA => .pi (tyOk_relTy (IsTy_of_mem_typeU hA)) fun r hr => .pi (.sort hv) fun B hB =>
      .pi (.pi (.bvar (IsTy_of_mem_typeU hA)) fun _ _ => .bvar (IsTy_of_mem_typeU hB)) fun f hf =>
      .pi (liftH_ok hE hv (IsTy_of_mem_typeU hA) hr hB hf) fun h _ =>
      .pi (quotE_ok (ρ := cons h (cons f (cons B (cons r (cons A ρ))))) (i := 4) (j := 3) hQ hb hA hr).1 fun q _ => ?_
    obtain ⟨h1, h2⟩ := hC (cons q (cons h (cons f (cons B (cons r (cons A ρ)))))) hB
    exact ⟨h1, by rw [h2]; exact IsTy_of_mem_typeU hB⟩
  · refine lamV_mem (fun A hA => lamV_mem (fun r hr => lamV_mem (fun B hB => lamV_mem (fun f hf => lamV_mem (fun h _ => ?_)
      fun _ _ => IsTy_piV) fun _ _ => IsTy_piV) fun _ _ => IsTy_piV) fun _ _ => IsTy_piV) fun _ _ => IsTy_piV
    show lamV _ _ ∈ˢ piV (interp M φ (cons h (cons f (cons B (cons r (cons A ρ))))) (quotE l (.bvar 4) (.bvar 3))) _
    rw [(quotE_ok (ρ := cons h (cons f (cons B (cons r (cons A ρ))))) (i := 4) (j := 3) hQ hb hA hr).2]
    refine lamV_mem (fun q hq => ?_) fun q _ => ?_
    · rw [(hC (cons q (cons h (cons f (cons B (cons r (cons A ρ)))))) hB).2]
      exact liftV_mem hA hf hq
    · rw [(hC (cons q (cons h (cons f (cons B (cons r (cons A ρ)))))) hB).2]
      exact IsTy_of_mem_typeU hB

/-- **`Quot.lift`**: its set is a member of its type. -/
theorem lift_ok (hQ : ∀ n, M "Quot" [n] = quotS [n]) (hE : EqSem (M "Eq" [k.eval φ]) (k.eval φ))
    (hb : l.eval φ ≤ bound (V := V)) (hv : k.eval φ ≤ bound (V := V)) :
    TyOk M φ ρ (liftTy l k) ∧ liftS (M "Eq") [k.eval φ, l.eval φ] ∈ˢ interp M φ ρ (liftTy l k) :=
  liftTo_ok hQ hE hb hv fun _ _ => ⟨trivial, rfl⟩

/-- **`liftAux`**: the same. -/
theorem liftAux_ok (hQ : ∀ n, M "Quot" [n] = quotS [n]) (hE : EqSem (M "Eq" [k.eval φ]) (k.eval φ))
    (hb : l.eval φ ≤ bound (V := V)) (hv : k.eval φ ≤ bound (V := V)) :
    TyOk M φ ρ (liftAuxTy l k) ∧ liftS (M "Eq") [k.eval φ, l.eval φ] ∈ˢ interp M φ ρ (liftAuxTy l k) := by
  refine liftTo_ok hQ hE hb hv fun ρ h => ⟨(WellDenoted_app M φ ρ _ _).2 ⟨?_, trivial, ?_⟩, app_lamV h⟩
  · exact (WellDenoted_lam M φ ρ _ _).2 ⟨trivial, IsTy_typeU _ hv, fun _ _ => trivial⟩
  · exact appliesTo_lamV (IsTy_typeU _ hv) h

/-- **`Quot.ind`**: its type holds the point. -/
theorem ind_ok (hQ : ∀ n, M "Quot" [n] = quotS [n]) (hK : ∀ n, M "Quot.mk" [n] = mkS [n]) (hb : l.eval φ ≤ bound (V := V)) :
    TyOk M φ ρ (indTy l) ∧ pt ∈ˢ interp M φ ρ (indTy l) := by
  -- the families `β` over the quotient, applied to a member
  have hβ : ∀ A : V, A ∈ˢ typeU (l.eval φ) → ∀ r, r ∈ˢ relS A → ∀ β,
      β ∈ˢ interp M φ (cons r (cons A ρ)) (.pi (quotE l (.bvar 1) (.bvar 0)) (.sort .zero)) →
      β ∈ˢ piV (quotV (l.eval φ) A (rel r)) fun _ => typeU 0 := by
    intro A hA r hr β h
    have h' : β ∈ˢ piV (interp M φ (cons r (cons A ρ)) (quotE l (.bvar 1) (.bvar 0))) fun _ => typeU 0 := h
    rwa [(quotE_ok (ρ := cons r (cons A ρ)) (i := 1) (j := 0) hQ hb hA hr).2] at h'
  have hQty : ∀ A : V, A ∈ˢ typeU (l.eval φ) → ∀ r, IsTy (quotV (l.eval φ) A r) :=
    fun A hA r => IsTy_of_mem_typeU (quotV_mem_typeU hb hA)
  -- the minor premise's body, `β (mk a)`
  have hbody : ∀ A : V, A ∈ˢ typeU (l.eval φ) → ∀ r, r ∈ˢ relS A → ∀ β,
      β ∈ˢ piV (quotV (l.eval φ) A (rel r)) (fun _ => typeU 0) → ∀ a, a ∈ˢ A →
      TyOk M φ (cons a (cons β (cons r (cons A ρ)))) (.app (.bvar 1) (mkE l (.bvar 3) (.bvar 2) (.bvar 0))) ∧
      interp M φ (cons a (cons β (cons r (cons A ρ)))) (.app (.bvar 1) (mkE l (.bvar 3) (.bvar 2) (.bvar 0))) =
        app β (mkV (l.eval φ) A (rel r) a) := by
    intro A hA r hr β h a ha
    obtain ⟨h1, h2⟩ := mkE_ok (ρ := cons a (cons β (cons r (cons A ρ)))) (i := 3) (j := 2) (a := 0) hK hb hA hr ha
    have h3 : interp M φ (cons a (cons β (cons r (cons A ρ)))) (mkE l (.bvar 3) (.bvar 2) (.bvar 0)) ∈ˢ
        quotV (l.eval φ) A (rel r) := by rw [h2]; exact mkV_mem hA ha
    refine ⟨⟨wd_app (f := .bvar 1) trivial h1 h (hQty A hA _) h3, .inl (mem_typeU_zero.1 (app_mem_piV h h3))⟩, ?_⟩
    show app β _ = _
    rw [h2]; rfl
  constructor
  · refine .pi (.sort hb) fun A hA => .pi (tyOk_relTy (IsTy_of_mem_typeU hA)) fun r hr =>
      .pi (.pi (quotE_ok (ρ := cons r (cons A ρ)) (i := 1) (j := 0) hQ hb hA hr).1 fun _ _ => .sort (Nat.zero_le _))
      fun β h => .pi (.pi (.bvar (IsTy_of_mem_typeU hA)) fun a ha => (hbody A hA r hr β (hβ A hA r hr β h) a ha).1) fun m _ =>
      .pi (quotE_ok (ρ := cons m (cons β (cons r (cons A ρ)))) (i := 3) (j := 2) hQ hb hA hr).1 fun q hq => ?_
    rw [(quotE_ok (ρ := cons m (cons β (cons r (cons A ρ)))) (i := 3) (j := 2) hQ hb hA hr).2] at hq
    exact ⟨wd_app (f := .bvar 2) (a := .bvar 0) trivial trivial (hβ A hA r hr β h) (hQty A hA _) hq,
      .inl (mem_typeU_zero.1 (app_mem_piV (hβ A hA r hr β h) hq))⟩
  · refine pt_mem_piV_of fun A hA => ⟨IsTy_piV, pt_mem_piV_of fun r hr => ⟨IsTy_piV, pt_mem_piV_of fun β h =>
      ⟨IsTy_piV, pt_mem_piV_of fun m hm => ⟨IsTy_piV, pt_mem_piV_of fun q hq => ?_⟩⟩⟩⟩
    have h' := hβ A hA r hr β h
    rw [(quotE_ok (ρ := cons m (cons β (cons r (cons A ρ)))) (i := 3) (j := 2) hQ hb hA hr).2] at hq
    change q ∈ˢ quotV (l.eval φ) A (rel r) at hq
    obtain ⟨a, ha, rfl⟩ := quotV_ind hA hq
    have h0 : app β (mkV (l.eval φ) A (rel r) a) ∈ˢ typeU 0 := app_mem_piV h' hq
    rw [mem_typeU_zero] at h0
    have h1 := app_mem_piV (f := m) (A := A) (a := a) hm ha
    rw [(hbody A hA r hr β h' a ha).2] at h1
    refine ⟨.inl h0, ?_⟩
    rw [eq_pt_of_mem_univ_zero h0 h1] at h1
    exact h1

/-- **`Quot.sound`**: its type holds the point. -/
theorem sound_ok (hQ : ∀ n, M "Quot" [n] = quotS [n]) (hK : ∀ n, M "Quot.mk" [n] = mkS [n])
    (hE : EqSem (M "Eq" [l.eval φ]) (l.eval φ)) (hb : l.eval φ ≤ bound (V := V)) :
    TyOk M φ ρ (soundTy l) ∧ pt ∈ˢ interp M φ ρ (soundTy l) := by
  have key : ∀ A : V, A ∈ˢ typeU (l.eval φ) → ∀ r, r ∈ˢ relS A → ∀ a, a ∈ˢ A → ∀ b, b ∈ˢ A → ∀ t,
      let ρ' := cons t (cons b (cons a (cons r (cons A ρ))))
      let e := eqTm l (quotE l (.bvar 4) (.bvar 3)) (mkE l (.bvar 4) (.bvar 3) (.bvar 2)) (mkE l (.bvar 4) (.bvar 3) (.bvar 1))
      TyOk M φ ρ' e ∧ (t ∈ˢ app (app r a) b → pt ∈ˢ interp M φ ρ' e) := by
    intro A hA r hr a ha b hb' t ρ' e
    obtain ⟨q1, q2⟩ := quotE_ok (ρ := ρ') (i := 4) (j := 3) hQ hb hA hr
    obtain ⟨a1, a2⟩ := mkE_ok (ρ := ρ') (i := 4) (j := 3) (a := 2) hK hb hA hr ha
    obtain ⟨b1, b2⟩ := mkE_ok (ρ := ρ') (i := 4) (j := 3) (a := 1) hK hb hA hr hb'
    have hqt : interp M φ ρ' (quotE l (.bvar 4) (.bvar 3)) ∈ˢ typeU (l.eval φ) := by rw [q2]; exact quotV_mem_typeU hb hA
    have hma : interp M φ ρ' (mkE l (.bvar 4) (.bvar 3) (.bvar 2)) ∈ˢ interp M φ ρ' (quotE l (.bvar 4) (.bvar 3)) := by
      rw [q2, a2]; exact mkV_mem hA ha
    have hmb : interp M φ ρ' (mkE l (.bvar 4) (.bvar 3) (.bvar 1)) ∈ˢ interp M φ ρ' (quotE l (.bvar 4) (.bvar 3)) := by
      rw [q2, b2]; exact mkV_mem hA hb'
    refine ⟨tyOk_eq hE hb q1.1 hqt a1 hma b1 hmb, fun ht => ?_⟩
    have hs : interp M φ ρ' (mkE l (.bvar 4) (.bvar 3) (.bvar 2)) = interp M φ ρ' (mkE l (.bvar 4) (.bvar 3) (.bvar 1)) := by
      rw [a2, b2]; exact mkV_sound ha hb' (rel_of_mem hr ha hb' ht)
    have := hE.refl _ hqt _ hmb
    show pt ∈ˢ app (app (app (M "Eq" [l.eval φ]) (interp M φ ρ' (quotE l (.bvar 4) (.bvar 3))))
      (interp M φ ρ' (mkE l (.bvar 4) (.bvar 3) (.bvar 2)))) (interp M φ ρ' (mkE l (.bvar 4) (.bvar 3) (.bvar 1)))
    rw [hs]; exact this
  constructor
  · exact .pi (.sort hb) fun A hA => .pi (tyOk_relTy (IsTy_of_mem_typeU hA)) fun r hr =>
      .pi (.bvar (IsTy_of_mem_typeU hA)) fun a ha => .pi (.bvar (IsTy_of_mem_typeU hA)) fun b hb' =>
      .pi (tyOk_rel (ρ := cons b (cons a (cons r (cons A ρ)))) (i := 3) (j := 2) (a := 1) (b := 0) (IsTy_of_mem_typeU hA) hr ha hb')
      fun t _ => (key A hA r hr a ha b hb' t).1
  · exact pt_mem_piV_of fun A hA => ⟨IsTy_piV, pt_mem_piV_of fun r hr => ⟨IsTy_piV, pt_mem_piV_of fun a ha =>
      ⟨IsTy_piV, pt_mem_piV_of fun b hb' => ⟨IsTy_piV, pt_mem_piV_of fun t ht =>
        ⟨(key A hA r hr a ha b hb' t).1.2, (key A hA r hr a ha b hb' t).2 ht⟩⟩⟩⟩⟩

end Members

/-! ## con-leche's laws for the stored recursor -/

section Rules
variable {adm : Name → List Nat → Prop} {M : Name → List Nat → V}

/-- What the laws of `liftAux` ask of the level values it is used at: both sorts are within the bound, and `Eq` is `Eq` there. -/
def LiftLevels (adm : Name → List Nat → Prop) (M : Name → List Nat → V) : Prop :=
  ∀ v n, adm liftAux [v, n] → v ≤ bound (V := V) ∧ n ≤ bound (V := V) ∧ EqSem (M "Eq" [v]) v

/-- Values that fit `liftAux`'s first five arguments, spelled out. -/
theorem liftFit {φ : Name → Nat} {ρ : Nat → V} {l k : Level} (hQ : ∀ n, M "Quot" [n] = quotS [n]) (hb : l.eval φ ≤ bound (V := V))
    {xs : List V} {y : V} {C : Expr} (hxs : xs.length = 5) (h : TeleFitV M φ ρ (liftTyTo l k C) (xs ++ [y])) :
    ∃ A r B f p, xs = [A, r, B, f, p] ∧ A ∈ˢ typeU (l.eval φ) ∧ r ∈ˢ relS A ∧ B ∈ˢ typeU (k.eval φ) ∧ f ∈ˢ piV A (fun _ => B) ∧
      p ∈ˢ hypS (M "Eq" [k.eval φ]) A r B f ∧ y ∈ˢ quotV (l.eval φ) A (rel r) := by
  match xs, hxs with
  | [A, r, B, f, p], _ =>
    obtain ⟨hA, hr, hB, hf, hp, hy, -⟩ := h
    refine ⟨A, r, B, f, p, rfl, hA, hr, hB, hf, hp, ?_⟩
    have hy' : y ∈ˢ interp M φ (cons p (cons f (cons B (cons r (cons A ρ))))) (quotE l (.bvar 4) (.bvar 3)) := hy
    rwa [(quotE_ok (ρ := cons p (cons f (cons B (cons r (cons A ρ))))) (i := 4) (j := 3) hQ hb hA hr).2] at hy'

/-- Values that fit `Quot.mk`'s arguments, and its value there. -/
theorem mkFit {φ : Name → Nat} {ρ : Nat → V} {l : Level} (hK : ∀ n, M "Quot.mk" [n] = mkS [n]) {ys : List V}
    (hys : ys.length = 3) (h : TeleFitV M φ ρ (mkTy l) ys) :
    ∃ A r a, ys = [A, r, a] ∧ A ∈ˢ typeU (l.eval φ) ∧ r ∈ˢ relS A ∧ a ∈ˢ A ∧
      appList (M "Quot.mk" [l.eval φ]) ys = mkV (l.eval φ) A (rel r) a := by
  match ys, hys with
  | [A, r, a], _ =>
    obtain ⟨hA, hr, ha, -⟩ := h
    refine ⟨A, r, a, rfl, hA, hr, ha, ?_⟩
    rw [hK]; exact mkS_app hA hr ha

/-- **The ι equation of `liftAux`**, for `L` its set at a use, with nothing assumed about the class's level, set and relation but that it lies in the quotient. -/
theorem lift_iota {φ : Name → Nat} {ρ : Nat → V} {l k : Level} (hE : EqSem (M "Eq" [k.eval φ]) (k.eval φ))
    (hb : l.eval φ ≤ bound (V := V)) (hv : k.eval φ ≤ bound (V := V)) {L : V} (hL : L = liftS (M "Eq") [k.eval φ, l.eval φ])
    {A r B f p : V}
    (hA : A ∈ˢ typeU (l.eval φ)) (hr : r ∈ˢ relS A) (hB : B ∈ˢ typeU (k.eval φ)) (hf : f ∈ˢ piV A fun _ => B)
    (hp : p ∈ˢ hypS (M "Eq" [k.eval φ]) A r B f) {j : Nat} {A' r' a : V} (hA' : A' ∈ˢ typeU j) (ha : a ∈ˢ A')
    (hy : mkV j A' (rel r') a ∈ˢ quotV (l.eval φ) A (rel r)) :
    appList L [A, r, B, f, p, mkV j A' (rel r') a] =
        appList (interp M φ ρ (liftRhs l k)) [A, r, B, f, p, a] ∧
      SpineOk (interp M φ ρ (liftRhs l k)) [A, r, B, f, p, a] := by
  obtain ⟨haA, he⟩ := mkV_any hA hA' ha hy
  have hAt := IsTy_of_mem_typeU hA
  constructor
  · rw [he] at hy ⊢
    have h1 : appList L [A, r, B, f, p, mkV (l.eval φ) A (rel r) a] = app f a := by
      rw [hL]
      exact (appList_lamV hA).trans ((appList_lamV hr).trans ((appList_lamV hB).trans ((appList_lamV hf).trans
        ((appList_lamV hp).trans ((appList_lamV hy).trans (liftV_mk hA (hypS_spec hE hB hf hp) haA))))))
    have h2 : appList (interp M φ ρ (liftRhs l k)) [A, r, B, f, p, a] = app f a :=
      (appList_lamV hA).trans ((appList_lamV hr).trans ((appList_lamV hB).trans ((appList_lamV hf).trans
        ((appList_lamV hp).trans (appList_lamV haA)))))
    rw [h1, h2]
  · exact spineOk_lamV (IsTy_typeU _ hb) hA (spineOk_lamV IsTy_relS hr (spineOk_lamV (IsTy_typeU _ hv) hB
      (spineOk_lamV IsTy_piV hf (spineOk_lamV IsTy_piV hp (spineOk_lamV hAt haA trivial)))))

/-- The rule's right-hand side is well-denoted. -/
theorem liftRhs_ok {φ : Name → Nat} {ρ : Nat → V} {l k : Level} (hE : EqSem (M "Eq" [k.eval φ]) (k.eval φ))
    (hb : l.eval φ ≤ bound (V := V)) (hv : k.eval φ ≤ bound (V := V)) : WellDenoted M φ ρ (liftRhs l k) := by
  have lam : ∀ {ρ : Nat → V} {A b : Expr}, TyOk M φ ρ A → (∀ x, x ∈ˢ interp M φ ρ A → WellDenoted M φ (cons x ρ) b) →
      WellDenoted M φ ρ (.lam A b) := fun h h' => (WellDenoted_lam M φ _ _ _).2 ⟨h.1, h.2, h'⟩
  refine lam (.sort hb) fun A hA => lam (tyOk_relTy (IsTy_of_mem_typeU hA)) fun r hr => lam (.sort hv) fun B hB =>
    lam (.pi (.bvar (IsTy_of_mem_typeU hA)) fun _ _ => .bvar (IsTy_of_mem_typeU hB)) fun f hf =>
    lam (liftH_ok hE hv (IsTy_of_mem_typeU hA) hr hB hf) fun h _ => lam (.bvar (IsTy_of_mem_typeU hA)) fun a ha => ?_
  exact wd_app (A := A) (B := fun _ => B) trivial trivial hf (IsTy_of_mem_typeU hA) ha

/-- **con-leche's ι law holds for the stored recursor.** -/
theorem recRuleLaw_lift (hQ : ∀ n, M "Quot" [n] = quotS [n]) (hK : ∀ n, M "Quot.mk" [n] = mkS [n])
    (hL : ∀ v n, M liftAux [v, n] = liftS (M "Eq") [v, n]) (hlev : LiftLevels adm M) :
    RecRuleLaw adm M liftAux liftAuxCI 2 5 5 liftRule mkCI := by
  intro φ ρ us usj xs ys hus husj hadm _ hxs hys hfit hfitc _ _ _ _
  match us, hus, usj, husj with
  | [k, l], _, [j], _ =>
    obtain ⟨hv, hb, hE⟩ := hlev _ _ hadm
    obtain ⟨A', r', a, rfl, hA', -, ha, hval⟩ := mkFit (l := j) hK hys hfitc
    obtain ⟨A, r, B, f, p, rfl, hA, hr, hB, hf, hp, hy⟩ := liftFit (l := l) (k := k) hQ hb hxs hfit
    have hval' : appList (M liftRule.ctor ([j].map (Level.eval φ))) [A', r', a] = mkV (j.eval φ) A' (rel r') a := hval
    rw [hval'] at hy ⊢
    obtain ⟨h1, h2⟩ := lift_iota (ρ := ρ) hE hb hv (hL _ _) hA hr hB hf hp hA' ha hy
    exact ⟨h1, liftRhs_ok hE hb hv, h2⟩

/-- **con-leche's slot law holds for the stored recursor**: where the quotient holds the point its level value is `0`, so is that of the
constructor, and then `Quot.mk` is the point. -/
theorem recRuleSlotLaw_lift (hQ : ∀ n, M "Quot" [n] = quotS [n]) (hK : ∀ n, M "Quot.mk" [n] = mkS [n])
    (hlev : LiftLevels adm M) : RecRuleSlotLaw adm M liftAux liftAuxCI 5 liftRule mkCI := by
  intro φ ρ us usj xs ys hus husj hadm _ hxs hfit hl
  match us, hus, usj, husj with
  | [k, l], _, [j], _ =>
    obtain ⟨-, hb, -⟩ := hlev _ _ hadm
    obtain ⟨A, r, B, f, p, rfl, -, -, -, -, -, hy⟩ := liftFit (l := l) (k := k) hQ hb hxs hfit
    have hj : j.eval φ = l.eval φ := by simpa using hl rfl
    by_cases h0 : l.eval φ = 0
    · refine .inr ?_
      show appList (M "Quot.mk" [j.eval φ]) ys = pt
      rw [hj, h0, hK, mkS_zero]
      exact appList_pt' ys
    · exact absurd hy (quotV_strict h0).2

end Rules

end BoundedFragment
