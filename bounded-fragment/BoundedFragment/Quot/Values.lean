/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment 0.3.0. New (not a copy).
-/
import BoundedFragment.EnvModel

/-!
# The sets of Lean's quotient constants

In any `SetLib`, up to its bound. The quotient of a set `A` in `Sort n` by a relation `r`, `quotV n A r`, is

* at `n = 0` the truth value `A` itself (a quotient of a proposition is that proposition);
* above it the set of the classes `cls A r a`, `a` in `A`, a class being the characteristic function of the equivalence that `r` generates.

The case split is on the level value `n`, not on the set `A`: so above `0` a quotient never holds the point (`quotV_strict`), even where `A` is a
truth value. con-leche's slot law for a recursor's major premise needs this.

* `quotV_mem_typeU`, `mkV_mem`, `quotV_ind`, `mkV_sound`: what `Quot`, `Quot.mk`, `Quot.ind`, `Quot.sound` ask;
* `liftV_mk`: `lift f (mk a) = f a`;
* `mkV_any`: a class made at any level, over any set, by any relation, if it lies in the quotient, is the class of the same element there.

con-leche's own set theory has the same plan for a quotient (the generated equivalence, a collapse at level 0, a representative by choice): `ConLeche/SetTheory/Derive/Quot.lean` in its
repository, at 4d39834. This file is not a copy of it.
-/

namespace BoundedFragment
open Fragment
open BoundedFragment.SetLib

universe u

variable {V : Type u} [SetLib V]

/-- The equivalence that `r` generates on the members of `A` (an element outside `A` is related to itself only). -/
inductive QRel (A : V) (r : V → V → Prop) : V → V → Prop where
  | rel {a b : V} : a ∈ˢ A → b ∈ˢ A → r a b → QRel A r a b
  | refl {a : V} : QRel A r a a
  | symm {a b : V} : QRel A r a b → QRel A r b a
  | trans {a b c : V} : QRel A r a b → QRel A r b c → QRel A r a c

/-- The class of `a`. -/
noncomputable def cls (A : V) (r : V → V → Prop) (a : V) : V := lamV A fun b => truthVal (QRel A r a b)

/-- **The quotient of `A` in `Sort n` by `r`.** -/
noncomputable def quotV (n : Nat) (A : V) (r : V → V → Prop) : V :=
  if n = 0 then A else sep (piV A fun _ => typeU 0) fun c => ∃ a, a ∈ˢ A ∧ c = cls A r a

/-- **The class of `a` in the quotient**: a proof, so the point, at `n = 0`. -/
noncomputable def mkV (n : Nat) (A : V) (r : V → V → Prop) (a : V) : V := if n = 0 then pt else cls A r a

open Classical in
/-- **The lifted function**: `f` at some element of the class. -/
noncomputable def liftV (n : Nat) (A : V) (r : V → V → Prop) (f q : V) : V :=
  app f (if h : ∃ a, a ∈ˢ A ∧ q = mkV n A r a then h.choose else pt)

variable {n : Nat} {A : V} {r : V → V → Prop}

theorem quotV_zero : quotV 0 A r = A := ite_eq_left rfl
theorem mkV_zero (a : V) : mkV 0 A r a = pt := ite_eq_left rfl
theorem quotV_pos (hn : n ≠ 0) : quotV n A r = sep (piV A fun _ => typeU 0) fun c => ∃ a, a ∈ˢ A ∧ c = cls A r a :=
  ite_eq_right hn
theorem mkV_pos (hn : n ≠ 0) (a : V) : mkV n A r a = cls A r a := ite_eq_right hn

/-- Over an inhabited set a class is a graph. -/
theorem cls_eq_graph {b : V} (hb : b ∈ˢ A) (a : V) : cls A r a = graph (fun b => truthVal (QRel A r a b)) A :=
  lamV_eq_graph (lamV_ne_pt_of hb (ne_pt_of_mem_univ_zero (truthVal_mem_univ_zero _)))

theorem cls_mem (a : V) : cls A r a ∈ˢ piV A fun _ => typeU 0 :=
  lamV_mem (fun _ _ => mem_typeU_zero.2 (truthVal_mem_univ_zero _)) (fun _ _ => IsTy_typeU 0 (Nat.zero_le _))

theorem rel_of_cls_eq {a b : V} (hb : b ∈ˢ A) (h : cls A r a = cls A r b) : QRel A r a b := by
  have h' : app (cls A r a) b = app (cls A r b) b := by rw [h]
  rw [cls, cls, app_lamV hb, app_lamV hb] at h'
  have hm : (pt : V) ∈ˢ truthVal (QRel A r b b) := pt_mem_truthVal .refl
  rw [← h'] at hm
  exact of_mem_truthVal hm

theorem cls_congr {a b : V} (h : QRel A r a b) : cls A r a = cls A r b :=
  lamV_congr fun _ _ => truthVal_congr ⟨fun hc => .trans (.symm h) hc, fun hc => .trans h hc⟩

/-- **`Quot.mk`**: a class lies in the quotient. -/
theorem mkV_mem (hA : A ∈ˢ typeU n) {a : V} (ha : a ∈ˢ A) : mkV n A r a ∈ˢ quotV n A r := by
  by_cases hn : n = 0
  · subst hn
    rw [mkV_zero, quotV_zero, ← eq_pt_of_mem_univ_zero (mem_typeU_zero.1 hA) ha]
    exact ha
  · rw [mkV_pos hn, quotV_pos hn]
    exact mem_sep_of (cls_mem a) ⟨a, ha, rfl⟩

/-- **`Quot.ind`**: every member of the quotient is a class. -/
theorem quotV_ind (hA : A ∈ˢ typeU n) {q : V} (hq : q ∈ˢ quotV n A r) : ∃ a, a ∈ˢ A ∧ q = mkV n A r a := by
  by_cases hn : n = 0
  · subst hn
    rw [quotV_zero] at hq
    exact ⟨q, hq, by rw [mkV_zero, eq_pt_of_mem_univ_zero (mem_typeU_zero.1 hA) hq]⟩
  · rw [quotV_pos hn] at hq
    obtain ⟨-, a, ha, he⟩ := mem_sep.1 hq
    exact ⟨a, ha, by rw [mkV_pos hn]; exact he⟩

/-- **`Quot.sound`**: related elements have one class. -/
theorem mkV_sound {a b : V} (ha : a ∈ˢ A) (hb : b ∈ˢ A) (h : r a b) : mkV n A r a = mkV n A r b := by
  by_cases hn : n = 0
  · subst hn; rw [mkV_zero, mkV_zero]
  · rw [mkV_pos hn, mkV_pos hn]; exact cls_congr (.rel ha hb h)

/-- **Above `0` a quotient is strict**: not the point, and without it. -/
theorem quotV_strict (hn : n ≠ 0) : Strict (quotV n A r) := by
  rw [quotV_pos hn]
  constructor
  · intro he
    obtain ⟨z, hz⟩ := exists_mem_pt (V := V)
    have hz' := hz
    rw [← he] at hz'
    obtain ⟨-, a, ha, hc⟩ := mem_sep.1 hz'
    rw [hc, cls_eq_graph ha] at hz
    exact graph_not_mem_pt hz
  · intro h
    obtain ⟨-, a, ha, hc⟩ := mem_sep.1 h
    rw [cls_eq_graph ha] at hc
    exact graph_ne_pt hc.symm

/-- **`Quot.{n} : Sort n`**, up to the bound. -/
theorem quotV_mem_typeU (hb : n ≤ bound (V := V)) (hA : A ∈ˢ typeU n) : quotV n A r ∈ˢ typeU n := by
  by_cases hn : n = 0
  · subst hn; rw [quotV_zero]; exact hA
  · refine mem_typeU_of_strict hn ?_ (quotV_strict hn)
    rw [quotV_pos hn]
    refine sep_mem_univ hb ?_
    have h := piV_mem_typeU (B := fun _ => typeU 0) hb (Nat.le_trans (Nat.one_le_iff_ne_zero.2 hn) hb) hA
      fun _ _ => typeU_mem_typeU_succ 0 (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hn) hb)
    rw [Fragment.Level.imaxNat_of_ne_zero (by omega), Nat.max_eq_left (by omega)] at h
    exact mem_univ_of_mem_typeU h

/-- **A class made anywhere**: at the level value `k`, over `A'`, by `r'`. If it lies in the quotient of `A` by `r` at `n`, its element lies in `A`
and it is that element's class there. No agreement of levels, sets or relations is assumed. -/
theorem mkV_any {k : Nat} {A' : V} {r' : V → V → Prop} {a : V} (hA : A ∈ˢ typeU n) (hA' : A' ∈ˢ typeU k) (ha : a ∈ˢ A')
    (h : mkV k A' r' a ∈ˢ quotV n A r) : a ∈ˢ A ∧ mkV k A' r' a = mkV n A r a := by
  by_cases hn : n = 0
  · subst hn
    rw [quotV_zero] at h
    have hp := eq_pt_of_mem_univ_zero (mem_typeU_zero.1 hA) h
    by_cases hk : k = 0
    · subst hk
      rw [eq_pt_of_mem_univ_zero (mem_typeU_zero.1 hA') ha, ← hp]
      exact ⟨h, by rw [mkV_zero]; exact hp⟩
    · rw [mkV_pos hk, cls_eq_graph ha] at hp
      exact absurd hp graph_ne_pt
  · by_cases hk : k = 0
    · subst hk
      rw [mkV_zero] at h
      exact absurd h (quotV_strict hn).2
    · obtain ⟨b, hb, he⟩ := quotV_ind hA h
      rw [mkV_pos hk, mkV_pos hn] at he
      have hd := he
      rw [cls_eq_graph ha, cls_eq_graph hb] at hd
      obtain rfl := graph_dom_unique hd
      have ht : app (cls A' r' a) a = app (cls A' r b) a := by rw [he]
      rw [cls, cls, app_lamV ha, app_lamV ha] at ht
      have hm : (pt : V) ∈ˢ truthVal (QRel A' r' a a) := pt_mem_truthVal .refl
      rw [ht] at hm
      exact ⟨ha, by rw [mkV_pos hk, mkV_pos hn, he]; exact cls_congr (of_mem_truthVal hm)⟩

/-- **`Quot.lift` computes**: at the class of `a` the lifted function is `f a`. -/
theorem liftV_mk (hA : A ∈ˢ typeU n) {f : V} (hr : ∀ a, a ∈ˢ A → ∀ b, b ∈ˢ A → r a b → app f a = app f b) {a : V}
    (ha : a ∈ˢ A) : liftV n A r f (mkV n A r a) = app f a := by
  have hex : ∃ b, b ∈ˢ A ∧ mkV n A r a = mkV n A r b := ⟨a, ha, rfl⟩
  unfold liftV
  rw [dite_eq_left hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  revert h1 h2
  generalize hex.choose = c
  intro h1 h2
  by_cases hn : n = 0
  · subst hn
    rw [eq_pt_of_mem_univ_zero (mem_typeU_zero.1 hA) ha, eq_pt_of_mem_univ_zero (mem_typeU_zero.1 hA) h1]
  · rw [mkV_pos hn, mkV_pos hn] at h2
    -- `f` is constant on the classes, both ends in `A`
    have hq : ∀ {a b : V}, QRel A r a b → a = b ∨ (a ∈ˢ A ∧ b ∈ˢ A ∧ app f a = app f b) := by
      intro a b h
      induction h with
      | rel ha hb h => exact .inr ⟨ha, hb, hr _ ha _ hb h⟩
      | refl => exact .inl rfl
      | symm _ ih =>
        rcases ih with h | ⟨h1, h2, h3⟩
        · exact .inl h.symm
        · exact .inr ⟨h2, h1, h3.symm⟩
      | trans _ _ ih1 ih2 =>
        rcases ih1 with rfl | ⟨h1, h2, h3⟩
        · exact ih2
        · rcases ih2 with rfl | ⟨h4, h5, h6⟩
          · exact .inr ⟨h1, h2, h3⟩
          · exact .inr ⟨h1, h5, h3.trans h6⟩
    rcases hq (rel_of_cls_eq h1 h2) with h | ⟨-, -, h⟩
    · rw [h]
    · exact h.symm

/-- The lifted function has its values where `f` has them. -/
theorem liftV_mem (hA : A ∈ˢ typeU n) {f B q : V} (hf : f ∈ˢ piV A fun _ => B) (hq : q ∈ˢ quotV n A r) :
    liftV n A r f q ∈ˢ B := by
  unfold liftV
  rw [dite_eq_left (quotV_ind hA hq)]
  exact app_mem_piV hf (quotV_ind hA hq).choose_spec.1

end BoundedFragment
