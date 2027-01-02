/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of finite-tower 0.4.0.
-/
import FiniteTower.Tower.Numbers

/-!
# The tower of types over the natural numbers

`T 0` is the natural numbers, `T (k + 1)` all sets of members of `T k`. `lift k` puts level `k` into level `k + 1`: a number
becomes the set of its members, a set the set of its members lifted. `Low k j x` says that `x : T k` comes from level `j`.

The maps `up`, `down` and `pair` are those of `Numbers.lean`, read for sets. They commute with `lift`; that is why they
keep `Low`, so that pairs, and with them graphs of functions, tuples and tags, need no level of their own.

Everything here is definable without choice.
-/

namespace FiniteTower.Tower

/-- **The tower.** -/
def T : Nat → Type
  | 0 => Nat
  | k + 1 => T k → Prop

/-- Level `k` inside level `k + 1`. -/
def lift : (k : Nat) → T k → T (k + 1)
  | 0, (n : Nat) => fun (i : Nat) => n.testBit i = true
  | k + 1, S => fun y => ∃ x, S x ∧ y = lift k x

/-- The empty set of each level. -/
def zero : (k : Nat) → T k
  | 0 => (0 : Nat)
  | _ + 1 => fun _ => False

/-- The number `n` at level `k`. -/
def num : (k : Nat) → Nat → T k
  | 0, n => (n : Nat)
  | k + 1, n => lift k (num k n)

/-- `{∅} ∪ {up x | x ∈ S}`. -/
def up : (k : Nat) → T k → T k
  | 0, (n : Nat) => (upN n : Nat)
  | k + 1, S => fun y => y = zero k ∨ ∃ x, S x ∧ y = up k x

/-- `{up x | x ∈ S}`. -/
def down : (k : Nat) → T k → T k
  | 0, (n : Nat) => (downN n : Nat)
  | k + 1, S => fun y => ∃ x, S x ∧ y = up k x

/-- `{down x | x ∈ A} ∪ {up x | x ∈ B}`: a pair on the level of its parts. -/
def pair : (k : Nat) → T k → T k → T k
  | 0, (a : Nat), (b : Nat) => (pairN a b : Nat)
  | k + 1, A, B => fun y => (∃ x, A x ∧ y = down k x) ∨ ∃ x, B x ∧ y = up k x

/-- `x : T k` comes from level `j` (always true when `k ≤ j`). -/
def Low : (k : Nat) → (j : Nat) → T k → Prop
  | 0, _, _ => True
  | k + 1, 0, S => ∃ a, Low k 0 a ∧ S = lift k a
  | k + 1, j + 1, S => ∀ y, S y → Low k j y

/-- An injective map preserves and reflects membership in its image. -/
theorem levels_image_iff {α β : Type} (f : α → β) (hf : ∀ {x y}, f x = f y → x = y)
    (S : α → Prop) (x : α) : (∃ z, S z ∧ f x = f z) ↔ S x := by
  constructor
  · rintro ⟨z, hz, he⟩
    exact (hf he).symm ▸ hz
  · exact fun hx => ⟨x, hx, rfl⟩

/-- Lifting loses nothing. -/
theorem lift_inj (k : Nat) {a b : T k} (h : lift k a = lift k b) : a = b := by
  induction k with
  | zero =>
    apply Nat.eq_of_testBit_eq
    intro i
    exact Bool.eq_iff_iff.mpr (Iff.of_eq (congrFun h i))
  | succ k ih =>
    funext x
    apply propext
    have he := Iff.of_eq (congrFun h (lift k x))
    exact (levels_image_iff (lift k) ih a x).symm.trans
      (he.trans (levels_image_iff (lift k) ih b x))

/-- The empty set is lifted to the empty set. -/
theorem lift_zero (k : Nat) : lift k (zero k) = zero (k + 1) := by
  cases k with
  | zero =>
    funext i
    change Nat at i
    change ((0 : Nat).testBit i = true) = False
    simp
  | succ k =>
    funext y
    change (∃ x : T k, False ∧ y = lift k x) = False
    simp

/-- The empty set is the number 0. -/
theorem num_zero (k : Nat) : num k 0 = zero k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change lift k (num k 0) = zero (k + 1)
    rw [ih, lift_zero]

/-- Different numbers are different at every level. -/
theorem num_inj (k : Nat) {m n : Nat} (h : num k m = num k n) : m = n := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (lift_inj k h)

/-- The members of a number, at every level. -/
theorem num_succ_apply (k n : Nat) (y : T k) :
    (num (k + 1) n : T k → Prop) y ↔ ∃ i, n.testBit i = true ∧ y = num k i := by
  induction k with
  | zero =>
    change Nat at y
    change n.testBit y = true ↔ ∃ i, n.testBit i = true ∧ (y : Nat) = i
    simp
  | succ k ih =>
    change (∃ x : T k, num (k + 1) n x ∧ y = lift k x) ↔ _
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, hi, rfl⟩ := (ih x).mp hx
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨num k i, (ih _).mpr ⟨i, hi, rfl⟩, rfl⟩

/-- `up` commutes with lifting. -/
theorem lift_up (k : Nat) (a : T k) : lift k (up k a) = up (k + 1) (lift k a) := by
  induction k with
  | zero =>
    funext y
    exact propext (testBit_upN a y)
  | succ k ih =>
    funext y
    apply propext
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases hx with rfl | ⟨z, hz, rfl⟩
      · exact Or.inl (lift_zero k)
      · exact Or.inr ⟨lift k z, ⟨z, hz, rfl⟩, ih z⟩
    · rintro (rfl | ⟨x, ⟨z, hz, rfl⟩, rfl⟩)
      · exact ⟨zero k, Or.inl rfl, (lift_zero k).symm⟩
      · exact ⟨up k z, Or.inr ⟨z, hz, rfl⟩, (ih z).symm⟩

/-- `down` commutes with lifting. -/
theorem lift_down (k : Nat) (a : T k) : lift k (down k a) = down (k + 1) (lift k a) := by
  cases k with
  | zero =>
    funext y
    exact propext (testBit_downN a y)
  | succ k =>
    funext y
    apply propext
    constructor
    · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨lift k z, ⟨z, hz, rfl⟩, lift_up k z⟩
    · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨up k z, ⟨z, hz, rfl⟩, (lift_up k z).symm⟩

/-- A pair is lifted to the pair of the lifted parts. -/
theorem lift_pair (k : Nat) (a b : T k) : lift k (pair k a b) = pair (k + 1) (lift k a) (lift k b) := by
  cases k with
  | zero =>
    funext y
    exact propext (testBit_pairN a b y)
  | succ k =>
    funext y
    apply propext
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases hx with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · exact Or.inl ⟨lift k z, ⟨z, hz, rfl⟩, lift_down k z⟩
      · exact Or.inr ⟨lift k z, ⟨z, hz, rfl⟩, lift_up k z⟩
    · rintro (⟨x, ⟨z, hz, rfl⟩, rfl⟩ | ⟨x, ⟨z, hz, rfl⟩, rfl⟩)
      · exact ⟨down k z, Or.inl ⟨z, hz, rfl⟩, (lift_down k z).symm⟩
      · exact ⟨up k z, Or.inr ⟨z, hz, rfl⟩, (lift_up k z).symm⟩

/-- `up` never gives the empty set. -/
theorem up_ne_zero (k : Nat) (a : T k) : up k a ≠ zero k := by
  cases k with
  | zero => exact upN_ne_zero a
  | succ k =>
    intro h
    have hz : up (k + 1) a (zero k) := Or.inl rfl
    rw [h] at hz
    exact hz

/-- `up` is injective. -/
theorem up_inj (k : Nat) {a b : T k} (h : up k a = up k b) : a = b := by
  induction k with
  | zero => exact upN_inj h
  | succ k ih =>
    funext x
    apply propext
    have mem (S : T (k + 1)) : up (k + 1) S (up k x) ↔ S x := by
      exact (or_iff_right (up_ne_zero k x)).trans (levels_image_iff (up k) ih S x)
    exact (mem a).symm.trans ((Iff.of_eq (congrFun h (up k x))).trans (mem b))

/-- `down` is injective. -/
theorem down_inj (k : Nat) {a b : T k} (h : down k a = down k b) : a = b := by
  cases k with
  | zero => exact downN_inj h
  | succ k =>
    funext x
    apply propext
    have he := Iff.of_eq (congrFun h (up k x))
    exact (levels_image_iff (up k) (up_inj k) a x).symm.trans
      (he.trans (levels_image_iff (up k) (up_inj k) b x))

/-- `down` and `up` have no value in common. -/
theorem down_ne_up (k : Nat) (a b : T k) : down k a ≠ up k b := by
  cases k with
  | zero => exact downN_ne_upN a b
  | succ k =>
    intro h
    have hz : down (k + 1) a (zero k) := by
      rw [h]
      exact Or.inl rfl
    obtain ⟨x, _, he⟩ := hz
    exact up_ne_zero k x he.symm

/-- A pair determines its parts. -/
theorem pair_inj (k : Nat) {a b a' b' : T k} (h : pair k a b = pair k a' b') : a = a' ∧ b = b' := by
  cases k with
  | zero => exact pairN_inj h
  | succ k =>
    constructor
    · funext x
      apply propext
      have mem (A B : T (k + 1)) : pair (k + 1) A B (down k x) ↔ A x := by
        refine (or_iff_left ?_).trans (levels_image_iff (down k) (down_inj k) A x)
        rintro ⟨y, _, he⟩
        exact down_ne_up k x y he
      exact (mem a b).symm.trans ((Iff.of_eq (congrFun h (down k x))).trans (mem a' b'))
    · funext x
      apply propext
      have mem (A B : T (k + 1)) : pair (k + 1) A B (up k x) ↔ B x := by
        refine (or_iff_right ?_).trans (levels_image_iff (up k) (up_inj k) B x)
        rintro ⟨y, _, he⟩
        exact down_ne_up k y x he.symm
      exact (mem a b).symm.trans ((Iff.of_eq (congrFun h (up k x))).trans (mem a' b'))

/-- Everything at level `k` comes from level `k`, and from every higher one. -/
theorem low_of_le {k j : Nat} (h : k ≤ j) (x : T k) : Low k j x := by
  induction k generalizing j with
  | zero => trivial
  | succ k ih =>
    cases j with
    | zero => exact False.elim (Nat.not_succ_le_zero k h)
    | succ j => exact fun y _ => ih (Nat.le_of_succ_le_succ h) y

/-- Each member of a set lifted from level zero also comes from level zero. -/
theorem levels_low_zero_mem {k : Nat} {S : T (k + 1)} (hS : Low (k + 1) 0 S)
    {y : T k} (hy : S y) : Low k 0 y := by
  induction k with
  | zero => trivial
  | succ k ih =>
    obtain ⟨a, ha, rfl⟩ := hS
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, ih ha hx, rfl⟩

/-- The levels are cumulative. -/
theorem low_mono {k i j : Nat} (h : i ≤ j) {x : T k} (hx : Low k i x) : Low k j x := by
  induction k generalizing i j with
  | zero => trivial
  | succ k ih =>
    cases j with
    | zero =>
      have hi := Nat.eq_zero_of_le_zero h
      subst i
      exact hx
    | succ j =>
      intro y hy
      cases i with
      | zero => exact ih (Nat.zero_le j) (levels_low_zero_mem hx hy)
      | succ i => exact ih (Nat.le_of_succ_le_succ h) (hx y hy)

/-- Lifting does not change where a thing comes from. -/
theorem low_lift (k j : Nat) (a : T k) : Low (k + 1) j (lift k a) ↔ Low k j a := by
  induction k generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨fun _ => trivial, fun ha => ⟨a, ha, rfl⟩⟩
    | succ j => exact ⟨fun _ => trivial, fun _ _ _ => trivial⟩
  | succ k ih =>
    cases j with
    | zero =>
      constructor
      · rintro ⟨b, hb, he⟩
        exact (lift_inj (k + 1) he).symm ▸ hb
      · exact fun ha => ⟨a, ha, rfl⟩
    | succ j =>
      constructor
      · intro h x hx
        exact (ih j x).mp (h (lift k x) ⟨x, hx, rfl⟩)
      · rintro h y ⟨x, hx, rfl⟩
        exact (ih j x).mpr (h x hx)

/-- A member comes from every level that its set comes from, level 0 among them. -/
theorem low_mem {k j : Nat} {S : T (k + 1)} (hS : Low (k + 1) j S) {y : T k} (hy : S y) : Low k j y := by
  cases j with
  | zero => exact levels_low_zero_mem hS hy
  | succ j => exact low_mono (Nat.le_succ j) (hS y hy)

/-- What comes from a lower level is a lifted thing. -/
theorem exists_of_low {k j : Nat} (h : j ≤ k) {S : T (k + 1)} (hS : Low (k + 1) j S) : ∃ a, S = lift k a := by
  induction k generalizing j with
  | zero =>
    have hj := Nat.eq_zero_of_le_zero h
    subst j
    obtain ⟨a, _, ha⟩ := hS
    exact ⟨a, ha⟩
  | succ k ih =>
    cases j with
    | zero =>
      obtain ⟨a, _, ha⟩ := hS
      exact ⟨a, ha⟩
    | succ j =>
      refine ⟨fun x => S (lift k x), ?_⟩
      funext y
      apply propext
      constructor
      · intro hy
        obtain ⟨x, rfl⟩ := ih (Nat.le_of_succ_le_succ h) (hS y hy)
        exact ⟨x, hy, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact hx

/-- Every value from level zero is represented by a natural number. -/
theorem levels_eq_num {k : Nat} {x : T k} (h : Low k 0 x) : ∃ n, x = num k n := by
  induction k with
  | zero => exact ⟨x, rfl⟩
  | succ k ih =>
    obtain ⟨a, ha, rfl⟩ := h
    obtain ⟨n, rfl⟩ := ih ha
    exact ⟨n, rfl⟩

/-- Numbers come from level 0. -/
theorem low_num (k j n : Nat) : Low k j (num k n) := by
  induction k with
  | zero => trivial
  | succ k ih => exact (low_lift k j (num k n)).mpr ih

/-- `up` stays on its level. -/
theorem low_up {k j : Nat} {a : T k} (h : Low k j a) : Low k j (up k a) := by
  induction k generalizing j with
  | zero => trivial
  | succ k ih =>
    cases j with
    | zero =>
      obtain ⟨x, hx, rfl⟩ := h
      exact ⟨up k x, ih hx, (lift_up k x).symm⟩
    | succ j =>
      rintro y (rfl | ⟨x, hx, rfl⟩)
      · rw [← num_zero]
        exact low_num k j 0
      · exact ih (h x hx)

/-- `down` stays on its level. -/
theorem low_down {k j : Nat} {a : T k} (h : Low k j a) : Low k j (down k a) := by
  induction k generalizing j with
  | zero => trivial
  | succ k ih =>
    cases j with
    | zero =>
      obtain ⟨x, hx, rfl⟩ := h
      exact ⟨down k x, ih hx, (lift_down k x).symm⟩
    | succ j =>
      rintro y ⟨x, hx, rfl⟩
      exact low_up (h x hx)

/-- **A pair stays on the level of its parts.** -/
theorem low_pair {k j : Nat} {a b : T k} (ha : Low k j a) (hb : Low k j b) : Low k j (pair k a b) := by
  induction k generalizing j with
  | zero => trivial
  | succ k ih =>
    cases j with
    | zero =>
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      exact ⟨pair k x y, ih hx hy, (lift_pair k x y).symm⟩
    | succ j =>
      rintro z (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact low_down (ha x hx)
      · exact low_up (hb y hy)

/-- **Images of level-0 sets are level-0 sets**: the set of the `g x`, for the members `x` of a set from level 0, when every `g x` comes
from level 0. -/
theorem low_image {k : Nat} {S : T (k + 1)} (hS : Low (k + 1) 0 S) (g : T k → T k)
    (hg : ∀ x, S x → Low k 0 (g x)) : Low (k + 1) 0 (fun y => ∃ x, S x ∧ y = g x) := by
  obtain ⟨n, rfl⟩ := levels_eq_num hS
  have values : ∀ i : Nat, ∃ j : Nat, n.testBit i = true → g (num k i) = num k j := by
    intro i
    by_cases hi : n.testBit i = true
    · obtain ⟨j, hj⟩ := levels_eq_num (hg (num k i) ((num_succ_apply k n _).mpr ⟨i, hi, rfl⟩))
      exact ⟨j, fun _ => hj⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  obtain ⟨f, hf⟩ := Classical.skolem.mp values
  obtain ⟨m, hm⟩ := exists_imageN f n
  have he : (fun y : T k => ∃ x, num (k + 1) n x ∧ y = g x) = num (k + 1) m := by
    funext y
    apply propext
    rw [num_succ_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨i, hi, rfl⟩ := (num_succ_apply k n x).mp hx
      exact ⟨f i, (hm _).mpr ⟨i, hi, rfl⟩, hf i hi⟩
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨i, hi, rfl⟩ := (hm j).mp hj
      exact ⟨num k i, (num_succ_apply k n _).mpr ⟨i, hi, rfl⟩, (hf i hi).symm⟩
  rw [he]
  exact low_num (k + 1) 0 m

/-- The union of two sets from level 0 is one. -/
theorem low_union {k : Nat} {S S' : T (k + 1)} (hS : Low (k + 1) 0 S) (hS' : Low (k + 1) 0 S') :
    Low (k + 1) 0 (fun y => S y ∨ S' y) := by
  obtain ⟨a, rfl⟩ := levels_eq_num hS
  obtain ⟨b, rfl⟩ := levels_eq_num hS'
  obtain ⟨m, hm⟩ := exists_unionN a b
  have he : (fun y : T k => num (k + 1) a y ∨ num (k + 1) b y) = num (k + 1) m := by
    funext y
    apply propext
    rw [num_succ_apply, num_succ_apply, num_succ_apply]
    simp only [hm, or_and_right, exists_or]
  rw [he]
  exact low_num (k + 1) 0 m

end FiniteTower.Tower
