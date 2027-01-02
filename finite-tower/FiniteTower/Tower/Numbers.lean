/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of finite-tower 0.4.0.
-/

/-!
# The lowest level: a natural number is a finite set of natural numbers

`i` is a member of `n` when bit `i` of `n` is 1 (Ackermann, 1937). `up` and `down` are two injections of the naturals into
themselves with no value in common; both move every member of a number by `up`, and `up` puts 0 in as well. A pair is
the union of the first number's members moved by `down` and the second's moved by `up`. The same three definitions, read
for sets, serve at every higher level (`Levels.lean`); so a pair stays on the level of its parts.
-/

namespace FiniteTower.Tower

/-- The number whose members are the `f i`, for the members `i` of `n` below `b`. -/
def imageBelow (f : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => imageBelow f n b ||| (if n.testBit b then 1 <<< f b else 0)

/-- The number whose members are the `f i`, for the members `i` of `n` (each is below `n`). -/
def imageN (f : Nat → Nat) (n : Nat) : Nat := imageBelow f n n

/-- `upN` with a bound on the depth of the recursion. -/
def upTo : Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, n => 1 ||| imageN (upTo k) n

/-- `{0} ∪ {up i | i ∈ n}`. A member of `n` is below `n`, so depth `n` is enough. -/
def upN (n : Nat) : Nat := upTo n n

/-- `{up i | i ∈ n}`. -/
def downN (n : Nat) : Nat := imageN upN n

/-- `{down i | i ∈ a} ∪ {up i | i ∈ b}`. -/
def pairN (a b : Nat) : Nat := imageN downN a ||| imageN upN b

/-- A set bit has index strictly below the number. -/
theorem numbers_bit_lt {n i : Nat} (h : n.testBit i = true) : i < n :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.ge_two_pow_of_testBit h)

/-- The bounded image uses exactly the set bits below the bound. -/
theorem numbers_testBit_imageBelow (f : Nat → Nat) (n j b : Nat) :
    (imageBelow f n b).testBit j = true ↔ ∃ i, i < b ∧ n.testBit i = true ∧ j = f i := by
  induction b with
  | zero => simp [imageBelow]
  | succ b ih =>
    have step : (if n.testBit b then 1 <<< f b else 0 : Nat).testBit j = true ↔
        n.testBit b = true ∧ j = f b := by
      cases n.testBit b <;> simp [Nat.one_shiftLeft, Nat.testBit_two_pow, eq_comm]
    rw [imageBelow, Nat.testBit_or, Bool.or_eq_true, ih, step]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, Nat.lt_succ_of_lt hi, h⟩
      · exact ⟨b, Nat.lt_succ_self b, h⟩
    · rintro ⟨i, hi, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact Or.inl ⟨i, hlt, h⟩
      · exact Or.inr h

/-- The members of `imageN f n`. -/
theorem testBit_imageN (f : Nat → Nat) (n j : Nat) :
    (imageN f n).testBit j = true ↔ ∃ i, n.testBit i = true ∧ j = f i := by
  rw [imageN, numbers_testBit_imageBelow]
  constructor
  · rintro ⟨i, _, hi, he⟩
    exact ⟨i, hi, he⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨i, numbers_bit_lt hi, hi, he⟩

/-- Functions agreeing on the members of a number have equal images of it. -/
theorem numbers_image_congr {f g : Nat → Nat} {n : Nat}
    (h : ∀ i, n.testBit i = true → f i = g i) : imageN f n = imageN g n := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Bool.eq_iff_iff, testBit_imageN, testBit_imageN]
  constructor
  · rintro ⟨i, hi, he⟩
    exact ⟨i, hi, he.trans (h i hi)⟩
  · rintro ⟨i, hi, he⟩
    exact ⟨i, hi, he.trans (h i hi).symm⟩

/-- More depth changes nothing. -/
theorem upTo_eq (k n : Nat) (h : n ≤ k) : upTo k n = upN n := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    cases n with
    | zero => cases k <;> simp [upN, upTo, imageN, imageBelow]
    | succ n =>
      cases k with
      | zero => exact False.elim (Nat.not_succ_le_zero n h)
      | succ k =>
        rw [upN, upTo, upTo]
        apply congrArg (fun m : Nat => 1 ||| m)
        apply numbers_image_congr
        intro i hi
        have lt := numbers_bit_lt hi
        have le := Nat.lt_succ_iff.mp lt
        exact (ih i lt k (Nat.le_trans le (Nat.le_of_succ_le_succ h))).trans
          (ih i lt n le).symm

/-- Adding the member zero to `downN n` gives `upN n`. -/
theorem numbers_upN_eq (n : Nat) : upN n = 1 ||| downN n := by
  have himage : imageN (upTo n) n = imageN upN n :=
    numbers_image_congr fun i hi => upTo_eq n i (Nat.le_of_lt (numbers_bit_lt hi))
  rw [← upTo_eq (n + 1) n (Nat.le_succ n), upTo, himage, downN]

/-- The members of `upN n`. -/
theorem testBit_upN (n j : Nat) : (upN n).testBit j = true ↔ j = 0 ∨ ∃ i, n.testBit i = true ∧ j = upN i := by
  have hone : (1 : Nat).testBit j = true ↔ j = 0 := by
    change (2 ^ 0 : Nat).testBit j = true ↔ j = 0
    rw [Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]
  rw [numbers_upN_eq, downN, Nat.testBit_or, Bool.or_eq_true, hone, testBit_imageN]

/-- The members of `downN n`. -/
theorem testBit_downN (n j : Nat) : (downN n).testBit j = true ↔ ∃ i, n.testBit i = true ∧ j = upN i := by
  exact testBit_imageN upN n j

/-- The members of a pair. -/
theorem testBit_pairN (a b j : Nat) : (pairN a b).testBit j = true ↔
    (∃ i, a.testBit i = true ∧ j = downN i) ∨ ∃ i, b.testBit i = true ∧ j = upN i := by
  rw [pairN, Nat.testBit_or, Bool.or_eq_true, testBit_imageN, testBit_imageN]

/-- `up` never gives 0. -/
theorem upN_ne_zero (n : Nat) : upN n ≠ 0 := by
  intro h
  have hz := (testBit_upN n 0).mpr (Or.inl rfl)
  simp [h] at hz

/-- `up` is injective. -/
theorem upN_inj {a b : Nat} (h : upN a = upN b) : a = b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hi
      have hu := (testBit_upN a (upN i)).mpr (Or.inr ⟨i, hi, rfl⟩)
      rw [h, testBit_upN] at hu
      obtain ⟨j, hj, he⟩ := hu.resolve_left (upN_ne_zero i)
      rw [ih i (numbers_bit_lt hi) he]
      exact hj
    · intro hi
      have hu := (testBit_upN b (upN i)).mpr (Or.inr ⟨i, hi, rfl⟩)
      rw [← h, testBit_upN] at hu
      obtain ⟨j, hj, he⟩ := hu.resolve_left (upN_ne_zero i)
      rw [← ih j (numbers_bit_lt hj) he.symm]
      exact hj

/-- `down` is injective. -/
theorem downN_inj {a b : Nat} (h : downN a = downN b) : a = b := by
  apply upN_inj
  rw [numbers_upN_eq, numbers_upN_eq, h]

/-- `down` and `up` have no value in common. -/
theorem downN_ne_upN (a b : Nat) : downN a ≠ upN b := by
  intro h
  have hz := (testBit_upN b 0).mpr (Or.inl rfl)
  rw [← h, testBit_downN] at hz
  obtain ⟨i, _, he⟩ := hz
  exact upN_ne_zero i he.symm

/-- A pair determines its parts. -/
theorem pairN_inj {a b a' b' : Nat} (h : pairN a b = pairN a' b') : a = a' ∧ b = b' := by
  have left (x y i : Nat) : (pairN x y).testBit (downN i) = x.testBit i := by
    rw [Bool.eq_iff_iff, testBit_pairN]
    constructor
    · rintro (⟨j, hj, he⟩ | ⟨j, _, he⟩)
      · exact downN_inj he ▸ hj
      · exact False.elim (downN_ne_upN i j he)
    · exact fun hi => Or.inl ⟨i, hi, rfl⟩
  have right (x y i : Nat) : (pairN x y).testBit (upN i) = y.testBit i := by
    rw [Bool.eq_iff_iff, testBit_pairN]
    constructor
    · rintro (⟨j, _, he⟩ | ⟨j, hj, he⟩)
      · exact False.elim (downN_ne_upN j i he.symm)
      · exact upN_inj he ▸ hj
    · exact fun hi => Or.inr ⟨i, hi, rfl⟩
  constructor
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [← left a b i, h, left]
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [← right a b i, h, right]

/-- A finite set that is given by a function on the members of a number is again a number. -/
theorem exists_imageN (f : Nat → Nat) (n : Nat) : ∃ m : Nat, ∀ j, m.testBit j = true ↔ ∃ i, n.testBit i = true ∧ j = f i := by
  exact ⟨imageN f n, testBit_imageN f n⟩

/-- The union of two numbers' members is a number's. -/
theorem exists_unionN (a b : Nat) : ∃ m : Nat, ∀ j, m.testBit j = true ↔ a.testBit j = true ∨ b.testBit j = true := by
  refine ⟨a ||| b, fun j => ?_⟩
  rw [Nat.testBit_or, Bool.or_eq_true]

end FiniteTower.Tower
