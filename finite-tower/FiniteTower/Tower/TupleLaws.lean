/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of finite-tower 0.4.0.
-/
import FiniteTower.Tower.SetLaws

/-!
# The tower has the laws of tuples and tags

The laws of `TowerIndLib`, one theorem each.
-/

namespace FiniteTower.Tower

/-- Tuples are injective. -/
theorem tuple_inj {N : Nat} {xs ys : List (V N)} (h : tuple xs = tuple ys) : xs = ys := by
  have ne (x : V N) (zs : List (V N)) : tuple (x :: zs) ≠ tuple [] := by
    intro he
    have hm : (tuple (x :: zs) : T N → Prop) (down N (num N 0)) :=
      Or.inl ⟨num N 0, (num_succ_apply N 1 _).mpr ⟨0, by decide, rfl⟩, rfl⟩
    rw [he, tuple, num_zero] at hm
    exact hm
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact False.elim (ne y ys h.symm)
  | cons x xs ih =>
    cases ys with
    | nil => exact False.elim (ne x xs h)
    | cons y ys =>
      rw [tuple, tuple] at h
      obtain ⟨hxy, htail⟩ := pair_inj (N + 1) (pair_inj (N + 1) h).2
      rw [hxy, ih htail]

/-- Tags are injective. -/
theorem tag_inj {N i j : Nat} {x y : V N} (h : tag i x = tag j y) : i = j ∧ x = y := by
  unfold tag at h
  obtain ⟨hij, hxy⟩ := pair_inj (N + 1) (pair_inj (N + 1) h).2
  exact ⟨num_inj (N + 1) hij, hxy⟩

/-- The two set bits of the marker 3 give distinct members of every tag. -/
theorem tuples_tag_two_members {N : Nat} (i : Nat) (x : V N) :
    ∃ a b, Mem a (tag i x) ∧ Mem b (tag i x) ∧ a ≠ b := by
  have member (k : Nat) (hk : (3 : Nat).testBit k = true) :
      Mem (lift N (down N (num N k))) (tag i x) := by
    refine ⟨down N (num N k), Or.inl ?_, rfl⟩
    exact ⟨num N k, (num_succ_apply N 3 _).mpr ⟨k, hk, rfl⟩, rfl⟩
  refine ⟨_, _, member 0 (by decide), member 1 (by decide), ?_⟩
  intro he
  exact Nat.zero_ne_one (num_inj N (down_inj N (lift_inj N he)))

/-- A tagged value is not the point. -/
theorem tag_ne_pt {N i : Nat} {x : V N} : tag i x ≠ pt := by
  intro h
  obtain ⟨a, b, ha, hb, hne⟩ := tuples_tag_two_members i x
  rw [h] at ha hb
  exact hne (pt_subsingleton ha hb)

/-- A tagged value is not a member of the point. -/
theorem tag_not_mem_pt {N i : Nat} {x : V N} : ¬ Mem (tag i x) pt := by
  intro h
  have uniq (z : V N) (hz : Mem z (num (N + 1) 1)) : z = num (N + 1) 0 := by
    obtain ⟨k, hk, rfl⟩ := mem_num.mp hz
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (numbers_bit_lt hk))]
  obtain ⟨a, b, ha, hb, hne⟩ := tuples_tag_two_members i x
  rw [mem_pt.mp h] at ha hb
  exact hne ((uniq a ha).trans (uniq b hb).symm)

/-- A tuple stays on the level of its parts. -/
theorem low_tuple {N j : Nat} {xs : List (V N)} (h : ∀ x ∈ xs, Low (N + 1) j x) : Low (N + 1) j (tuple xs) := by
  induction xs with
  | nil => exact low_num (N + 1) j 0
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have hxs := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    exact low_pair (low_num (N + 1) j 1) (low_pair hx hxs)

/-- A tagged value stays on the level of the value. -/
theorem low_tag {N j i : Nat} {x : V N} (h : Low (N + 1) j x) : Low (N + 1) j (tag i x) := by
  exact low_pair (low_num (N + 1) j 3) (low_pair (low_num (N + 1) j i) h)

/-- **A positive level has a type that includes every type of the level and is closed under tuples and tags**: the whole level
below. -/
theorem carrier {N n : Nat} (h0 : n ≠ 0) (hn : n ≤ N) : ∃ Y : V N, Mem Y (univ n) ∧
    (∀ X, Mem X (univ n) → ∀ z, Mem z X → Mem z Y) ∧ (∀ xs : List (V N), (∀ x ∈ xs, Mem x Y) → Mem (tuple xs) Y) ∧
    ∀ i x, Mem x Y → Mem (tag i x) Y := by
  cases n with
  | zero => exact False.elim (h0 rfl)
  | succ n =>
    let Y : V N := fun a : T N => Low (N + 1) n (lift N a)
    have memY (z : V N) : Mem z Y ↔ Low (N + 1) n z := by
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro hz
        obtain ⟨a, rfl⟩ := exists_of_low (Nat.le_of_succ_le hn) hz
        exact ⟨a, hz, rfl⟩
    refine ⟨Y, (mem_univ_succ_iff hn).mpr (fun z => (memY z).mp), ?_, ?_, ?_⟩
    · intro X hX z hz
      exact (memY z).mpr ((mem_univ_succ_iff hn).mp hX z hz)
    · intro xs hxs
      exact (memY _).mpr (low_tuple fun x hx => (memY x).mp (hxs x hx))
    · intro i x hx
      exact (memY _).mpr (low_tag ((memY x).mp hx))

end FiniteTower.Tower
