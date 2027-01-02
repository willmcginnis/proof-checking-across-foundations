/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of finite-tower 0.4.0.
-/
import FiniteTower.Tower.Structure

/-!
# The tower has the laws of sets and levels

The laws of `TowerLib` that say nothing of functions, one theorem each, in the order of `Laws.lean`.
-/

namespace FiniteTower.Tower

/-- A lifted member of a set gives a witness for the underlying predicate. -/
theorem sets_apply_of_mem_lift {N : Nat} {a : T N} {A : V N} (h : Mem (lift N a) A) :
    (A : T N → Prop) a := by
  obtain ⟨b, hb, hab⟩ := h
  exact (lift_inj N hab).symm ▸ hb

/-- Extensionality. -/
theorem ext {N : Nat} {x y : V N} (h : ∀ z, Mem z x ↔ Mem z y) : x = y := by
  funext a
  apply propext
  exact ⟨fun ha => sets_apply_of_mem_lift ((h (lift N a)).mp ⟨a, ha, rfl⟩),
    fun ha => sets_apply_of_mem_lift ((h (lift N a)).mpr ⟨a, ha, rfl⟩)⟩

/-- Membership of a lifted thing. -/
theorem mem_lift {N : Nat} {a : T N} {A : V N} : Mem (lift N a) A ↔ (A : T N → Prop) a := by
  exact ⟨sets_apply_of_mem_lift, fun ha => ⟨a, ha, rfl⟩⟩

/-- The members of a separation. -/
theorem mem_sep {N : Nat} {A : V N} {P : V N → Prop} {z : V N} : Mem z (sep A P) ↔ Mem z A ∧ P z := by
  constructor
  · rintro ⟨a, ⟨ha, hp⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, hp⟩
  · rintro ⟨⟨a, ha, rfl⟩, hp⟩
    exact ⟨a, ⟨ha, hp⟩, rfl⟩

/-- The members of a number are numbers. -/
theorem mem_num {N n : Nat} {z : V N} : Mem z (num (N + 1) n) ↔ ∃ i, n.testBit i = true ∧ z = num (N + 1) i := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, hi, rfl⟩ := (num_succ_apply N n a).mp ha
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨num N i, (num_succ_apply N n _).mpr ⟨i, hi, rfl⟩, rfl⟩

/-- A power of two has just its exponent as a member. -/
theorem sets_mem_pow {N i : Nat} {z : V N} :
    Mem z (num (N + 1) (2 ^ i)) ↔ z = num (N + 1) i := by
  simp [mem_num, Nat.testBit_two_pow]

/-- The members of `{pt}`. -/
theorem mem_one {N : Nat} {z : V N} : Mem z one ↔ z = pt := by
  exact sets_mem_pow (i := 2)

/-- The members of the point: the set `{∅}` alone. -/
theorem mem_pt {N : Nat} {z : V N} : Mem z pt ↔ z = num (N + 1) 1 := by
  exact sets_mem_pow (i := 1)

/-- A subset of the singleton of the point is represented by a number. -/
theorem sets_truth_value {N : Nat} {A : V N} (h : ∀ z, Mem z A → z = pt) :
    ∃ i, A = num (N + 1) i := by
  by_cases hp : Mem pt A
  · refine ⟨4, ext fun z => ?_⟩
    change Mem z A ↔ Mem z one
    rw [mem_one]
    exact ⟨h z, fun hz => hz.symm ▸ hp⟩
  · refine ⟨0, ext fun z => ?_⟩
    rw [mem_num]
    constructor
    · intro hz
      exact (hp (h z hz ▸ hz)).elim
    · rintro ⟨i, hi, _⟩
      simp [Nat.zero_testBit] at hi

/-- The truth values are the subsets of `{pt}`. -/
theorem mem_univ_zero {N : Nat} {A : V N} : Mem A (univ 0) ↔ ∀ z, Mem z A → z = pt := by
  constructor
  · rintro ⟨a, ha, rfl⟩ z ⟨b, hb, rfl⟩
    exact ha b hb
  · intro h
    obtain ⟨i, rfl⟩ := sets_truth_value h
    exact ⟨num N i, fun b hb => h (lift N b) ⟨b, hb, rfl⟩, rfl⟩

/-- The types of a positive level: the sets that come from it. -/
theorem mem_univ_succ {N n : Nat} (hn : n + 1 ≤ N) {A : V N} : Mem A (univ (n + 1)) ↔ Low (N + 1) (n + 1) A := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro h
    obtain ⟨a, rfl⟩ := exists_of_low hn h
    exact ⟨a, h, rfl⟩

/-- The members of a type of a positive level come from the level below, and that says it all. -/
theorem mem_univ_succ_iff {N n : Nat} (hn : n + 1 ≤ N) {A : V N} :
    Mem A (univ (n + 1)) ↔ ∀ z, Mem z A → Low (N + 1) n z := by
  rw [mem_univ_succ hn]
  change (∀ a : T N, (A : T N → Prop) a → Low N n a) ↔ _
  constructor
  · rintro h z ⟨a, ha, rfl⟩
    exact (low_lift N n a).mpr (h a ha)
  · intro h a ha
    exact (low_lift N n a).mp (h (lift N a) (mem_lift.mpr ha))

/-- Every member of a universe comes from its level, including at level zero. -/
theorem sets_low_of_mem_univ {N n : Nat} {A : V N} (hn : n ≤ N) (h : Mem A (univ n)) :
    Low (N + 1) n A := by
  cases n with
  | zero =>
    obtain ⟨i, rfl⟩ := sets_truth_value (mem_univ_zero.mp h)
    exact low_num (N + 1) 0 i
  | succ n => exact (mem_univ_succ hn).mp h

/-- Each level is a type of the next. -/
theorem univ_mem_succ {N n : Nat} (hn : n < N) : Mem (univ n : V N) (univ (n + 1)) := by
  apply (mem_univ_succ_iff hn).mpr
  exact fun _ hz => sets_low_of_mem_univ (Nat.le_of_lt hn) hz

/-- The levels are cumulative. -/
theorem univ_mono {N m n : Nat} {x : V N} (h : m ≤ n) (hn : n ≤ N) (hx : Mem x (univ m)) : Mem x (univ n) := by
  cases n with
  | zero =>
    cases h
    exact hx
  | succ n =>
    exact (mem_univ_succ hn).mpr (low_mono h (sets_low_of_mem_univ (Nat.le_trans h hn) hx))

/-- A positive level is transitive. -/
theorem univ_trans {N n : Nat} {A x : V N} (h0 : n ≠ 0) (hn : n ≤ N) (hA : Mem A (univ n)) (hx : Mem x A) :
    Mem x (univ n) := by
  cases n with
  | zero => exact (h0 rfl).elim
  | succ n =>
    exact (mem_univ_succ hn).mpr (low_mono (Nat.le_succ n) ((mem_univ_succ_iff hn).mp hA x hx))

/-- A level holds every part of its members. -/
theorem mem_univ_of_sub {N n : Nat} {A B : V N} (hn : n ≤ N) (hA : Mem A (univ n)) (h : ∀ z, Mem z B → Mem z A) :
    Mem B (univ n) := by
  cases n with
  | zero => exact mem_univ_zero.mpr fun z hz => mem_univ_zero.mp hA z (h z hz)
  | succ n =>
    exact (mem_univ_succ_iff hn).mpr fun z hz => (mem_univ_succ_iff hn).mp hA z (h z hz)

/-- The point is not a truth value. -/
theorem pt_not_mem_univ_zero {N : Nat} : ¬ Mem (pt : V N) (univ 0) := by
  intro h
  have heq := mem_univ_zero.mp h (num (N + 1) 1) (mem_pt.mpr rfl)
  exact (by decide : (1 : Nat) ≠ 2) (num_inj (N + 1) heq)

/-- The point has at most one member. -/
theorem pt_subsingleton {N : Nat} {x y : V N} (hx : Mem x pt) (hy : Mem y pt) : x = y := by
  exact (mem_pt.mp hx).trans (mem_pt.mp hy).symm

end FiniteTower.Tower
