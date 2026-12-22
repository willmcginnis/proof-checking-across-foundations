/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of zf-stages-link 0.1.0.

-/
import Mathlib.SetTheory.ZFC.VonNeumann

/-!
# The ordinals `ω²·n` and the ranks of pairs and products

What the instance in `StageSet.lean` needs of ordinal arithmetic and of ranks, in Mathlib's `ZFSet.{0}` and
`Ordinal.{0}`. The two facts everything rests on:

* `lt_topOrd_iff`: `ω³` is the supremum of the `ω²·n`;
* `add_omega_lt_stageOrd`: `ρ < ω²·n → ρ + ω < ω²·n` (`ω²·n = ω·(ω·n)` is a limit of limit ordinals).

Nothing here uses that `ZFSet` is large: every ordinal is below or equal to `ω³`, every set is a member of
`V_(ω³)` or `V_(ω³)` itself or a power set of a product over it.
-/

namespace ZfStagesLink

open Order
open scoped Ordinal ZFSet

noncomputable section

/-! ## Ordinals -/

/-- `ω²·n`, the height of stage `n`. -/
def stageOrd (n : ℕ) : Ordinal.{0} := ω ^ (2 : ℕ) * (n : Ordinal.{0})

/-- `ω³`, the height of the structure. -/
def topOrd : Ordinal.{0} := ω ^ (3 : ℕ)

theorem omega_sq_pos : (0 : Ordinal.{0}) < ω ^ (2 : ℕ) := by
  rw [pow_two]
  exact mul_pos Ordinal.omega0_pos Ordinal.omega0_pos

theorem stageOrd_eq (n : ℕ) : stageOrd n = ω * (ω * (n : Ordinal.{0})) := by
  unfold stageOrd
  rw [pow_two, mul_assoc]

theorem stageOrd_one : stageOrd 1 = ω * ω := by
  rw [stageOrd_eq, Nat.cast_one, mul_one]

theorem stageOrd_lt {m n : ℕ} (h : m < n) : stageOrd m < stageOrd n :=
  mul_lt_mul_of_pos_left (by exact_mod_cast h) omega_sq_pos

theorem stageOrd_le {m n : ℕ} (h : m ≤ n) : stageOrd m ≤ stageOrd n := by
  rcases Nat.lt_or_eq_of_le h with h | h
  · exact (stageOrd_lt h).le
  · rw [h]

/-- `ω³` is the supremum of the `ω²·n`: the structure is the union of its stages. -/
theorem lt_topOrd_iff {o : Ordinal.{0}} : o < topOrd ↔ ∃ n : ℕ, o < stageOrd n := by
  have e : topOrd = ω ^ (2 : ℕ) * ω := pow_succ _ 2
  rw [e, Ordinal.lt_mul_iff_of_isSuccLimit Ordinal.isSuccLimit_omega0]
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.1 hc
    exact ⟨n, h⟩
  · rintro ⟨n, h⟩
    exact ⟨n, Ordinal.natCast_lt_omega0 n, h⟩

theorem stageOrd_lt_topOrd (n : ℕ) : stageOrd n < topOrd :=
  lt_topOrd_iff.2 ⟨n + 1, stageOrd_lt n.lt_succ_self⟩

theorem natCast_pos' {n : ℕ} (hn : n ≠ 0) : (0 : Ordinal.{0}) < (n : Ordinal.{0}) := by
  exact_mod_cast Nat.pos_of_ne_zero hn

theorem isSuccLimit_stageOrd {n : ℕ} (hn : n ≠ 0) : IsSuccLimit (stageOrd n) := by
  rw [stageOrd_eq]
  exact Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0
    (mul_pos Ordinal.omega0_pos (natCast_pos' hn))

theorem isSuccLimit_topOrd : IsSuccLimit topOrd := by
  have e : topOrd = ω ^ (2 : ℕ) * ω := pow_succ _ 2
  rw [e]
  exact Ordinal.isSuccLimit_mul_right omega_sq_pos Ordinal.isSuccLimit_omega0

theorem omega_le_stageOrd {n : ℕ} (hn : n ≠ 0) : ω ≤ stageOrd n :=
  Ordinal.omega0_le_of_isSuccLimit (isSuccLimit_stageOrd hn)

theorem omega_le_topOrd : ω ≤ topOrd :=
  Ordinal.omega0_le_of_isSuccLimit isSuccLimit_topOrd

theorem ne_zero_of_lt_stageOrd {n : ℕ} {o : Ordinal.{0}} (h : o < stageOrd n) : n ≠ 0 := by
  rintro rfl
  rw [stageOrd_eq, Nat.cast_zero, mul_zero, mul_zero] at h
  exact absurd h (by simp)

/-- **`ω²·n` is a limit of limit ordinals**: below it one can add `ω`. -/
theorem add_omega_lt_stageOrd {n : ℕ} {o : Ordinal.{0}} (h : o < stageOrd n) : o + ω < stageOrd n := by
  have hn := ne_zero_of_lt_stageOrd h
  rw [stageOrd_eq] at h ⊢
  have hl : IsSuccLimit (ω * (n : Ordinal.{0})) :=
    Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 (natCast_pos' hn)
  obtain ⟨c, hc, hoc⟩ := (Ordinal.lt_mul_iff_of_isSuccLimit hl).1 h
  calc o + ω ≤ ω * c + ω := add_le_add hoc.le le_rfl
    _ = ω * succ c := (Ordinal.mul_succ _ _).symm
    _ < ω * (ω * (n : Ordinal.{0})) := mul_lt_mul_of_pos_left (hl.succ_lt hc) Ordinal.omega0_pos

theorem isSuccLimit_add_omega (o : Ordinal.{0}) : IsSuccLimit (o + ω) :=
  Ordinal.isSuccLimit_add o Ordinal.isSuccLimit_omega0

theorem le_add_omega (o : Ordinal.{0}) : o ≤ o + ω := le_self_add

/-! ## Ranks -/

theorem rank_le_of_forall_mem {x y : ZFSet.{0}} (h : ∀ z, z ∈ x → z ∈ y) : ZFSet.rank x ≤ ZFSet.rank y :=
  ZFSet.rank_mono fun z hz => h z hz

/-- A Kuratowski pair has rank below any limit ordinal above the ranks of its components. -/
theorem rank_kpair_lt {a b : ZFSet.{0}} {o : Ordinal.{0}} (ho : IsSuccLimit o) (ha : ZFSet.rank a < o)
    (hb : ZFSet.rank b < o) : ZFSet.rank (ZFSet.pair a b) < o := by
  unfold ZFSet.pair
  rw [ZFSet.rank_insert, ZFSet.rank_singleton, ZFSet.rank_singleton, ZFSet.rank_insert, ZFSet.rank_singleton]
  exact max_lt (ho.succ_lt (ho.succ_lt ha)) (ho.succ_lt (max_lt (ho.succ_lt ha) (ho.succ_lt hb)))

theorem rank_snd_lt_kpair (a b : ZFSet.{0}) : ZFSet.rank b < ZFSet.rank (ZFSet.pair a b) :=
  (ZFSet.rank_lt_of_mem (ZFSet.mem_pair.2 (Or.inr rfl) : b ∈ ({a, b} : ZFSet.{0}))).trans
    (ZFSet.rank_lt_of_mem (show ({a, b} : ZFSet.{0}) ∈ ({{a}, {a, b}} : ZFSet.{0}) from
      ZFSet.mem_pair.2 (Or.inr rfl)))

/-- The product of two sets of rank below `ω²·n` has rank below `ω²·n`: its rank is at most `ρ + ω`, for `ρ` the
larger of the two ranks. -/
theorem rank_prod_lt {n : ℕ} {A C : ZFSet.{0}} (hA : ZFSet.rank A < stageOrd n)
    (hC : ZFSet.rank C < stageOrd n) : ZFSet.rank (ZFSet.prod A C) < stageOrd n := by
  have h : ZFSet.rank (ZFSet.prod A C) ≤ max (ZFSet.rank A) (ZFSet.rank C) + ω := by
    refine ZFSet.rank_le_iff.2 fun y hy => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.1 hy
    exact rank_kpair_lt (isSuccLimit_add_omega _)
      ((ZFSet.rank_lt_of_mem ha).trans_le ((le_max_left _ _).trans (le_add_omega _)))
      ((ZFSet.rank_lt_of_mem hb).trans_le ((le_max_right _ _).trans (le_add_omega _)))
  exact h.trans_lt (add_omega_lt_stageOrd (max_lt hA hC))

/-! ## The point `{{∅}}`, and pairs -/

/-- The point, `{{∅}}`. -/
def pt0 : ZFSet.{0} := {{∅}}

theorem mem_pt0 {z : ZFSet.{0}} : z ∈ pt0 ↔ z = {∅} := ZFSet.mem_singleton

theorem rank_pt0_lt_omega : ZFSet.rank pt0 < ω := by
  unfold pt0
  rw [ZFSet.rank_singleton, ZFSet.rank_singleton, ZFSet.rank_empty]
  have ho := Ordinal.isSuccLimit_omega0
  exact ho.succ_lt (ho.succ_lt Ordinal.omega0_pos)

theorem kpair_ne_empty (a b : ZFSet.{0}) : ZFSet.pair a b ≠ ∅ := by
  intro e
  have h : ({a} : ZFSet.{0}) ∈ ({{a}, {a, b}} : ZFSet.{0}) := ZFSet.mem_pair.2 (Or.inl rfl)
  have h' : ({a} : ZFSet.{0}) ∈ ZFSet.pair a b := h
  rw [e] at h'
  exact ZFSet.notMem_empty _ h'

theorem empty_not_mem_kpair (a b : ZFSet.{0}) : (∅ : ZFSet.{0}) ∉ ZFSet.pair a b := by
  intro h
  have h' : (∅ : ZFSet.{0}) ∈ ({{a}, {a, b}} : ZFSet.{0}) := h
  rcases ZFSet.mem_pair.1 h' with e | e
  · have ha : a ∈ ({a} : ZFSet.{0}) := ZFSet.mem_singleton.2 rfl
    rw [← e] at ha
    exact ZFSet.notMem_empty a ha
  · have ha : a ∈ ({a, b} : ZFSet.{0}) := ZFSet.mem_pair.2 (Or.inl rfl)
    rw [← e] at ha
    exact ZFSet.notMem_empty a ha

/-- A Kuratowski pair is not `{∅}`. -/
theorem kpair_ne_sing_empty (a b : ZFSet.{0}) : ZFSet.pair a b ≠ {∅} := by
  intro e
  have h : (∅ : ZFSet.{0}) ∈ ZFSet.pair a b := by
    rw [e]
    exact ZFSet.mem_singleton.2 rfl
  exact empty_not_mem_kpair a b h

/-- A Kuratowski pair is not a member of the point. -/
theorem kpair_not_mem_pt0 (a b : ZFSet.{0}) : ZFSet.pair a b ∉ pt0 := fun h =>
  kpair_ne_sing_empty a b (mem_pt0.1 h)

/-- A Kuratowski pair is not the point: `{a} ∈ {{∅}}` and `{a, b} ∈ {{∅}}` give `a = ∅ = b`, and then
the pair is `{{∅}}`; so this holds only for a pair whose components are not both empty. -/
theorem kpair_ne_pt0 {a b : ZFSet.{0}} (h : a ≠ ∅ ∨ b ≠ ∅) : ZFSet.pair a b ≠ pt0 := by
  intro e
  have h2 : ({a, b} : ZFSet.{0}) ∈ ({{a}, {a, b}} : ZFSet.{0}) := ZFSet.mem_pair.2 (Or.inr rfl)
  have h2' : ({a, b} : ZFSet.{0}) ∈ ZFSet.pair a b := h2
  rw [e] at h2'
  obtain ⟨ha, hb⟩ := ZFSet.pair_eq_singleton_iff.1 (mem_pt0.1 h2')
  rcases h with h | h
  · exact h ha
  · exact h hb

/-! ## Application -/

open Classical in
/-- Application: the unique `y` with `(a, y) ∈ f`, and the point when there is not exactly one. The
`Classical.choose` is a definite description: it is applied only where exactly one `y` exists, so nothing is
chosen. -/
def app0 (f a : ZFSet.{0}) : ZFSet.{0} :=
  if h : ∃! y, ZFSet.pair a y ∈ f then Classical.choose h.exists else pt0

theorem app0_eq {f a y : ZFSet.{0}} (hy : ZFSet.pair a y ∈ f)
    (hu : ∀ y', ZFSet.pair a y' ∈ f → y' = y) : app0 f a = y := by
  have h : ∃! y, ZFSet.pair a y ∈ f := ⟨y, hy, hu⟩
  unfold app0
  rw [dif_pos h]
  exact hu _ (Classical.choose_spec h.exists)

theorem app0_pt0 (a : ZFSet.{0}) : app0 pt0 a = pt0 := by
  unfold app0
  rw [dif_neg]
  rintro ⟨y, hy, -⟩
  exact kpair_not_mem_pt0 a y hy

/-- The value of an application has rank below any ordinal `≥ ω` above the rank of the function. -/
theorem rank_app0_lt {f a : ZFSet.{0}} {o : Ordinal.{0}} (ho : ω ≤ o) (hf : ZFSet.rank f < o) :
    ZFSet.rank (app0 f a) < o := by
  unfold app0
  split
  · next h =>
    exact (rank_snd_lt_kpair a _).trans
      ((ZFSet.rank_lt_of_mem (Classical.choose_spec h.exists)).trans hf)
  · exact rank_pt0_lt_omega.trans_le ho

end

end ZfStagesLink
