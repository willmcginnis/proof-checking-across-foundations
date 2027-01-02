/-
SPDX-License-Identifier: Apache-2.0
Changed copy, by way of zf-stages/ZfStages/Lfp.lean, of con-leche's whitepaper/Fragment/LfpSet.lean (github.com/leanprover/con-leche at 4d39834,
Apache License 2.0). Part of finite-tower 0.4.0.
-/
import FiniteTower.Model.Sets

/-!
# The least fixed point inside the set theory

The family of an inductive block is the least fixed point of its operator. A family is a function `W : ι → V` from a
Lean-level index type to sets, its fibres; an operator `Φ` says of a family `W`, an index `i` and a value `x` whether
`x` is *produced* at `i` from `W`. "In the universe" is fibrewise (`InUniv`), the order is fibrewise inclusion
(`FamLe`), and a family is **closed** when it is in the universe and holds what the operator produces from it
(`IsClosedFam`).

**The least fixed point** `lfpFamSet n Φ` is the intersection of all closed families: a predicate, by the ambient
logic's quantifier over families, turned into a set by separation from the highest universe, whose members include every
member of a member of `univ n`. Where there is no closed family it is the empty family. It lies in the universe
whether or not there is a closed family (`lfpFamSet_mem`), because it is included in any closed family. For a
monotone operator it holds only produced values (`lfpFamSet_fixed`) and supports induction (`lfpFamSet_induction`);
only the converse, that it holds every value produced from it (`lfpFamSet_closed`), needs a closed family.

The names and the order of the theorems are con-leche's (`LfpSet.lean`).
-/

namespace FiniteTower
open Fragment
open TowerLib

universe u v

variable {V : Type u} [TowerLib V] {ι : Type v}

/-! ## Families and operators -/

/-- A family of members of `univ n`. -/
def InUniv (n : Nat) (W : ι → V) : Prop := ∀ i, W i ∈ˢ (univ n : V)

/-- Fibrewise inclusion of families. -/
def FamLe (W W' : ι → V) : Prop := ∀ i, W i ⊆ˢ W' i

theorem FamLe.refl (W : ι → V) : FamLe W W := fun i => Sub.refl (W i)

theorem FamLe.trans {W W' W'' : ι → V} (h₁ : FamLe W W') (h₂ : FamLe W' W'') : FamLe W W'' :=
  fun i => (h₁ i).trans (h₂ i)

/-- A **closed family** of `Φ`: in the universe, and holding every value `Φ` produces from it. -/
def IsClosedFam (n : Nat) (Φ : (ι → V) → ι → V → Prop) (W : ι → V) : Prop :=
  InUniv n W ∧ ∀ i x, Φ W i x → x ∈ˢ W i

/-- Monotonicity of an operator on families in the universe. -/
def MonoFam (n : Nat) (Φ : (ι → V) → ι → V → Prop) : Prop :=
  ∀ W W', InUniv n W → InUniv n W' → FamLe W W' → ∀ i x, Φ W i x → Φ W' i x

/-! ## The least fixed point -/

/-- **The least fixed point of `Φ` inside the set theory**: fibrewise the intersection of the closed families when
there is one; the empty family otherwise. -/
def lfpFamSet (n : Nat) (Φ : (ι → V) → ι → V → Prop) : ι → V := fun i =>
  sep (univ (top (V := V))) fun x => (∃ L, IsClosedFam n Φ L) ∧ ∀ X, IsClosedFam n Φ X → x ∈ˢ X i

section Laws

variable {n : Nat} {Φ : (ι → V) → ι → V → Prop}

/-- The members of the least fixed point: the members of every closed family. -/
theorem mem_lfpFamSet (hbd : n ≤ top (V := V)) (h : ∃ L, IsClosedFam n Φ L) {i : ι} {x : V} :
    x ∈ˢ lfpFamSet n Φ i ↔ ∀ X, IsClosedFam n Φ X → x ∈ˢ X i := by
  unfold lfpFamSet
  rw [mem_sep]
  refine ⟨fun hx => hx.2.2, fun hx => ⟨?_, h, hx⟩⟩
  obtain ⟨L, hL⟩ := h
  have htop := univ_mono hbd (Nat.le_refl _) (hL.1 i)
  exact univ_trans (top_ne_zero (V := V)) (Nat.le_refl _) htop (hx L hL)

/-- A member of the least fixed point witnesses that there is a closed family. -/
theorem exists_closed_of_mem {i : ι} {x : V} (hx : x ∈ˢ lfpFamSet n Φ i) : ∃ L, IsClosedFam n Φ L :=
  (mem_sep.mp hx).2.1

/-- **Leastness**: the least fixed point lies below every closed family. -/
theorem lfpFamSet_least (hbd : n ≤ top (V := V)) {X : ι → V} (hX : IsClosedFam n Φ X) : FamLe (lfpFamSet n Φ) X :=
  fun _ _ hx => (mem_lfpFamSet hbd ⟨X, hX⟩).mp hx X hX

/-- **Formation, unconditional**: the fibres of the least fixed point are members of the universe. -/
theorem lfpFamSet_mem {n : Nat} (hbd : n ≤ top (V := V)) (Φ : (ι → V) → ι → V → Prop) : InUniv n (lfpFamSet n Φ) := by
  intro i
  by_cases h : ∃ L, IsClosedFam n Φ L
  · obtain ⟨L, hL⟩ := h
    exact mem_univ_of_sub hbd (hL.1 i) (lfpFamSet_least hbd hL i)
  · exact mem_univ_of_sub hbd (empty_mem_univ hbd) fun _ hx => absurd (exists_closed_of_mem hx) h

/-- **Closure**: the least fixed point holds every value produced from it. The one law that needs a closed family. -/
theorem lfpFamSet_closed (hbd : n ≤ top (V := V)) (h : ∃ L, IsClosedFam n Φ L) (hmono : MonoFam n Φ) {i : ι} {x : V}
    (hx : Φ (lfpFamSet n Φ) i x) : x ∈ˢ lfpFamSet n Φ i := by
  rw [mem_lfpFamSet hbd h]
  intro X hX
  exact hX.2 i x (hmono _ _ (lfpFamSet_mem hbd Φ) hX.1 (lfpFamSet_least hbd hX) i x hx)

/-- The least fixed point separated by a property, fibrewise. -/
def sepFam (n : Nat) (Φ : (ι → V) → ι → V → Prop) (P : ι → V → Prop) : ι → V :=
  fun i => sep (lfpFamSet n Φ i) (P i)

theorem sepFam_mem {n : Nat} (hbd : n ≤ top (V := V)) (Φ : (ι → V) → ι → V → Prop) (P : ι → V → Prop) : InUniv n (sepFam n Φ P) :=
  fun i => sep_mem_univ hbd (lfpFamSet_mem hbd Φ i)

theorem sepFam_le (n : Nat) (Φ : (ι → V) → ι → V → Prop) (P : ι → V → Prop) :
    FamLe (sepFam n Φ P) (lfpFamSet n Φ) := fun _ _ hx => (mem_sep.mp hx).1

/-- **Induction**: a property that holds of every value produced from the family's separation by it holds on the
whole family. The separation is a closed family, so the least fixed point lies below it. -/
theorem lfpFamSet_induction (hbd : n ≤ top (V := V)) (hmono : MonoFam n Φ) (P : ι → V → Prop)
    (hP : ∀ i x, Φ (sepFam n Φ P) i x → P i x) :
    ∀ i x, x ∈ˢ lfpFamSet n Φ i → P i x := by
  intro i x hx
  have h := exists_closed_of_mem hx
  have hS : IsClosedFam n Φ (sepFam n Φ P) := by
    refine ⟨sepFam_mem hbd Φ P, fun j y hy => mem_sep.mpr ⟨?_, hP j y hy⟩⟩
    exact lfpFamSet_closed hbd h hmono
      (hmono _ _ (sepFam_mem hbd Φ P) (lfpFamSet_mem hbd Φ) (sepFam_le n Φ P) j y hy)
  exact (mem_sep.mp (lfpFamSet_least hbd hS i x hx)).2

/-- **Inversion**: a member of the least fixed point is produced from it. -/
theorem lfpFamSet_fixed (hbd : n ≤ top (V := V)) (hmono : MonoFam n Φ) {i : ι} {x : V} (hx : x ∈ˢ lfpFamSet n Φ i) :
    Φ (lfpFamSet n Φ) i x :=
  lfpFamSet_induction hbd hmono (fun i x => Φ (lfpFamSet n Φ) i x)
    (fun j y hy => hmono _ _ (sepFam_mem hbd Φ _) (lfpFamSet_mem hbd Φ) (sepFam_le n Φ _) j y hy) i x hx

/-- **The fixed-point equation**, fibrewise. -/
theorem lfpFamSet_iff (hbd : n ≤ top (V := V)) (h : ∃ L, IsClosedFam n Φ L) (hmono : MonoFam n Φ) {i : ι} {x : V} :
    x ∈ˢ lfpFamSet n Φ i ↔ Φ (lfpFamSet n Φ) i x :=
  ⟨lfpFamSet_fixed hbd hmono, lfpFamSet_closed hbd h hmono⟩

end Laws

/-- **At a proposition no bound is needed**: where the operator produces the point only, the constant family `{pt}`
is closed under it. -/
theorem closedFam_zero {Φ : (ι → V) → ι → V → Prop} (h : ∀ W i x, Φ W i x → x = pt) :
    ∃ L, IsClosedFam 0 Φ L :=
  ⟨fun _ => one, fun _ => one_mem_univ_zero, fun i x hx => mem_one.mpr (h _ i x hx)⟩

end FiniteTower
