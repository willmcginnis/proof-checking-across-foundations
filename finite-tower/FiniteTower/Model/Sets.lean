/-
SPDX-License-Identifier: Apache-2.0
Adapted from con-leche's whitepaper/Fragment/Univ.lean, modified (github.com/leanprover/con-leche at 4d39834, Apache License 2.0).
Part of finite-tower 0.4.0.
-/
import FiniteTower.Model.Lib

/-!
# Inclusion and the empty set
-/

namespace FiniteTower
open Fragment
open TowerLib

universe u

variable {V : Type u} [TowerLib V]

/-! ## Inclusion, and the small sets -/

/-- Inclusion. -/
def Sub (A B : V) : Prop := ∀ x, x ∈ˢ A → x ∈ˢ B

@[inherit_doc] scoped infix:50 " ⊆ˢ " => Sub

theorem Sub.refl (A : V) : A ⊆ˢ A := fun _ h => h

theorem Sub.trans {A B C : V} (h₁ : A ⊆ˢ B) (h₂ : B ⊆ˢ C) : A ⊆ˢ C := fun x hx => h₂ x (h₁ x hx)

theorem Sub.antisymm {A B : V} (h₁ : A ⊆ˢ B) (h₂ : B ⊆ˢ A) : A = B := ext fun z => ⟨h₁ z, h₂ z⟩

theorem sep_sub {A : V} {P : V → Prop} : sep A P ⊆ˢ A := fun _ h => (mem_sep.mp h).1

/-- The empty set: the members of `{pt}` that are not. -/
def empty : V := sep one fun _ => False

theorem not_mem_empty (z : V) : ¬ z ∈ˢ (empty : V) := fun h => (mem_sep.mp h).2

theorem empty_sub (A : V) : (empty : V) ⊆ˢ A := fun z hz => absurd hz (not_mem_empty z)

/-! ## Stages -/

/-- A separation from a member of a stage is a member. -/
theorem sep_mem_univ {n : Nat} (hbd : n ≤ top (V := V)) {A : V} {P : V → Prop} (hA : A ∈ˢ univ n) : sep A P ∈ˢ (univ n : V) :=
  mem_univ_of_sub hbd hA sep_sub

theorem empty_mem_univ {n : Nat} (hbd : n ≤ top (V := V)) : (empty : V) ∈ˢ univ n :=
  univ_mono (Nat.zero_le n) hbd (mem_univ_zero.mpr fun z hz => absurd hz (not_mem_empty z))

end FiniteTower
