/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of finite-tower 0.4.0.
-/
import FiniteTower.Laws

/-!
# The rule for function spaces cannot be made more generous

con-leche's universes hold the function space over any of their members (`Fragment.SetLib.piSet_mem_univ`, at `m = n`). From the
laws of a tower it follows that no positive level does: Cantor's diagonal, with truth values for the values. So the law
`m < n` of `Laws.lean` is the best there is, and a structure with these laws is no model of con-leche's.
-/

universe u

namespace FiniteTower
open TowerLib TowerIndLib

/-- **Functions from a type of level `n` to the truth values need not stay in level `n`**, at any positive level. -/
theorem piSet_not_closed {V : Type u} [TowerIndLib V] {n : Nat} (h0 : n ≠ 0) (hn : n ≤ top (V := V)) :
    ∃ A : V, Mem A (univ n) ∧ ¬ Mem (piSet A fun _ => univ 0) (univ n) := by
  classical
  obtain ⟨Y, hY, hsub, _⟩ := carrier (V := V) h0 hn
  refine ⟨Y, hY, ?_⟩
  intro hP
  let empty : V := sep one (fun _ => False)
  have hne : empty ≠ one := by
    intro he
    have hp : Mem pt empty := he.symm ▸ (mem_one.mpr rfl : Mem (pt : V) one)
    exact (mem_sep.mp hp).2
  have hEmpty : Mem empty (univ 0) :=
    mem_univ_zero.mpr fun _ hz => mem_one.mp (mem_sep.mp hz).1
  have hOne : Mem (one : V) (univ 0) :=
    mem_univ_zero.mpr fun _ hz => mem_one.mp hz
  let F : V → V := fun x => if app x x = one then empty else one
  let g := graph F Y
  have hg : Mem g Y := by
    apply hsub _ hP
    apply graph_mem_piSet (univ_mono hn (Nat.le_refl _) hY)
    intro x _
    unfold F
    split
    · exact hEmpty
    · exact hOne
  have hd : app g g = F g := app_graph (F := F) hg
  unfold F at hd
  by_cases he : app g g = one
  · rw [ite_eq_left he] at hd
    exact hne (hd.symm.trans he)
  · rw [ite_eq_right he] at hd
    exact he hd

end FiniteTower
