/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of finite-tower 0.4.0.
-/
import FiniteTower.Tower.SetLaws

/-!
# The tower has the laws of functions

The laws of `TowerLib` about graphs, function spaces and application, one theorem each. The theorem that the tower is for is
`piSet_mem_univ`: a function space is one level above its domain, and no higher than that or its fibres.
-/

namespace FiniteTower.Tower

/-- A proof applied is the proof. -/
theorem app_pt {N : Nat} (a : V N) : app pt a = pt := by
  funext y
  simp [app]

/-- A pair with a numeric tag determines both the tag and the object. -/
theorem functions_tag_eq {k i j : Nat} {x y : T k} :
    pair k (num k i) x = pair k (num k j) y ↔ i = j ∧ x = y := by
  constructor
  · intro h
    obtain ⟨hi, hx⟩ := pair_inj k h
    exact ⟨num_inj k hi, hx⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The numbers 0 and 1 are pairs with tags 0 and 1, so neither occurs in a graph. -/
theorem functions_graph_excludes {N i : Nat} {F : V N → V N} {A : V N} (hi : i = 0 ∨ i = 1) :
    ¬ (graph F A : T N → Prop) (num N i) := by
  have hp (k : Nat) : num k i = pair k (num k i) (num k 0) := by
    induction k with
    | zero => rcases hi with rfl | rfl <;> rfl
    | succ k ih => exact (congrArg (lift k) ih).trans (lift_pair k _ _)
  rw [hp N]
  rcases hi with rfl | rfl <;> simp [graph, functions_tag_eq]

/-- A graph is never the point. -/
theorem graph_ne_pt {N : Nat} {F : V N → V N} {A : V N} : graph F A ≠ pt := by
  intro h
  apply functions_graph_excludes (F := F) (A := A) (i := 1) (Or.inr rfl)
  rw [h]
  exact (num_succ_apply N 2 _).mpr ⟨1, rfl, rfl⟩

/-- No graph is a member of the point. -/
theorem graph_not_mem_pt {N : Nat} {F : V N → V N} {A : V N} : ¬ Mem (graph F A) pt := by
  intro h
  apply functions_graph_excludes (F := F) (A := A) (i := 0) (Or.inl rfl)
  rw [mem_pt.mp h]
  exact (num_succ_apply N 1 _).mpr ⟨0, rfl, rfl⟩

/-- β, for every function and every set. -/
theorem app_graph {N : Nat} {F : V N → V N} {A a : V N} (ha : Mem a A) : app (graph F A) a = F a := by
  obtain ⟨x, hx, rfl⟩ := ha
  funext y
  apply propext
  constructor
  · rintro (⟨he, _⟩ | ⟨_, u, hu, hg⟩)
    · exact (graph_ne_pt he).elim
    cases lift_inj N hu
    rcases hg with ⟨v, _, hmark | ⟨w, hw, hval⟩⟩
    · exact absurd (functions_tag_eq.mp hmark).1 (by decide)
    · obtain ⟨rfl, rfl⟩ := pair_inj N (functions_tag_eq.mp hval).2
      exact hw
  · intro hy
    exact Or.inr ⟨graph_ne_pt, x, rfl, x, hx, Or.inr ⟨y, hy, rfl⟩⟩

/-- A graph depends only on the values on the domain. -/
theorem graph_congr {N : Nat} {F F' : V N → V N} {A : V N} (h : ∀ x, Mem x A → F x = F' x) : graph F A = graph F' A := by
  funext z
  apply propext
  unfold graph
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  rw [h (lift N x) (mem_lift.mpr hx)]

/-- A function space depends only on the fibres over the domain. -/
theorem piSet_congr {N : Nat} {A : V N} {B B' : V N → V N} (h : ∀ x, Mem x A → B x = B' x) : piSet A B = piSet A B' := by
  funext f
  apply propext
  unfold piSet
  apply exists_congr
  intro F
  apply and_congr_right
  intro _
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  rw [h x hx]

/-- A graph determines its domain. -/
theorem graph_dom_unique {N : Nat} {F F' : V N → V N} {A A' : V N} (h : graph F A = graph F' A') : A = A' := by
  funext x
  have mark (G : V N → V N) (D : V N) :
      (graph G D : T N → Prop) (pair N (num N 2) x) = (D : T N → Prop) x := by
    simp [graph, functions_tag_eq]
    constructor
    · rintro ⟨_, hx, rfl⟩
      exact hx
    · exact fun hx => ⟨x, hx, rfl⟩
  rw [← mark F A, h, mark]

/-- A singleton at level zero is the constant image of the number 1. -/
theorem functions_low_singleton {N : Nat} {z : T N} (hz : Low N 0 z) :
    Low (N + 1) 0 (fun y => y = z) := by
  have he : (fun y : T N => y = z) =
      (fun y => ∃ x : T N, (num (N + 1) 1 : T N → Prop) x ∧ y = z) := by
    funext y
    apply propext
    exact ⟨fun h => ⟨_, (num_succ_apply N 1 _).mpr ⟨0, rfl, rfl⟩, h⟩,
      fun ⟨_, _, h⟩ => h⟩
  rw [he]
  exact low_image (low_num (N + 1) 0 1) (fun _ => z) (fun _ _ => hz)

/-- A graph over a type of level `m`, with values from level `j`, comes from level `j` when `m ≤ j`. At `m = j = 0` the domain is a
proposition and the graph is a finite set of numbers. -/
theorem low_graph {N m j : Nat} {F : V N → V N} {A : V N} (hm : m ≤ j) (hj : j ≤ N) (hA : Mem A (univ m))
    (hF : ∀ x, Mem x A → Low (N + 1) j (F x)) : Low (N + 1) j (graph F A) := by
  cases j with
  | zero =>
    have hdom (x : T N) (hx : (A : T N → Prop) x) : x = num N 2 := by
      have hzero := univ_mono hm hj hA
      exact lift_inj N (mem_univ_zero.mp hzero _ (mem_lift.mpr hx))
    by_cases hp : (A : T N → Prop) (num N 2)
    · have he : graph F A = fun z : T N =>
          z = pair N (num N 2) (num N 2) ∨
          ∃ y : T N, (F pt : T N → Prop) y ∧ z = pair N (num N 3) (pair N (num N 2) y) := by
        funext z
        apply propext
        constructor
        · rintro ⟨x, hx, hz⟩
          cases hdom x hx
          exact hz
        · exact fun hz => ⟨_, hp, hz⟩
      rw [he]
      apply low_union
      · exact functions_low_singleton (low_pair (low_num N 0 2) (low_num N 0 2))
      · have hf := hF pt (mem_lift.mpr hp)
        exact low_image hf (fun y => pair N (num N 3) (pair N (num N 2) y))
          (fun _ hy => low_pair (low_num N 0 3) (low_pair (low_num N 0 2) (low_mem hf hy)))
    · have he : graph F A = zero (N + 1) := by
        funext z
        apply propext
        constructor
        · rintro ⟨x, hx, _⟩
          exact hp (hdom x hx ▸ hx)
        · exact False.elim
      rw [he, ← num_zero]
      exact low_num _ _ _
  | succ j =>
    have hdom := (mem_univ_succ_iff hj).mp (univ_mono hm hj hA)
    rintro z ⟨x, hx, hz⟩
    have ha : Mem (lift N x) A := mem_lift.mpr hx
    have hlow := (low_lift N j x).mp (hdom _ ha)
    rcases hz with rfl | ⟨y, hy, rfl⟩
    · exact low_pair (low_num N j 2) hlow
    · exact low_pair (low_num N j 3) (low_pair hlow (hF _ ha y hy))

/-- Introduction. -/
theorem graph_mem_piSet {N : Nat} {A : V N} {F B : V N → V N} (hA : Mem A (univ N))
    (hF : ∀ x, Mem x A → Mem (F x) (B x)) : Mem (graph F A) (piSet A B) := by
  have hv (x : V N) (hx : Mem x A) : Low (N + 1) N (F x) := by
    obtain ⟨y, _, he⟩ := hF x hx
    rw [he]
    exact (low_lift N N y).mpr (low_of_le (Nat.le_refl N) y)
  have hg := low_graph (Nat.le_refl N) (Nat.le_refl N) hA hv
  obtain ⟨f, hf⟩ := exists_of_low (Nat.le_refl N) hg
  exact ⟨f, ⟨F, hf.symm, hF⟩, hf⟩

/-- Every member of a function space is a graph whose values lie in the specified fibres. -/
theorem functions_mem_piSet {N : Nat} {A f : V N} {B : V N → V N} (hf : Mem f (piSet A B)) :
    ∃ F : V N → V N, f = graph F A ∧ ∀ x, Mem x A → Mem (F x) (B x) := by
  obtain ⟨g, ⟨F, hg, hF⟩, rfl⟩ := hf
  exact ⟨F, hg, hF⟩

/-- Elimination. -/
theorem app_mem_piSet {N : Nat} {A f a : V N} {B : V N → V N} (hf : Mem f (piSet A B)) (ha : Mem a A) :
    Mem (app f a) (B a) := by
  obtain ⟨F, rfl, hF⟩ := functions_mem_piSet hf
  rw [app_graph ha]
  exact hF a ha

/-- η. -/
theorem graph_app_eq {N : Nat} {A f : V N} {B : V N → V N} (hf : Mem f (piSet A B)) : graph (fun x => app f x) A = f := by
  obtain ⟨F, rfl, _⟩ := functions_mem_piSet hf
  exact graph_congr fun _ hx => app_graph hx

/-- **A function space is one level above its domain**, and at least at the level of its fibres. -/
theorem piSet_mem_univ {N m n : Nat} {A : V N} {B : V N → V N} (hmn : m < n) (hn : n ≤ N) (hA : Mem A (univ m))
    (hB : ∀ x, Mem x A → Mem (B x) (univ n)) : Mem (piSet A B) (univ n) := by
  cases n with
  | zero => exact absurd hmn (Nat.not_lt_zero _)
  | succ n =>
    apply (mem_univ_succ_iff hn).mpr
    intro f hf
    obtain ⟨F, rfl, hF⟩ := functions_mem_piSet hf
    apply low_graph (Nat.le_of_lt_succ hmn) (Nat.le_of_succ_le hn) hA
    intro x hx
    exact (mem_univ_succ_iff hn).mp (hB x hx) _ (hF x hx)

end FiniteTower.Tower
