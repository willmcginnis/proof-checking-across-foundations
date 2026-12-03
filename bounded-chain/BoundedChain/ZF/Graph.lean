/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-chain.

-/
import BoundedChain.ZF.PiSet

/-!
# Functions as graphs in `ZFSet`: application and the function-space laws

`graphS F A` (the set of Kuratowski pairs `(a, F a)`, `a ∈ A`) and `piSetS A B` (the functional,
total relations from `A` with values in `B`) come from `ZF/PiSet.lean`. Here:

* `appS f a`: the unique `y` with `(a, y) ∈ f` when there is one (chosen), else the point `pt3`;
* the function-space laws of con-leche's `SetLib` for `graphS`, `piSetS`, `appS`, `pt3`
  (`appS_pt3`, `appS_graphS`, `graphS_ne_pt3`, `graphS_congr`, `piSetS_congr`,
  `graphS_mem_piSetS`, `appS_mem_piSetS`, `graphS_appS_eq`, `graphS_dom_unique`,
  `pt3_subsingleton`, `graphS_not_mem_pt3`);
* the numerals: `vnat_inj`, and `mem_vomega_iff` (membership in `ω` in the class's form);
* the class's forms of `mem_power` and `mem_image` (`mem_powerset_iff`, `mem_imageS`).

The key fact behind the point's laws: no member of `pt3 = {{∅}}` is a Kuratowski pair, and no
graph equals `{∅}`, since `∅` is never a pair (`{a}` is a member of `(a, b)`) and no pair has
`∅` as a member.
-/

namespace Route3

open ZFSet

universe w

/-! ## Application -/

open Classical in
/-- Application: the `y` with `(a, y) ∈ f` (chosen; unique on a graph or a member of a function
space), and the point when there is none. -/
noncomputable def appS (f a : ZFSet.{w}) : ZFSet.{w} :=
  if h : ∃ y, ZFSet.pair a y ∈ f then Classical.choose h else pt3

theorem appS_eq {f a y : ZFSet.{w}} (hy : ZFSet.pair a y ∈ f)
    (hu : ∀ y', ZFSet.pair a y' ∈ f → y' = y) : appS f a = y := by
  unfold appS
  split
  · next h => exact hu _ (Classical.choose_spec h)
  · next h => exact absurd ⟨y, hy⟩ h

theorem appS_of_not {f a : ZFSet.{w}} (h : ¬ ∃ y, ZFSet.pair a y ∈ f) : appS f a = pt3 := by
  unfold appS
  split
  · next h' => exact absurd h' h
  · rfl

/-! ## Pairs, the empty set and the point -/

theorem sing_mem_kpair (a b : ZFSet.{w}) : ({a} : ZFSet.{w}) ∈ ZFSet.pair a b :=
  show ({a} : ZFSet.{w}) ∈ ({{a}, {a, b}} : ZFSet.{w}) from ZFSet.mem_pair.2 (Or.inl rfl)

theorem kpair_ne_empty (a b : ZFSet.{w}) : ZFSet.pair a b ≠ ∅ := by
  intro e
  have h := sing_mem_kpair a b
  rw [e] at h
  exact ZFSet.notMem_empty _ h

theorem empty_not_mem_kpair (a b : ZFSet.{w}) : (∅ : ZFSet.{w}) ∉ ZFSet.pair a b := by
  intro h
  have h' : (∅ : ZFSet.{w}) ∈ ({{a}, {a, b}} : ZFSet.{w}) := h
  rcases ZFSet.mem_pair.1 h' with e | e
  · have ha : a ∈ ({a} : ZFSet.{w}) := ZFSet.mem_singleton.2 rfl
    rw [← e] at ha
    exact ZFSet.notMem_empty a ha
  · have ha : a ∈ ({a, b} : ZFSet.{w}) := ZFSet.mem_pair.2 (Or.inl rfl)
    rw [← e] at ha
    exact ZFSet.notMem_empty a ha

theorem mem_pt3 {z : ZFSet.{w}} : z ∈ (pt3 : ZFSet.{w}) ↔ z = {∅} :=
  ZFSet.mem_singleton

/-- No member of the point is a Kuratowski pair. -/
theorem kpair_not_mem_pt3 (a y : ZFSet.{w}) : ZFSet.pair a y ∉ (pt3 : ZFSet.{w}) := by
  intro h
  have e : ZFSet.pair a y = {∅} := mem_pt3.1 h
  have h0 : (∅ : ZFSet.{w}) ∈ ZFSet.pair a y := by
    rw [e]
    exact ZFSet.mem_singleton.2 rfl
  exact empty_not_mem_kpair a y h0

/-! ## Graphs -/

theorem mem_graphS {F : ZFSet.{w} → ZFSet.{w}} {A p : ZFSet.{w}} :
    p ∈ graphS F A ↔ ∃ a ∈ A, p = ZFSet.pair a (F a) := by
  unfold graphS
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨⟨a, ha⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

theorem kpair_mem_graphS {F : ZFSet.{w} → ZFSet.{w}} {A a y : ZFSet.{w}} :
    ZFSet.pair a y ∈ graphS F A ↔ a ∈ A ∧ y = F a := by
  rw [mem_graphS]
  constructor
  · rintro ⟨b, hb, e⟩
    obtain ⟨e1, e2⟩ := ZFSet.pair_inj.1 e
    subst e1
    exact ⟨hb, e2⟩
  · rintro ⟨ha, rfl⟩
    exact ⟨a, ha, rfl⟩

/-! ## The function-space laws -/

/-- `SetLib.app_pt`. -/
theorem appS_pt3 (a : ZFSet.{w}) : appS (pt3 : ZFSet.{w}) a = pt3 :=
  appS_of_not fun ⟨y, hy⟩ => kpair_not_mem_pt3 a y hy

/-- `SetLib.app_graph`. -/
theorem appS_graphS {F : ZFSet.{w} → ZFSet.{w}} {A a : ZFSet.{w}} (ha : a ∈ A) :
    appS (graphS F A) a = F a :=
  appS_eq (kpair_mem_graphS.2 ⟨ha, rfl⟩) fun _ h => (kpair_mem_graphS.1 h).2

/-- `SetLib.graph_ne_pt`. -/
theorem graphS_ne_pt3 {F : ZFSet.{w} → ZFSet.{w}} {A : ZFSet.{w}} : graphS F A ≠ pt3 := by
  intro e
  have h : ({∅} : ZFSet.{w}) ∈ graphS F A := by
    rw [e]
    exact mem_pt3.2 rfl
  obtain ⟨a, -, ha⟩ := mem_graphS.1 h
  have h0 : (∅ : ZFSet.{w}) ∈ ZFSet.pair a (F a) := by
    rw [← ha]
    exact ZFSet.mem_singleton.2 rfl
  exact empty_not_mem_kpair a (F a) h0

/-- `SetLib.graph_congr`. -/
theorem graphS_congr {F F' : ZFSet.{w} → ZFSet.{w}} {A : ZFSet.{w}}
    (h : ∀ x, x ∈ A → F x = F' x) : graphS F A = graphS F' A := by
  ext p
  rw [mem_graphS, mem_graphS]
  constructor
  · rintro ⟨a, ha, e⟩
    exact ⟨a, ha, by rw [e, h a ha]⟩
  · rintro ⟨a, ha, e⟩
    exact ⟨a, ha, by rw [e, h a ha]⟩

theorem kpair_mem_kprod {A C x y : ZFSet.{w}} (hx : x ∈ A) (hy : y ∈ C) :
    ZFSet.pair x y ∈ kprod A C := by
  unfold kprod
  rw [ZFSet.mem_sUnion]
  exact ⟨ZFSet.range (fun c : C => ZFSet.pair x c.1), ZFSet.mem_range.2 ⟨⟨x, hx⟩, rfl⟩,
    ZFSet.mem_range.2 ⟨⟨y, hy⟩, rfl⟩⟩

/-- The members of a function space: the functional, total relations from `A` into the
fibres `B`. -/
theorem mem_piSetS {A f : ZFSet.{w}} {B : ZFSet.{w} → ZFSet.{w}} :
    f ∈ piSetS A B ↔ (∀ p ∈ f, ∃ x ∈ A, ∃ y ∈ B x, p = ZFSet.pair x y) ∧
      ∀ x ∈ A, ∃ y ∈ B x, ZFSet.pair x y ∈ f ∧ ∀ y', ZFSet.pair x y' ∈ f → y' = y := by
  unfold piSetS
  rw [ZFSet.mem_sep]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  refine ZFSet.mem_powerset.2 (ZFSet.subset_def.2 ?_)
  intro p hp
  obtain ⟨x, hx, y, hy, rfl⟩ := h.1 p hp
  exact kpair_mem_kprod hx (ZFSet.mem_sUnion.2 ⟨B x, ZFSet.mem_range.2 ⟨⟨x, hx⟩, rfl⟩, hy⟩)

/-- `SetLib.piSet_congr`. -/
theorem piSetS_congr {A : ZFSet.{w}} {B B' : ZFSet.{w} → ZFSet.{w}}
    (h : ∀ x, x ∈ A → B x = B' x) : piSetS A B = piSetS A B' := by
  ext f
  rw [mem_piSetS, mem_piSetS]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun p hp => ?_, fun x hx => ?_⟩
    · obtain ⟨x, hx, y, hy, e⟩ := h1 p hp
      exact ⟨x, hx, y, by rw [← h x hx]; exact hy, e⟩
    · obtain ⟨y, hy, hm, hu⟩ := h2 x hx
      exact ⟨y, by rw [← h x hx]; exact hy, hm, hu⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun p hp => ?_, fun x hx => ?_⟩
    · obtain ⟨x, hx, y, hy, e⟩ := h1 p hp
      exact ⟨x, hx, y, by rw [h x hx]; exact hy, e⟩
    · obtain ⟨y, hy, hm, hu⟩ := h2 x hx
      exact ⟨y, by rw [h x hx]; exact hy, hm, hu⟩

/-- `SetLib.graph_mem_piSet`. -/
theorem graphS_mem_piSetS {A : ZFSet.{w}} {F B : ZFSet.{w} → ZFSet.{w}}
    (h : ∀ x, x ∈ A → F x ∈ B x) : graphS F A ∈ piSetS A B := by
  rw [mem_piSetS]
  refine ⟨fun p hp => ?_, fun x hx =>
    ⟨F x, h x hx, kpair_mem_graphS.2 ⟨hx, rfl⟩, fun _ hy' => (kpair_mem_graphS.1 hy').2⟩⟩
  obtain ⟨a, ha, rfl⟩ := mem_graphS.1 hp
  exact ⟨a, ha, F a, h a ha, rfl⟩

/-- `SetLib.app_mem_piSet`. -/
theorem appS_mem_piSetS {A f a : ZFSet.{w}} {B : ZFSet.{w} → ZFSet.{w}} (hf : f ∈ piSetS A B)
    (ha : a ∈ A) : appS f a ∈ B a := by
  obtain ⟨y, hy, hm, hu⟩ := (mem_piSetS.1 hf).2 a ha
  rw [appS_eq hm hu]
  exact hy

/-- `SetLib.graph_app_eq`. -/
theorem graphS_appS_eq {A f : ZFSet.{w}} {B : ZFSet.{w} → ZFSet.{w}} (hf : f ∈ piSetS A B) :
    graphS (fun x => appS f x) A = f := by
  have hf' := mem_piSetS.1 hf
  ext p
  rw [mem_graphS]
  constructor
  · rintro ⟨a, ha, rfl⟩
    show ZFSet.pair a (appS f a) ∈ f
    obtain ⟨y, -, hm, hu⟩ := hf'.2 a ha
    rw [appS_eq hm hu]
    exact hm
  · intro hp
    obtain ⟨x, hx, y, -, rfl⟩ := hf'.1 p hp
    obtain ⟨y0, -, hm0, hu0⟩ := hf'.2 x hx
    refine ⟨x, hx, ?_⟩
    show ZFSet.pair x y = ZFSet.pair x (appS f x)
    rw [appS_eq hm0 hu0, hu0 y hp]

/-- `SetLib.graph_dom_unique`. -/
theorem graphS_dom_unique {F F' : ZFSet.{w} → ZFSet.{w}} {A A' : ZFSet.{w}}
    (h : graphS F A = graphS F' A') : A = A' := by
  ext x
  constructor
  · intro hx
    have hm : ZFSet.pair x (F x) ∈ graphS F' A' := by
      rw [← h]
      exact kpair_mem_graphS.2 ⟨hx, rfl⟩
    exact (kpair_mem_graphS.1 hm).1
  · intro hx
    have hm : ZFSet.pair x (F' x) ∈ graphS F A := by
      rw [h]
      exact kpair_mem_graphS.2 ⟨hx, rfl⟩
    exact (kpair_mem_graphS.1 hm).1

/-- `SetLib.pt_subsingleton`. -/
theorem pt3_subsingleton {x y : ZFSet.{w}} (hx : x ∈ (pt3 : ZFSet.{w}))
    (hy : y ∈ (pt3 : ZFSet.{w})) : x = y :=
  (mem_pt3.1 hx).trans (mem_pt3.1 hy).symm

/-- `SetLib.graph_not_mem_pt`. -/
theorem graphS_not_mem_pt3 {F : ZFSet.{w} → ZFSet.{w}} {A : ZFSet.{w}} :
    graphS F A ∉ (pt3 : ZFSet.{w}) := by
  intro h
  have e : graphS F A = {∅} := mem_pt3.1 h
  have h0 : (∅ : ZFSet.{w}) ∈ graphS F A := by
    rw [e]
    exact ZFSet.mem_singleton.2 rfl
  obtain ⟨a, -, ha⟩ := mem_graphS.1 h0
  exact kpair_ne_empty a (F a) ha.symm

/-! ## The class's forms of power set, image, numerals and ω -/

/-- `UnivLib.mem_power`, in the class's form. -/
theorem mem_powerset_iff {x z : ZFSet.{w}} : z ∈ ZFSet.powerset x ↔ ∀ y, y ∈ z → y ∈ x := by
  constructor
  · intro h y hy
    exact ZFSet.subset_def.1 (ZFSet.mem_powerset.1 h) hy
  · intro h
    refine ZFSet.mem_powerset.2 (ZFSet.subset_def.2 ?_)
    intro y hy
    exact h y hy

/-- `UnivLib.mem_image`, for the image as the range over the members (as `IsStage.image`
states it). -/
theorem mem_imageS {f : ZFSet.{w} → ZFSet.{w}} {A z : ZFSet.{w}} :
    z ∈ ZFSet.range (fun y : A => f y.1) ↔ ∃ x, x ∈ A ∧ z = f x := by
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨⟨x, hx⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩

theorem vnat_mem_vnat {m n : ℕ} (h : m < n) : vnat.{w} m ∈ vnat.{w} n := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero m)
  | succ n ih =>
    rw [vnat_succ]
    by_cases hmn : m < n
    · exact ZFSet.mem_insert_of_mem _ (ih hmn)
    · have e : m = n := by omega
      rw [e]
      exact ZFSet.mem_insert _ _

/-- `UnivLib.nat_inj`. -/
theorem vnat_inj {k l : ℕ} (h : vnat.{w} k = vnat.{w} l) : k = l := by
  rcases Nat.lt_trichotomy k l with hk | hk | hk
  · have hm := vnat_mem_vnat.{w} hk
    rw [h] at hm
    exact absurd hm (ZFSet.mem_irrefl _)
  · exact hk
  · have hm := vnat_mem_vnat.{w} hk
    rw [h] at hm
    exact absurd hm (ZFSet.mem_irrefl _)

/-- `UnivLib.mem_omega`, in the class's form. -/
theorem mem_vomega_iff {z : ZFSet.{w}} : z ∈ vomega.{w} ↔ ∃ k, z = vnat.{w} k := by
  rw [mem_vomega]
  constructor
  · rintro ⟨k, e⟩
    exact ⟨k, e.symm⟩
  · rintro ⟨k, e⟩
    exact ⟨k, e.symm⟩

end Route3
