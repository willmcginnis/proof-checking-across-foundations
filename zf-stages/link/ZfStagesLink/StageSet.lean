/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of zf-stages-link 0.1.0.

-/
import ZfStages.Stages
import ZfStagesLink.StageSetBase

/-!
# The intended structure of the interface: the members of `V_(ω³)`

`StageSet` is the type of the members of the set `V_(ω³)` of Mathlib's `ZFSet.{0}` (`ZFSet.vonNeumann`), and
`instSetLib : ZfStages.SetLib StageSet`, `instIndLib : ZfStages.IndLib StageSet` are the structure described in the
header of `ZfStages/Stages.lean`, every law proved:

* `Mem` is `∈`; `pt = {{∅}}`; `one = {pt}`; `univ 0 = 𝒫 {pt}`; `univ n = V_(ω²·n)` for `n ≥ 1`;
* `graph F A = {(a, F a) | a ∈ A}` when the values lie in one stage, else the graph of the constant `pt`;
* `piSet A B` = the graphs over `A` with values in the fibres when the fibres lie in one stage, else the graphs over
  `A` with values in `{pt}`;
* `app f a` = the unique `y` with `(a, y) ∈ f`, and `pt` when there is not exactly one;
* `tuple [x₁, …, xₖ] = (x₁, (x₂, … (xₖ, ∅)))`; `tag i x = (i + 1, x)` with the von Neumann numeral `i + 1`. (`i + 1`
  and not `i`, because the Kuratowski pair `(∅, ∅)` IS the point `{{∅}}`, so `(0, ∅)` would break `tag_ne_pt`.)

**What this does and does not show.** This instance is built in Lean's `ZFSet`, with Lean as the metatheory. That ZF
without choice proves the laws of `V_(ω³)` is a separate argument on paper, given law by law in `ZfStages/Stages.lean`
and in docs/zf-laws.md; this instance does not prove it. What it shows is that the laws hold together, of the structure
intended.

No inaccessible cardinal, no Grothendieck universe, no second Lean universe. Every set is cut out by separation of a
power set, a product or a stage; `ZFSet.range` (replacement in `ZFSet`) is not used here, beyond what Mathlib's own `V_`
and ordinals are built with. Lean's classical logic is used as
the metatheory (`by_cases` on "the values lie in one stage"); the one `Classical.choose` (`app0`) is a definite
description, applied only where exactly one value exists.
-/

namespace ZfStagesLink

open Order
open scoped Ordinal ZFSet

noncomputable section

/-- **The structure**: the members of `V_(ω³)`. -/
def StageSet : Type 1 := {x : ZFSet.{0} // x ∈ V_ topOrd}

namespace StageSet

/-- The rank of a member of the structure. -/
def rk (x : StageSet) : Ordinal.{0} := ZFSet.rank x.1

theorem rk_lt (x : StageSet) : x.rk < topOrd := ZFSet.mem_vonNeumann.1 x.2

/-- A set of rank below `ω³`, as a member of the structure. -/
def ofRank (x : ZFSet.{0}) (h : ZFSet.rank x < topOrd) : StageSet := ⟨x, ZFSet.mem_vonNeumann.2 h⟩

theorem ext' {x y : StageSet} (h : x.1 = y.1) : x = y := Subtype.ext h

/-- `V_(ω³)` is transitive. -/
def ofMem (A : StageSet) {x : ZFSet.{0}} (h : x ∈ A.1) : StageSet :=
  ofRank x ((ZFSet.rank_lt_of_mem h).trans A.rk_lt)

/-! ## The basic sets -/

/-- The point `{{∅}}`. -/
def ptS : StageSet := ofRank pt0 (rank_pt0_lt_omega.trans_le omega_le_topOrd)

theorem rank_sing_lt {x : ZFSet.{0}} {o : Ordinal.{0}} (ho : IsSuccLimit o) (h : ZFSet.rank x < o) :
    ZFSet.rank ({x} : ZFSet.{0}) < o := by
  rw [ZFSet.rank_singleton]
  exact ho.succ_lt h

/-- The singleton. -/
def singS (x : StageSet) : StageSet := ofRank {x.1} (rank_sing_lt isSuccLimit_topOrd x.rk_lt)

theorem mem_singS {x z : StageSet} : z.1 ∈ (singS x).1 ↔ z = x := by
  constructor
  · intro h
    exact ext' (ZFSet.mem_singleton.1 h)
  · rintro rfl
    exact ZFSet.mem_singleton.2 rfl

/-- The ordered pair of Kuratowski. -/
def pairS (a b : StageSet) : StageSet :=
  ofRank (ZFSet.pair a.1 b.1) (rank_kpair_lt isSuccLimit_topOrd a.rk_lt b.rk_lt)

theorem rank_univ0_lt_omega : ZFSet.rank (ZFSet.powerset ({pt0} : ZFSet.{0})) < ω := by
  rw [ZFSet.rank_powerset]
  exact Ordinal.isSuccLimit_omega0.succ_lt (rank_sing_lt Ordinal.isSuccLimit_omega0 rank_pt0_lt_omega)

/-- The stage `V_(ω²·n)`, a member of `V_(ω³)`. -/
def stage (n : ℕ) : StageSet :=
  ofRank (V_ (stageOrd n)) (by rw [ZFSet.rank_vonNeumann]; exact stageOrd_lt_topOrd n)

/-- The universes: `𝒫 {pt}`, then the stages `V_(ω²·n)`. -/
def univS : ℕ → StageSet
  | 0 => ofRank (ZFSet.powerset {pt0}) (rank_univ0_lt_omega.trans_le omega_le_topOrd)
  | n + 1 => stage (n + 1)

theorem univS_of_ne {n : ℕ} (hn : n ≠ 0) : univS n = stage n := by
  cases n with
  | zero => exact absurd rfl hn
  | succ n => rfl

theorem mem_univS {n : ℕ} (hn : n ≠ 0) {x : ZFSet.{0}} : x ∈ (univS n).1 ↔ ZFSet.rank x < stageOrd n := by
  rw [univS_of_ne hn]
  exact ZFSet.mem_vonNeumann

theorem mem_univS_zero {x : ZFSet.{0}} : x ∈ (univS 0).1 ↔ ∀ z, z ∈ x → z = pt0 := by
  constructor
  · intro h z hz
    exact ZFSet.mem_singleton.1 (ZFSet.mem_powerset.1 h hz)
  · intro h
    exact ZFSet.mem_powerset.2 fun z hz => ZFSet.mem_singleton.2 (h z hz)

/-- A member of `univ m` has rank below `ω²·n`, for `m ≤ n` and `n ≠ 0`. -/
theorem rank_lt_of_mem_univS {m n : ℕ} (hn : n ≠ 0) (hmn : m ≤ n) {x : ZFSet.{0}}
    (h : x ∈ (univS m).1) : ZFSet.rank x < stageOrd n := by
  by_cases hm : m = 0
  · subst hm
    exact ((ZFSet.rank_lt_of_mem h).trans rank_univ0_lt_omega).trans_le (omega_le_stageOrd hn)
  · exact ((mem_univS hm).1 h).trans_le (stageOrd_le hmn)

theorem univS_mono {m n : ℕ} (hmn : m ≤ n) {x : ZFSet.{0}} (h : x ∈ (univS m).1) : x ∈ (univS n).1 := by
  by_cases hn : n = 0
  · subst hn
    obtain rfl := Nat.le_zero.1 hmn
    exact h
  · exact (mem_univS hn).2 (rank_lt_of_mem_univS hn hmn h)

theorem univS_mem_succ (n : ℕ) : (univS n).1 ∈ (univS (n + 1)).1 := by
  refine (mem_univS n.succ_ne_zero).2 ?_
  by_cases hn : n = 0
  · subst hn
    exact rank_univ0_lt_omega.trans_le (omega_le_stageOrd (Nat.succ_ne_zero 0))
  · rw [univS_of_ne hn]
    show ZFSet.rank (V_ (stageOrd n)) < _
    rw [ZFSet.rank_vonNeumann]
    exact stageOrd_lt n.lt_succ_self

theorem exists_stage (x : StageSet) : ∃ n, n ≠ 0 ∧ x.rk < stageOrd n := by
  obtain ⟨n, hn⟩ := lt_topOrd_iff.1 x.rk_lt
  exact ⟨n, ne_zero_of_lt_stageOrd hn, hn⟩

/-- Inclusion in the structure's own terms is inclusion. -/
theorem forall_mem_of {A B : StageSet} (h : ∀ z : StageSet, z.1 ∈ B.1 → z.1 ∈ A.1) :
    ∀ z, z ∈ B.1 → z ∈ A.1 := fun _ hz => h (ofMem B hz) hz

theorem ext_mem {x y : StageSet} (h : ∀ z : StageSet, z.1 ∈ x.1 ↔ z.1 ∈ y.1) : x = y :=
  ext' (ZFSet.ext fun _ => ⟨fun hz => (h (ofMem x hz)).1 hz, fun hz => (h (ofMem y hz)).2 hz⟩)

/-- Separation by a predicate on the structure. -/
def sepS (A : StageSet) (P : StageSet → Prop) : StageSet :=
  ofRank (ZFSet.sep (fun z => ∃ h : z ∈ V_ topOrd, P ⟨z, h⟩) A.1)
    ((rank_le_of_forall_mem fun _ hz => (ZFSet.mem_sep.1 hz).1).trans_lt A.rk_lt)

theorem mem_sepS {A : StageSet} {P : StageSet → Prop} {z : StageSet} :
    z.1 ∈ (sepS A P).1 ↔ z.1 ∈ A.1 ∧ P z := by
  show z.1 ∈ ZFSet.sep (fun z => ∃ h : z ∈ V_ topOrd, P ⟨z, h⟩) A.1 ↔ _
  rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨h, _, hP⟩
    exact ⟨h, hP⟩
  · rintro ⟨h, hP⟩
    exact ⟨h, z.2, hP⟩

/-! ## "In one stage", and the junk values -/

/-- The values of `F` on `A` lie in one stage. -/
def Bdd (F : StageSet → StageSet) (A : StageSet) : Prop :=
  ∃ n, ∀ x : StageSet, x.1 ∈ A.1 → (F x).1 ∈ (univS n).1

theorem Bdd.congr {F F' : StageSet → StageSet} {A : StageSet} (h : ∀ x : StageSet, x.1 ∈ A.1 → F x = F' x)
    (hF : Bdd F A) : Bdd F' A := by
  obtain ⟨n, hn⟩ := hF
  exact ⟨n, fun x hx => by rw [← h x hx]; exact hn x hx⟩

theorem bdd_const (c A : StageSet) : Bdd (fun _ => c) A := by
  obtain ⟨n, hn, h⟩ := exists_stage c
  exact ⟨n, fun _ _ => (mem_univS hn).2 h⟩

/-- One stage for the domain and the values of a bounded function, and for the members of its values. -/
theorem Bdd.exists_stage {F : StageSet → StageSet} {A : StageSet} (hF : Bdd F A) :
    ∃ n, n ≠ 0 ∧ A.rk < stageOrd n ∧ ∀ x : StageSet, x.1 ∈ A.1 → (F x).rk < stageOrd n := by
  obtain ⟨m, hm⟩ := hF
  obtain ⟨k, hk, hA⟩ := StageSet.exists_stage A
  have hne : max m k ≠ 0 := by omega
  exact ⟨max m k, hne, hA.trans_le (stageOrd_le (le_max_right m k)),
    fun x hx => rank_lt_of_mem_univS hne (le_max_left m k) (hm x hx)⟩

open Classical in
/-- `F` when its values on `A` lie in one stage, else the constant `c`. -/
def guard (c : StageSet) (F : StageSet → StageSet) (A : StageSet) : StageSet → StageSet :=
  if Bdd F A then F else fun _ => c

theorem guard_of_bdd {c : StageSet} {F : StageSet → StageSet} {A : StageSet} (h : Bdd F A) :
    guard c F A = F := if_pos h

theorem guard_of_not {c : StageSet} {F : StageSet → StageSet} {A : StageSet} (h : ¬ Bdd F A) :
    guard c F A = fun _ => c := if_neg h

theorem bdd_guard (c : StageSet) (F : StageSet → StageSet) (A : StageSet) : Bdd (guard c F A) A := by
  by_cases h : Bdd F A
  · rw [guard_of_bdd h]
    exact h
  · rw [guard_of_not h]
    exact bdd_const c A

theorem guard_congr {c : StageSet} {F F' : StageSet → StageSet} {A : StageSet}
    (h : ∀ x : StageSet, x.1 ∈ A.1 → F x = F' x) :
    ∀ x : StageSet, x.1 ∈ A.1 → guard c F A x = guard c F' A x := by
  intro x hx
  by_cases hF : Bdd F A
  · rw [guard_of_bdd hF, guard_of_bdd (hF.congr h)]
    exact h x hx
  · rw [guard_of_not hF, guard_of_not fun hF' => hF (hF'.congr fun y hy => (h y hy).symm)]

/-! ## Graphs -/

/-- `{(a, F a) | a ∈ A}`, cut out of `A × V_(ω³)`. -/
def graph0 (F : StageSet → StageSet) (A : StageSet) : ZFSet.{0} :=
  ZFSet.sep (fun p => ∃ a : StageSet, a.1 ∈ A.1 ∧ p = ZFSet.pair a.1 (F a).1) (ZFSet.prod A.1 (V_ topOrd))

theorem mem_graph0 {F : StageSet → StageSet} {A : StageSet} {p : ZFSet.{0}} :
    p ∈ graph0 F A ↔ ∃ a : StageSet, a.1 ∈ A.1 ∧ p = ZFSet.pair a.1 (F a).1 := by
  refine ZFSet.mem_sep.trans ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨a, ha, rfl⟩ := h
  exact ZFSet.pair_mem_prod.2 ⟨ha, (F a).2⟩

theorem kpair_mem_graph0 {F : StageSet → StageSet} {A a : StageSet} {y : ZFSet.{0}} :
    ZFSet.pair a.1 y ∈ graph0 F A ↔ a.1 ∈ A.1 ∧ y = (F a).1 := by
  rw [mem_graph0]
  constructor
  · rintro ⟨b, hb, e⟩
    obtain ⟨e1, e2⟩ := ZFSet.pair_inj.1 e
    obtain rfl : a = b := ext' e1
    exact ⟨hb, e2⟩
  · rintro ⟨ha, rfl⟩
    exact ⟨a, ha, rfl⟩

theorem graph0_congr {F F' : StageSet → StageSet} {A : StageSet}
    (h : ∀ x : StageSet, x.1 ∈ A.1 → F x = F' x) : graph0 F A = graph0 F' A := by
  ext p
  rw [mem_graph0, mem_graph0]
  constructor
  · rintro ⟨a, ha, e⟩
    exact ⟨a, ha, by rw [e, h a ha]⟩
  · rintro ⟨a, ha, e⟩
    exact ⟨a, ha, by rw [e, h a ha]⟩

theorem graph0_ne_pt0 {F : StageSet → StageSet} {A : StageSet} : graph0 F A ≠ pt0 := by
  intro e
  have h : ({∅} : ZFSet.{0}) ∈ graph0 F A := by
    rw [e]
    exact mem_pt0.2 rfl
  obtain ⟨a, -, ha⟩ := mem_graph0.1 h
  exact kpair_ne_sing_empty _ _ ha.symm

theorem graph0_not_mem_pt0 {F : StageSet → StageSet} {A : StageSet} : graph0 F A ∉ pt0 := by
  intro h
  have h0 : (∅ : ZFSet.{0}) ∈ graph0 F A := by
    rw [mem_pt0.1 h]
    exact ZFSet.mem_singleton.2 rfl
  obtain ⟨a, -, ha⟩ := mem_graph0.1 h0
  exact kpair_ne_empty _ _ ha.symm

theorem graph0_dom {F F' : StageSet → StageSet} {A A' : StageSet} (h : graph0 F A = graph0 F' A') :
    ∀ x : StageSet, x.1 ∈ A.1 → x.1 ∈ A'.1 := by
  intro x hx
  have hm : ZFSet.pair x.1 (F x).1 ∈ graph0 F' A' := by
    rw [← h]
    exact kpair_mem_graph0.2 ⟨hx, rfl⟩
  exact (kpair_mem_graph0.1 hm).1

theorem app0_graph0 {F : StageSet → StageSet} {A a : StageSet} (ha : a.1 ∈ A.1) :
    app0 (graph0 F A) a.1 = (F a).1 :=
  app0_eq (kpair_mem_graph0.2 ⟨ha, rfl⟩) fun _ h => (kpair_mem_graph0.1 h).2

/-- A graph over `A` with values in `C` is included in `A × C`. -/
theorem graph0_subset {F : StageSet → StageSet} {A : StageSet} {C : ZFSet.{0}}
    (h : ∀ x : StageSet, x.1 ∈ A.1 → (F x).1 ∈ C) : graph0 F A ⊆ ZFSet.prod A.1 C := by
  intro p hp
  obtain ⟨a, ha, rfl⟩ := mem_graph0.1 hp
  exact ZFSet.pair_mem_prod.2 ⟨ha, h a ha⟩

theorem rank_graph0_lt {F : StageSet → StageSet} {A : StageSet} (hF : Bdd F A) :
    ZFSet.rank (graph0 F A) < topOrd := by
  obtain ⟨n, -, hA, hn⟩ := hF.exists_stage
  have h1 : ZFSet.rank (graph0 F A) ≤ ZFSet.rank (ZFSet.prod A.1 (V_ (stageOrd n))) :=
    ZFSet.rank_mono (graph0_subset fun x hx => ZFSet.mem_vonNeumann.2 (hn x hx))
  have h2 : ZFSet.rank (ZFSet.prod A.1 (V_ (stageOrd n))) < stageOrd (n + 1) :=
    rank_prod_lt (hA.trans (stageOrd_lt n.lt_succ_self))
      (by rw [ZFSet.rank_vonNeumann]; exact stageOrd_lt n.lt_succ_self)
  exact (h1.trans_lt h2).trans (stageOrd_lt_topOrd _)

/-- **Graphs**: of `F` when its values on `A` lie in one stage, else of the constant `pt`. -/
def graphS (F : StageSet → StageSet) (A : StageSet) : StageSet :=
  ofRank (graph0 (guard ptS F A) A) (rank_graph0_lt (bdd_guard ptS F A))

theorem graphS_of_bdd {F : StageSet → StageSet} {A : StageSet} (h : Bdd F A) :
    (graphS F A).1 = graph0 F A := by
  show graph0 (guard ptS F A) A = _
  rw [guard_of_bdd h]

theorem graphS_of_not {F : StageSet → StageSet} {A : StageSet} (h : ¬ Bdd F A) :
    (graphS F A).1 = graph0 (fun _ => ptS) A := by
  show graph0 (guard ptS F A) A = _
  rw [guard_of_not h]

/-! ## Function spaces -/

/-- The graphs over `A` with values in the fibres `B`, cut out of `𝒫 (A × V_(ω³))`. -/
def pi0 (A : StageSet) (B : StageSet → StageSet) : ZFSet.{0} :=
  ZFSet.sep (fun f => ∃ F : StageSet → StageSet,
    (∀ x : StageSet, x.1 ∈ A.1 → (F x).1 ∈ (B x).1) ∧ f = graph0 F A)
    (ZFSet.powerset (ZFSet.prod A.1 (V_ topOrd)))

theorem mem_pi0 {A : StageSet} {B : StageSet → StageSet} {f : ZFSet.{0}} :
    f ∈ pi0 A B ↔ ∃ F : StageSet → StageSet,
      (∀ x : StageSet, x.1 ∈ A.1 → (F x).1 ∈ (B x).1) ∧ f = graph0 F A := by
  refine ZFSet.mem_sep.trans ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨F, -, rfl⟩ := h
  exact ZFSet.mem_powerset.2 (graph0_subset fun x _ => (F x).2)

theorem pi0_congr {A : StageSet} {B B' : StageSet → StageSet}
    (h : ∀ x : StageSet, x.1 ∈ A.1 → B x = B' x) : pi0 A B = pi0 A B' := by
  ext f
  rw [mem_pi0, mem_pi0]
  constructor
  · rintro ⟨F, hF, e⟩
    exact ⟨F, fun x hx => by rw [← h x hx]; exact hF x hx, e⟩
  · rintro ⟨F, hF, e⟩
    exact ⟨F, fun x hx => by rw [h x hx]; exact hF x hx, e⟩

/-- If every fibre is included in `C`, the function space is included in `𝒫 (A × C)`, so a stage holding `A`
and `C` holds it. -/
theorem rank_pi0_lt {n : ℕ} (hn : n ≠ 0) {A : StageSet} {B : StageSet → StageSet} {C : ZFSet.{0}}
    (hA : A.rk < stageOrd n) (hC : ZFSet.rank C < stageOrd n)
    (h : ∀ x : StageSet, x.1 ∈ A.1 → ∀ y, y ∈ (B x).1 → y ∈ C) : ZFSet.rank (pi0 A B) < stageOrd n := by
  have h1 : ZFSet.rank (pi0 A B) ≤ ZFSet.rank (ZFSet.powerset (ZFSet.prod A.1 C)) := by
    refine rank_le_of_forall_mem fun f hf => ?_
    obtain ⟨F, hF, rfl⟩ := mem_pi0.1 hf
    exact ZFSet.mem_powerset.2 (graph0_subset fun x hx => h x hx _ (hF x hx))
  refine h1.trans_lt ?_
  rw [ZFSet.rank_powerset]
  exact (isSuccLimit_stageOrd hn).succ_lt (rank_prod_lt hA hC)

theorem rank_pi0_lt_top {A : StageSet} {B : StageSet → StageSet} (hB : Bdd B A) :
    ZFSet.rank (pi0 A B) < topOrd := by
  obtain ⟨n, -, hA, hn⟩ := hB.exists_stage
  have hlt := stageOrd_lt n.lt_succ_self
  refine (rank_pi0_lt (n := n + 1) n.succ_ne_zero (C := V_ (stageOrd n)) (hA.trans hlt)
    (by rw [ZFSet.rank_vonNeumann]; exact hlt) ?_).trans (stageOrd_lt_topOrd _)
  exact fun x hx y hy => ZFSet.mem_vonNeumann.2 ((ZFSet.rank_lt_of_mem hy).trans (hn x hx))

/-- **Function spaces**: over the fibres `B` when they lie in one stage, else over the constant fibre `{pt}`. -/
def piS (A : StageSet) (B : StageSet → StageSet) : StageSet :=
  ofRank (pi0 A (guard (singS ptS) B A)) (rank_pi0_lt_top (bdd_guard (singS ptS) B A))

theorem piS_of_bdd {A : StageSet} {B : StageSet → StageSet} (h : Bdd B A) : (piS A B).1 = pi0 A B := by
  show pi0 A (guard (singS ptS) B A) = _
  rw [guard_of_bdd h]

theorem piS_of_not {A : StageSet} {B : StageSet → StageSet} (h : ¬ Bdd B A) :
    (piS A B).1 = pi0 A (fun _ => singS ptS) := by
  show pi0 A (guard (singS ptS) B A) = _
  rw [guard_of_not h]

/-- A function with values in bounded fibres is bounded. -/
theorem Bdd.of_mem {A : StageSet} {F B : StageSet → StageSet} (hB : Bdd B A)
    (h : ∀ x : StageSet, x.1 ∈ A.1 → (F x).1 ∈ (B x).1) : Bdd F A := by
  obtain ⟨n, hn0, -, hn⟩ := hB.exists_stage
  exact ⟨n, fun x hx => (mem_univS hn0).2 ((ZFSet.rank_lt_of_mem (h x hx)).trans (hn x hx))⟩

/-! ## Application -/

/-- Application, in the structure. -/
def appS (f a : StageSet) : StageSet :=
  ofRank (app0 f.1 a.1) (rank_app0_lt omega_le_topOrd f.rk_lt)

theorem appS_eq {F : StageSet → StageSet} {A f a : StageSet} (hf : f.1 = graph0 F A) (ha : a.1 ∈ A.1) :
    appS f a = F a := by
  refine ext' ?_
  show app0 f.1 a.1 = _
  rw [hf]
  exact app0_graph0 ha

/-! ## The typing part -/

instance instSetLib : ZfStages.SetLib StageSet where
  Mem x y := x.1 ∈ y.1
  ext h := ext_mem h
  sep := sepS
  mem_sep := mem_sepS
  pt := ptS
  one := singS ptS
  mem_one := mem_singS
  univ := univS
  mem_univ_zero := by
    intro T
    refine mem_univS_zero.trans ⟨fun h z hz => ext' (h z.1 hz), fun h z hz => ?_⟩
    exact congrArg Subtype.val (h (ofMem T hz) hz)
  univ_mem_succ := univS_mem_succ
  univ_mono h hx := univS_mono h hx
  exists_univ x := by
    obtain ⟨n, hn, h⟩ := StageSet.exists_stage x
    exact ⟨n, (mem_univS hn).2 h⟩
  univ_trans hn hA hx := (mem_univS hn).2 ((ZFSet.rank_lt_of_mem hx).trans ((mem_univS hn).1 hA))
  mem_univ_of_sub := by
    intro n A B hA h
    have h' := forall_mem_of h
    by_cases hn : n = 0
    · subst hn
      exact mem_univS_zero.2 fun z hz => mem_univS_zero.1 hA z (h' z hz)
    · exact (mem_univS hn).2 ((rank_le_of_forall_mem h').trans_lt ((mem_univS hn).1 hA))
  graph := graphS
  piSet := piS
  app := appS
  app_pt a := ext' (app0_pt0 a.1)
  app_graph hF ha := appS_eq (graphS_of_bdd hF) ha
  graph_ne_pt h := graph0_ne_pt0 (congrArg Subtype.val h)
  graph_congr h := ext' (graph0_congr (guard_congr h))
  piSet_congr h := ext' (pi0_congr (guard_congr h))
  graph_mem_piSet := by
    intro A F B hB h
    show (graphS F A).1 ∈ (piS A B).1
    rw [graphS_of_bdd (Bdd.of_mem hB h), piS_of_bdd hB]
    exact mem_pi0.2 ⟨F, h, rfl⟩
  app_mem_piSet := by
    intro A f a B hB hf ha
    show (appS f a).1 ∈ (B a).1
    have hf' : f.1 ∈ (piS A B).1 := hf
    rw [piS_of_bdd hB] at hf'
    obtain ⟨F, hF, e⟩ := mem_pi0.1 hf'
    rw [appS_eq e ha]
    exact hF a ha
  graph_app_eq := by
    intro A f B hf
    have hf' : f.1 ∈ pi0 A (guard (singS ptS) B A) := hf
    obtain ⟨F, hF, e⟩ := mem_pi0.1 hf'
    have happ : ∀ x : StageSet, x.1 ∈ A.1 → F x = appS f x := fun x hx => (appS_eq e hx).symm
    have hb : Bdd (fun x => appS f x) A := (Bdd.of_mem (bdd_guard _ B A) hF).congr happ
    refine ext' ?_
    show (graphS (fun x => appS f x) A).1 = f.1
    rw [graphS_of_bdd hb, e]
    exact (graph0_congr happ).symm
  graph_dom_unique := by
    intro F F' A A' h
    have h' : graph0 (guard ptS F A) A = graph0 (guard ptS F' A') A' := congrArg Subtype.val h
    exact ext_mem fun x => ⟨graph0_dom h' x, graph0_dom h'.symm x⟩
  piSet_mem_univ := by
    intro n A C B hn hA hC h
    have hC' := (mem_univS hn).1 hC
    have h' : ∀ x : StageSet, x.1 ∈ A.1 → ∀ y, y ∈ (B x).1 → y ∈ C.1 :=
      fun x hx => forall_mem_of (h x hx)
    have hB : Bdd B A :=
      ⟨n, fun x hx => (mem_univS hn).2 ((rank_le_of_forall_mem (h' x hx)).trans_lt hC')⟩
    show (piS A B).1 ∈ (univS n).1
    rw [piS_of_bdd hB]
    exact (mem_univS hn).2 (rank_pi0_lt hn ((mem_univS hn).1 hA) hC' h')
  app_mem_univ hn hf := (mem_univS hn).2 (rank_app0_lt (omega_le_stageOrd hn) ((mem_univS hn).1 hf))
  pt_not_mem_univ_zero h := by
    have h1 : ({∅} : ZFSet.{0}) = pt0 := mem_univS_zero.1 h {∅} (mem_pt0.2 rfl)
    have h2 : (∅ : ZFSet.{0}) = {∅} := by
      have h3 : (∅ : ZFSet.{0}) ∈ pt0 := by
        rw [← h1]
        exact ZFSet.mem_singleton.2 rfl
      exact mem_pt0.1 h3
    have h4 : (∅ : ZFSet.{0}) ∈ ({∅} : ZFSet.{0}) := ZFSet.mem_singleton.2 rfl
    rw [← h2] at h4
    exact ZFSet.notMem_empty _ h4
  pt_subsingleton hx hy := ext' ((mem_pt0.1 hx).trans (mem_pt0.1 hy).symm)
  graph_not_mem_pt h := graph0_not_mem_pt0 h

/-! ## The part for inductive types -/

/-- The von Neumann numeral `i`. -/
def numS (i : ℕ) : StageSet :=
  ofRank (Ordinal.toZFSet (i : Ordinal.{0}))
    (by rw [Ordinal.rank_toZFSet]; exact (Ordinal.natCast_lt_omega0 i).trans_le omega_le_topOrd)

theorem rk_numS (i : ℕ) : (numS i).rk = (i : Ordinal.{0}) := Ordinal.rank_toZFSet _

theorem numS_inj {i j : ℕ} (h : numS i = numS j) : i = j := by
  have e : (numS i).rk = (numS j).rk := by rw [h]
  rw [rk_numS, rk_numS] at e
  exact_mod_cast e

theorem numS_succ_ne_empty (i : ℕ) : (numS (i + 1)).1 ≠ ∅ := by
  intro e
  have h : (numS (i + 1)).rk = 0 := by
    unfold rk
    rw [e, ZFSet.rank_empty]
  rw [rk_numS] at h
  exact Nat.succ_ne_zero i (by exact_mod_cast h)

/-- The empty set. -/
def emptyS : StageSet := ofRank ∅ (by rw [ZFSet.rank_empty]; exact isSuccLimit_topOrd.bot_lt)

/-- Tuples: iterated Kuratowski pairs, ended by the empty set. -/
def tupleS : List StageSet → StageSet
  | [] => emptyS
  | x :: xs => pairS x (tupleS xs)

/-- The tagged value `(i + 1, x)`. -/
def tagS (i : ℕ) (x : StageSet) : StageSet := pairS (numS (i + 1)) x

theorem pairS_inj {a b a' b' : StageSet} (h : pairS a b = pairS a' b') : a = a' ∧ b = b' := by
  have h' : ZFSet.pair a.1 b.1 = ZFSet.pair a'.1 b'.1 := congrArg Subtype.val h
  exact ⟨ext' (ZFSet.pair_inj.1 h').1, ext' (ZFSet.pair_inj.1 h').2⟩

theorem pairS_ne_emptyS (a b : StageSet) : pairS a b ≠ emptyS := fun h =>
  kpair_ne_empty a.1 b.1 (congrArg Subtype.val h)

theorem tupleS_inj : ∀ {xs ys : List StageSet}, tupleS xs = tupleS ys → xs = ys
  | [], [], _ => rfl
  | [], y :: ys, h => absurd h.symm (pairS_ne_emptyS y (tupleS ys))
  | x :: xs, [], h => absurd h (pairS_ne_emptyS x (tupleS xs))
  | x :: xs, y :: ys, h => by
    obtain ⟨h1, h2⟩ := pairS_inj h
    rw [h1, tupleS_inj h2]

/-- Finitely many sets of rank below `ω²·n`, `n ≠ 0`, have one bound below `ω²·n` for their ranks. -/
theorem exists_rank_bound {n : ℕ} (hn : n ≠ 0) : ∀ Xs : List StageSet, (∀ X ∈ Xs, X.rk < stageOrd n) →
    ∃ ρ : Ordinal.{0}, ρ < stageOrd n ∧ ∀ X ∈ Xs, X.rk ≤ ρ
  | [], _ => ⟨0, (isSuccLimit_stageOrd hn).bot_lt, fun _ h => absurd h List.not_mem_nil⟩
  | X :: Xs, h => by
    obtain ⟨ρ, hρ, hXs⟩ := exists_rank_bound hn Xs fun Y hY => h Y (List.mem_cons_of_mem X hY)
    refine ⟨max X.rk ρ, max_lt (h X List.mem_cons_self) hρ, fun Y hY => ?_⟩
    rcases List.mem_cons.1 hY with rfl | hY
    · exact le_max_left _ _
    · exact (hXs Y hY).trans (le_max_right _ _)

theorem rk_tupleS_lt {o : Ordinal.{0}} (ho : IsSuccLimit o) :
    ∀ xs : List StageSet, (∀ x ∈ xs, x.rk < o) → (tupleS xs).rk < o
  | [], _ => by
    show ZFSet.rank ∅ < o
    rw [ZFSet.rank_empty]
    exact ho.bot_lt
  | x :: xs, h => rank_kpair_lt ho (h x List.mem_cons_self)
      (rk_tupleS_lt ho xs fun y hy => h y (List.mem_cons_of_mem x hy))

instance instIndLib : ZfStages.IndLib StageSet where
  toSetLib := instSetLib
  tuple := tupleS
  tuple_inj h := tupleS_inj h
  tag := tagS
  tag_inj h := ⟨Nat.succ_injective (numS_inj (pairS_inj h).1), (pairS_inj h).2⟩
  tag_ne_pt h := kpair_ne_pt0 (Or.inl (numS_succ_ne_empty _)) (congrArg Subtype.val h)
  tag_not_mem_pt h := kpair_not_mem_pt0 _ _ h
  hull := by
    intro n Xs hn hXs
    obtain ⟨ρ, hρ, hb⟩ := exists_rank_bound hn Xs fun X hX => (mem_univS hn).1 (hXs X hX)
    have hlt : ρ + ω < stageOrd n := add_omega_lt_stageOrd hρ
    have hlim : IsSuccLimit (ρ + ω) := isSuccLimit_add_omega ρ
    have hrank : ZFSet.rank (V_ (ρ + ω)) = ρ + ω := ZFSet.rank_vonNeumann _
    refine ⟨ofRank (V_ (ρ + ω)) (by rw [hrank]; exact hlt.trans (stageOrd_lt_topOrd n)), ?_, ?_, ?_, ?_⟩
    · exact (mem_univS hn).2 (by show ZFSet.rank (V_ (ρ + ω)) < _; rw [hrank]; exact hlt)
    · intro X hX z hz
      exact ZFSet.mem_vonNeumann.2 (((ZFSet.rank_lt_of_mem hz).trans_le (hb X hX)).trans_le (le_add_omega ρ))
    · intro xs hxs
      exact ZFSet.mem_vonNeumann.2 (rk_tupleS_lt hlim xs fun x hx => ZFSet.mem_vonNeumann.1 (hxs x hx))
    · intro i x hx
      refine ZFSet.mem_vonNeumann.2 (rank_kpair_lt hlim ?_ (ZFSet.mem_vonNeumann.1 hx))
      show (numS (i + 1)).rk < _
      rw [rk_numS]
      exact (Ordinal.natCast_lt_omega0 _).trans_le (Ordinal.omega0_le_of_isSuccLimit hlim)

end StageSet

end

end ZfStagesLink
