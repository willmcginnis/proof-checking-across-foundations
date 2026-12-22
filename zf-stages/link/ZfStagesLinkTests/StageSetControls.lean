/-
SPDX-License-Identifier: Apache-2.0
Part of zf-stages-link 0.1.0.
`conLeche_piSet_mem_univ_false` restates con-leche's law `piSet_mem_univ`, adapted from con-leche's whitepaper/Fragment at 4d39834 (Apache-2.0, a copy in zf-stages/LICENSE-con-leche), modified.
-/
import ZfStagesLink.StageSet
import Fragment.Lib

/-!
# Controls on the instance: it is the intended structure, and it is weaker than con-leche's

1. The data of `ZfStages.IndLib StageSet` are the ones of the header of `ZfStages/Stages.lean` (`rfl` checks and the
   two cases of the graph and of the function space).
2. **The unrestricted product law fails**: `ω` and each set `{V_(ω·k)}` are members of `univ 1 = V_(ω²)`, and the
   function space over `ω` with these fibres is not (`piSet_family_not_mem`); so con-leche's law `piSet_mem_univ` is false here
   (`conLeche_piSet_mem_univ_false`), and no model of con-leche's class `Fragment.SetLib` on the same sets has this
   membership, these universes and these function spaces (`no_conLeche_SetLib`).
3. **No replacement**: the stages `univ n` all lie in no set of the structure (`no_set_of_stages`), so the image of
   the set `ω` under a function sending the numeral `n` to `univ n` is not a set of it (`no_image_of_omega`), and
   those values are in no single stage (`stages_not_bdd`).
-/

namespace ZfStagesLinkTests.StageSetControls

open ZfStagesLink ZfStagesLink.StageSet ZfStages
open scoped Ordinal ZFSet

noncomputable section

/-! ## 1. The data -/

example : ZfStages.IndLib StageSet := inferInstance
example : (instIndLib.toSetLib : SetLib StageSet) = instSetLib := rfl
example (x : ZFSet.{0}) : x ∈ V_ (ω ^ (3 : ℕ)) ↔ ∃ y : StageSet, y.1 = x :=
  ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩
example (x y : StageSet) : SetLib.Mem x y ↔ x.1 ∈ y.1 := Iff.rfl
example : (SetLib.pt : StageSet).1 = {{∅}} := rfl
example : (SetLib.one : StageSet).1 = {{{∅}}} := rfl
example : (SetLib.univ 0 : StageSet).1 = ZFSet.powerset {{{∅}}} := rfl
example (n : ℕ) : (SetLib.univ (n + 1) : StageSet).1 = V_ (ω ^ (2 : ℕ) * ((n + 1 : ℕ) : Ordinal.{0})) := rfl
example (f a : StageSet) : (SetLib.app f a).1 = app0 f.1 a.1 := rfl
example (i : ℕ) (x : StageSet) :
    (IndLib.tag i x).1 = ZFSet.pair (Ordinal.toZFSet ((i + 1 : ℕ) : Ordinal.{0})) x.1 := rfl
example : (IndLib.tuple ([] : List StageSet)).1 = ∅ := rfl
example (x : StageSet) (xs : List StageSet) :
    (IndLib.tuple (x :: xs)).1 = ZFSet.pair x.1 (IndLib.tuple xs).1 := rfl

/-- The graph of a function with values in one stage. -/
theorem mem_graph {F : StageSet → StageSet} {A : StageSet}
    (h : ∃ n, ∀ x, SetLib.Mem x A → SetLib.Mem (F x) (SetLib.univ n)) {p : ZFSet.{0}} :
    p ∈ (SetLib.graph F A).1 ↔ ∃ a : StageSet, a.1 ∈ A.1 ∧ p = ZFSet.pair a.1 (F a).1 := by
  show p ∈ (graphS F A).1 ↔ _
  rw [graphS_of_bdd h]
  exact mem_graph0

/-- The graph of any other function is the constant one's. -/
theorem mem_graph_junk {F : StageSet → StageSet} {A : StageSet}
    (h : ¬ ∃ n, ∀ x, SetLib.Mem x A → SetLib.Mem (F x) (SetLib.univ n)) {p : ZFSet.{0}} :
    p ∈ (SetLib.graph F A).1 ↔ ∃ a : StageSet, a.1 ∈ A.1 ∧ p = ZFSet.pair a.1 {{∅}} := by
  show p ∈ (graphS F A).1 ↔ _
  rw [graphS_of_not h]
  exact mem_graph0

/-- The function space over fibres in one stage: the graphs with values in the fibres. -/
theorem mem_piSet {A : StageSet} {B : StageSet → StageSet}
    (h : ∃ n, ∀ x, SetLib.Mem x A → SetLib.Mem (B x) (SetLib.univ n)) {f : StageSet} :
    SetLib.Mem f (SetLib.piSet A B) ↔
      ∃ F : StageSet → StageSet, (∀ x, SetLib.Mem x A → SetLib.Mem (F x) (B x)) ∧ f = SetLib.graph F A := by
  show f.1 ∈ (piS A B).1 ↔ _
  rw [piS_of_bdd h, mem_pi0]
  constructor
  · rintro ⟨F, hF, e⟩
    exact ⟨F, hF, ext' (e.trans (graphS_of_bdd (Bdd.of_mem h hF)).symm)⟩
  · rintro ⟨F, hF, rfl⟩
    exact ⟨F, hF, graphS_of_bdd (Bdd.of_mem h hF)⟩

/-- Why the tag of `i` is `i + 1`: the Kuratowski pair of the empty set with itself is the point. -/
theorem kpair_empty_empty : ZFSet.pair ∅ ∅ = pt0 := by
  have h : ({∅, ∅} : ZFSet.{0}) = {∅} := ZFSet.pair_eq_singleton ∅
  exact (congrArg (fun t => ({{∅}, t} : ZFSet.{0})) h).trans (ZFSet.pair_eq_singleton _)

/-! ## 2. The unrestricted product law fails -/

/-- `ω`, a set of the structure. -/
def omegaS : StageSet :=
  ofRank (Ordinal.toZFSet ω) (by
    rw [Ordinal.rank_toZFSet]
    exact omega_le_topOrd.lt_of_ne fun e => by
      have h := (omega_le_stageOrd Nat.one_ne_zero).trans_lt (stageOrd_lt_topOrd 1)
      rw [← e] at h
      exact lt_irrefl _ h)

theorem mem_omegaS {z : StageSet} : SetLib.Mem z omegaS ↔ ∃ k : ℕ, z = numS k := by
  show z.1 ∈ Ordinal.toZFSet ω ↔ _
  rw [Ordinal.mem_toZFSet_iff]
  constructor
  · rintro ⟨a, ha, e⟩
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 ha
    exact ⟨k, ext' e.symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, Ordinal.natCast_lt_omega0 k, rfl⟩

theorem omegaS_mem : SetLib.Mem omegaS (SetLib.univ 1) := by
  refine (mem_univS Nat.one_ne_zero).2 ?_
  show ZFSet.rank (Ordinal.toZFSet ω) < _
  rw [Ordinal.rank_toZFSet, ← zero_add (ω : Ordinal.{0})]
  exact add_omega_lt_stageOrd (isSuccLimit_stageOrd Nat.one_ne_zero).bot_lt

theorem omega_mul_lt {r : Ordinal.{0}} (h : r < ω) : ω * r < stageOrd 1 := by
  rw [stageOrd_one]
  exact mul_lt_mul_of_pos_left h Ordinal.omega0_pos

open Classical in
/-- `x ↦ V_(ω·rk x)` for `x` of finite rank, so `k ↦ V_(ω·k)` on the numerals; the point for every other `x`. -/
def stageOf (x : StageSet) : StageSet :=
  if h : x.rk < ω then
    ofRank (V_ (ω * x.rk)) (by
      rw [ZFSet.rank_vonNeumann]
      exact (omega_mul_lt h).trans (stageOrd_lt_topOrd 1))
  else ptS

theorem stageOf_numS (k : ℕ) : (stageOf (numS k)).1 = V_ (ω * (k : Ordinal.{0})) := by
  have h : (numS k).rk < ω := by
    rw [rk_numS]
    exact Ordinal.natCast_lt_omega0 k
  unfold stageOf
  rw [dif_pos h]
  show V_ (ω * (numS k).rk) = _
  rw [rk_numS]

/-- The family `k ↦ {V_(ω·k)}` of one-element sets. -/
def family (x : StageSet) : StageSet := singS (stageOf x)

theorem mem_family (x : StageSet) : SetLib.Mem (stageOf x) (family x) :=
  (mem_singS (x := stageOf x) (z := stageOf x)).2 rfl

/-- Every fibre is a member of `univ 1`. -/
theorem family_mem {x : StageSet} (hx : SetLib.Mem x omegaS) :
    SetLib.Mem (family x) (SetLib.univ 1) := by
  obtain ⟨k, rfl⟩ := mem_omegaS.1 hx
  have h : ZFSet.rank (stageOf (numS k)).1 < stageOrd 1 := by
    rw [stageOf_numS, ZFSet.rank_vonNeumann]
    exact omega_mul_lt (Ordinal.natCast_lt_omega0 k)
  exact (mem_univS Nat.one_ne_zero).2 (rank_sing_lt (isSuccLimit_stageOrd Nat.one_ne_zero) h)

/-- **The function space over `ω` and this family is not a member of `univ 1`**: its one member, the graph of
`k ↦ V_(ω·k)`, has rank at least `ω²`. -/
theorem piSet_family_not_mem : ¬ SetLib.Mem (SetLib.piSet omegaS family) (SetLib.univ 1) := by
  intro h
  have hg : SetLib.Mem (SetLib.graph stageOf omegaS) (SetLib.piSet omegaS family) :=
    SetLib.graph_mem_piSet ⟨1, fun _ hx => family_mem hx⟩ fun x _ => mem_family x
  have hr : (SetLib.graph stageOf omegaS).rk < stageOrd 1 :=
    (mem_univS (x := (SetLib.graph stageOf omegaS).1) Nat.one_ne_zero).1 (SetLib.univ_trans Nat.one_ne_zero h hg)
  rw [stageOrd_one, Ordinal.lt_mul_iff_of_isSuccLimit Ordinal.isSuccLimit_omega0] at hr
  obtain ⟨c, hc, hr⟩ := hr
  obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.1 hc
  have hb : ∃ n, ∀ x, SetLib.Mem x omegaS → SetLib.Mem (stageOf x) (SetLib.univ n) :=
    ⟨1, fun x hx => SetLib.univ_trans Nat.one_ne_zero (family_mem hx) (mem_family x)⟩
  have hp : ZFSet.pair (numS k).1 (stageOf (numS k)).1 ∈ (SetLib.graph stageOf omegaS).1 :=
    (mem_graph hb).2 ⟨numS k, mem_omegaS.2 ⟨k, rfl⟩, rfl⟩
  have h1 := (rank_snd_lt_kpair _ _).trans (ZFSet.rank_lt_of_mem hp)
  rw [stageOf_numS, ZFSet.rank_vonNeumann] at h1
  exact lt_asymm h1 hr

/-- **con-leche's product law, word for word, is false in this structure.** -/
theorem conLeche_piSet_mem_univ_false :
    ¬ ∀ {n : Nat} {A : StageSet} {B : StageSet → StageSet}, n ≠ 0 → SetLib.Mem A (SetLib.univ n) →
      (∀ x, SetLib.Mem x A → SetLib.Mem (B x) (SetLib.univ n)) →
        SetLib.Mem (SetLib.piSet A B) (SetLib.univ n) :=
  fun h => piSet_family_not_mem (h Nat.one_ne_zero omegaS_mem fun _ hx => family_mem hx)

/-- The same against con-leche's own class (the unchanged vendored `Fragment.SetLib`). -/
theorem no_conLeche_SetLib : ¬ ∃ L : Fragment.SetLib StageSet,
    L.Mem = (SetLib.Mem : StageSet → StageSet → Prop) ∧ L.univ = SetLib.univ ∧ L.piSet = SetLib.piSet := by
  rintro ⟨L, h1, h2, h3⟩
  apply conLeche_piSet_mem_univ_false
  intro n A B hn hA hB
  have h := @Fragment.SetLib.piSet_mem_univ StageSet L n A B hn
  rw [h1, h2, h3] at h
  exact h hA hB

/-! ## 3. No replacement -/

/-- **No set of the structure has every stage as a member.** -/
theorem no_set_of_stages : ¬ ∃ s : StageSet, ∀ n : ℕ, SetLib.Mem (SetLib.univ n) s := by
  rintro ⟨s, hs⟩
  obtain ⟨n, hn, h⟩ := StageSet.exists_stage s
  have h2 : ZFSet.rank (univS n).1 = stageOrd n := by
    rw [univS_of_ne hn]
    exact ZFSet.rank_vonNeumann _
  have h3 : ZFSet.rank (univS n).1 < stageOrd n :=
    lt_trans (ZFSet.rank_lt_of_mem (show (univS n).1 ∈ s.1 from hs n)) h
  rw [h2] at h3
  exact lt_irrefl _ h3

open Classical in
/-- `n ↦ univ n` on the numerals (`n` is unique, `numS_inj`), the point elsewhere. -/
def univOf (x : StageSet) : StageSet :=
  if h : ∃ n : ℕ, x = numS n then SetLib.univ (Classical.choose h) else SetLib.pt

theorem univOf_numS (n : ℕ) : univOf (numS n) = SetLib.univ n := by
  have h : ∃ m : ℕ, numS n = numS m := ⟨n, rfl⟩
  unfold univOf
  rw [dif_pos h]
  exact congrArg SetLib.univ (numS_inj (Classical.choose_spec h)).symm

/-- **The image of the set `ω` under `n ↦ univ n` is not a set of the structure**: con-leche's law `mem_image`
(replacement for functions of the structure) has no counterpart here. -/
theorem no_image_of_omega : ∃ F : StageSet → StageSet, (∀ n : ℕ, F (numS n) = SetLib.univ n) ∧
    ¬ ∃ s : StageSet, ∀ z, SetLib.Mem z s ↔ ∃ x, SetLib.Mem x omegaS ∧ z = F x := by
  refine ⟨univOf, univOf_numS, ?_⟩
  rintro ⟨s, hs⟩
  exact no_set_of_stages ⟨s, fun n => (hs _).2 ⟨numS n, mem_omegaS.2 ⟨n, rfl⟩, (univOf_numS n).symm⟩⟩

/-- The premise "in one stage" of the interface's laws can fail: the values of `n ↦ univ n` on `ω`. -/
theorem stages_not_bdd :
    ¬ ∃ n, ∀ x, SetLib.Mem x omegaS → SetLib.Mem (univOf x) (SetLib.univ n) := by
  rintro ⟨n, h⟩
  exact no_set_of_stages ⟨SetLib.univ n, fun m => by
    have h' := h (numS m) (mem_omegaS.2 ⟨m, rfl⟩)
    rw [univOf_numS] at h'
    exact h'⟩

end

end ZfStagesLinkTests.StageSetControls
