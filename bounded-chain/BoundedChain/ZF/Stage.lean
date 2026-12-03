/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-chain.

-/
import Mathlib.SetTheory.ZFC.Basic

/-!
# The stages of a bounded universe chain, in Lean's own universes

Part of bounded-chain: the bounded classes' instance in `ZFSet`
(`BoundedChain/ZF/Instance.lean`) rests on these stages. Written first as a
scratch experiment for a sizing study (not published).
Nothing here is used by the proved core (`proved-core/`).

Moved here from a scratch directory when
`bounded-chain/BoundedChain/ZF/` was added: declarations and the namespace
`Route3` unchanged; the trailing axioms-printing commands removed (the axioms gate reads only its own
`lake env lean` output, never the build log).

* `lift1 : ZFSet.{u} → ZFSet.{u+1}` copies a set one Lean universe up, by `∈`-recursion
  (each set becomes the set of the copies of its members). It is injective and reflects and
  preserves membership.
* `U.{u} : ZFSet.{u+1}` is the set of the copies of all of `ZFSet.{u}`: the embedded lower
  universe, a set of the bigger one.
* `IsStage S` lists what con-leche's `UnivLib` asks of a positive universe `univ n`: transitive,
  closed under pairing, union, power set, the image of any function of the ambient model on a
  member (into the stage), and containing ω. Separation is derived (`IsStage.sep_mem`).
* `isStage_U`: `U` is a stage. `isStage_lift1`: the copy one universe up of a stage is a stage.
  Together they give a chain of five stages in `ZFSet.{u+5}` (`st1` … `st5`), each a member of the
  next (`st_mem_*`) and each included in the next (`mono_*`).
-/

namespace Route3

open ZFSet

universe u w

/-- `↥x` for `x : ZFSet.{u}` is `u+1`-small (it is `u`-small). -/
instance smallSucc (x : ZFSet.{u}) : Small.{u+1} x := small_lift.{u+1, u, u+1} x

/-! ## The copy one universe up -/

/-- The copy of a set one Lean universe up: the set of the copies of its members. -/
noncomputable def lift1 : ZFSet.{u} → ZFSet.{u+1} :=
  ZFSet.mem_wf.fix (C := fun _ => ZFSet.{u+1}) fun x IH => ZFSet.range (fun y : x => IH y.1 y.2)

theorem lift1_eq (x : ZFSet.{u}) : lift1 x = ZFSet.range (fun y : x => lift1 y.1) := by
  unfold lift1
  exact WellFounded.fix_eq _ _ x

theorem mem_lift1 {x : ZFSet.{u}} {z : ZFSet.{u+1}} : z ∈ lift1 x ↔ ∃ y ∈ x, lift1 y = z := by
  rw [lift1_eq x, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨y, hy⟩, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩

theorem lift1_inj {a b : ZFSet.{u}} (h : lift1 a = lift1 b) : a = b := by
  induction a using ZFSet.inductionOn generalizing b with
  | h a IH =>
    ext z
    constructor
    · intro hz
      have hz' : lift1 z ∈ lift1 b := by rw [← h]; exact mem_lift1.2 ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hwz⟩ := mem_lift1.1 hz'
      rw [IH z hz hwz.symm]
      exact hw
    · intro hz
      have hz' : lift1 z ∈ lift1 a := by rw [h]; exact mem_lift1.2 ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hwz⟩ := mem_lift1.1 hz'
      rw [← IH w hw hwz]
      exact hw

theorem lift1_mem_lift1 {x y : ZFSet.{u}} : lift1 y ∈ lift1 x ↔ y ∈ x := by
  constructor
  · intro h
    obtain ⟨w, hw, e⟩ := mem_lift1.1 h
    rw [← lift1_inj e]
    exact hw
  · intro h
    exact mem_lift1.2 ⟨y, h, rfl⟩

theorem lift1_pair (a b : ZFSet.{u}) : lift1 ({a, b} : ZFSet) = ({lift1 a, lift1 b} : ZFSet) := by
  ext z
  rw [mem_lift1, ZFSet.mem_pair]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases ZFSet.mem_pair.1 hy with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨a, ZFSet.mem_pair.2 (Or.inl rfl), rfl⟩
    · exact ⟨b, ZFSet.mem_pair.2 (Or.inr rfl), rfl⟩

theorem lift1_sUnion (a : ZFSet.{u}) : lift1 (ZFSet.sUnion a) = ZFSet.sUnion (lift1 a) := by
  ext z
  rw [mem_lift1, ZFSet.mem_sUnion]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨t, ht, hyt⟩ := ZFSet.mem_sUnion.1 hy
    exact ⟨lift1 t, mem_lift1.2 ⟨t, ht, rfl⟩, lift1_mem_lift1.2 hyt⟩
  · rintro ⟨w, hw, hzw⟩
    obtain ⟨t, ht, rfl⟩ := mem_lift1.1 hw
    obtain ⟨y, hy, rfl⟩ := mem_lift1.1 hzw
    exact ⟨y, ZFSet.mem_sUnion.2 ⟨t, ht, hy⟩, rfl⟩

theorem lift1_powerset (a : ZFSet.{u}) :
    lift1 (ZFSet.powerset a) = ZFSet.powerset (lift1 a) := by
  ext z
  rw [mem_lift1, ZFSet.mem_powerset]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ZFSet.subset_def.2 fun w hw => ?_
    obtain ⟨t, ht, rfl⟩ := mem_lift1.1 hw
    exact lift1_mem_lift1.2 (ZFSet.subset_def.1 (ZFSet.mem_powerset.1 hy) ht)
  · intro hz
    refine ⟨ZFSet.sep (fun t => lift1 t ∈ z) a, ZFSet.mem_powerset.2 ZFSet.sep_subset, ?_⟩
    ext w
    rw [mem_lift1]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (ZFSet.mem_sep.1 ht).2
    · intro hw
      obtain ⟨t, ht, rfl⟩ := mem_lift1.1 (ZFSet.subset_def.1 hz hw)
      exact ⟨t, ZFSet.mem_sep.2 ⟨ht, hw⟩, rfl⟩

/-- The image of a lift under a function that commutes with the lift is the lift of an image:
replacement on a copy needs only the smallness of the copied set's index type. -/
theorem range_lift1 (a : ZFSet.{u}) (f : ZFSet.{u+1} → ZFSet.{u+1}) (g : ZFSet.{u} → ZFSet.{u})
    (hg : ∀ t ∈ a, lift1 (g t) = f (lift1 t)) :
    ZFSet.range (fun y : lift1 a => f y.1) = lift1 (ZFSet.range (fun t : a => g t.1)) := by
  ext z
  rw [ZFSet.mem_range, mem_lift1]
  constructor
  · rintro ⟨⟨y, hy⟩, rfl⟩
    obtain ⟨t, ht, rfl⟩ := mem_lift1.1 hy
    exact ⟨g t, ZFSet.mem_range.2 ⟨⟨t, ht⟩, rfl⟩, hg t ht⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨⟨t, ht⟩, rfl⟩ := ZFSet.mem_range.1 hw
    exact ⟨⟨lift1 t, mem_lift1.2 ⟨t, ht, rfl⟩⟩, (hg t ht).symm⟩

/-! ## The numerals and ω (the fragment's own `nat`/`omega` shape: ω is the set of numerals) -/

/-- The von Neumann numerals. -/
noncomputable def vnat : ℕ → ZFSet.{u}
  | 0 => ∅
  | n + 1 => insert (vnat n) (vnat n)

/-- ω, as the set of the numerals. -/
noncomputable def vomega : ZFSet.{u} := ZFSet.range (fun n : ULift.{u} ℕ => vnat n.down)

theorem vnat_succ (n : ℕ) : vnat.{u} (n + 1) = insert (vnat n) (vnat n) := rfl

theorem lift1_empty : lift1 (∅ : ZFSet.{u}) = ∅ := by
  ext z
  rw [mem_lift1]
  constructor
  · rintro ⟨y, hy, -⟩
    exact absurd hy (ZFSet.notMem_empty y)
  · intro hz
    exact absurd hz (ZFSet.notMem_empty z)

theorem lift1_insert (a b : ZFSet.{u}) : lift1 (insert a b) = insert (lift1 a) (lift1 b) := by
  ext z
  rw [mem_lift1, ZFSet.mem_insert_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases ZFSet.mem_insert_iff.1 hy with rfl | hy
    · exact Or.inl rfl
    · exact Or.inr (lift1_mem_lift1.2 hy)
  · rintro (rfl | hz)
    · exact ⟨a, ZFSet.mem_insert_iff.2 (Or.inl rfl), rfl⟩
    · obtain ⟨t, ht, rfl⟩ := mem_lift1.1 hz
      exact ⟨t, ZFSet.mem_insert_iff.2 (Or.inr ht), rfl⟩

theorem lift1_vnat (n : ℕ) : lift1 (vnat.{u} n) = vnat.{u+1} n := by
  induction n with
  | zero => exact lift1_empty
  | succ n ih => rw [vnat_succ, vnat_succ, lift1_insert, ih]

theorem mem_vomega {z : ZFSet.{u}} : z ∈ vomega ↔ ∃ n : ℕ, vnat n = z := by
  unfold vomega
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨⟨n⟩, rfl⟩
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨⟨n⟩, rfl⟩

theorem lift1_vomega : lift1 (vomega.{u}) = vomega.{u+1} := by
  ext z
  rw [mem_lift1, mem_vomega]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨n, rfl⟩ := mem_vomega.1 hy
    exact ⟨n, (lift1_vnat n).symm⟩
  · rintro ⟨n, rfl⟩
    exact ⟨vnat n, mem_vomega.2 ⟨n, rfl⟩, lift1_vnat n⟩

/-! ## What a stage must satisfy -/

/-- The laws con-leche's `UnivLib` (with `SetLib`'s `sep_mem_univ`) asks of a positive
universe `univ n`, stated in `ZFSet.{w}`: transitive; closed under pairing, union and power
set; closed under the image (`range` over the member's elements) of ANY function of the
ambient model that maps the member into the stage; containing ω. -/
structure IsStage (S : ZFSet.{w}) : Prop where
  trans : ∀ {A x : ZFSet.{w}}, A ∈ S → x ∈ A → x ∈ S
  pair : ∀ {a b : ZFSet.{w}}, a ∈ S → b ∈ S → ({a, b} : ZFSet) ∈ S
  sUnion : ∀ {a : ZFSet.{w}}, a ∈ S → ZFSet.sUnion a ∈ S
  powerset : ∀ {a : ZFSet.{w}}, a ∈ S → ZFSet.powerset a ∈ S
  image : ∀ {A : ZFSet.{w}} (f : ZFSet.{w} → ZFSet.{w}),
    A ∈ S → (∀ x ∈ A, f x ∈ S) → ZFSet.range (fun y : A => f y.1) ∈ S
  omega : vomega ∈ S

/-- Separation, from power set and transitivity. -/
theorem IsStage.sep_mem {S : ZFSet.{w}} (h : IsStage S) (p : ZFSet.{w} → Prop) {a : ZFSet.{w}}
    (ha : a ∈ S) : ZFSet.sep p a ∈ S :=
  h.trans (h.powerset ha) (ZFSet.mem_powerset.2 ZFSet.sep_subset)

/-- Cumulativity: a member of a stage that is itself a member of a stage `T` is in `T`. -/
theorem IsStage.mem_of_mem {S T : ZFSet.{w}} (hT : IsStage T) (hST : S ∈ T) {x : ZFSet.{w}}
    (hx : x ∈ S) : x ∈ T :=
  hT.trans hST hx

/-! ## The embedded lower universe is a stage -/

/-- The set of the copies of all of `ZFSet.{u}`: a set of `ZFSet.{u+1}`. -/
noncomputable def U : ZFSet.{u+1} := ZFSet.range (fun x : ZFSet.{u} => lift1 x)

theorem mem_U {z : ZFSet.{u+1}} : z ∈ U.{u} ↔ ∃ x : ZFSet.{u}, lift1 x = z := by
  unfold U
  exact ZFSet.mem_range

theorem lift1_mem_U (x : ZFSet.{u}) : lift1 x ∈ U.{u} := mem_U.2 ⟨x, rfl⟩

theorem isStage_U : IsStage U.{u} where
  trans := by
    intro A x hA hx
    obtain ⟨a, rfl⟩ := mem_U.1 hA
    obtain ⟨t, -, rfl⟩ := mem_lift1.1 hx
    exact lift1_mem_U t
  pair := by
    intro a b ha hb
    obtain ⟨a, rfl⟩ := mem_U.1 ha
    obtain ⟨b, rfl⟩ := mem_U.1 hb
    rw [← lift1_pair]
    exact lift1_mem_U _
  sUnion := by
    intro a ha
    obtain ⟨a, rfl⟩ := mem_U.1 ha
    rw [← lift1_sUnion]
    exact lift1_mem_U _
  powerset := by
    intro a ha
    obtain ⟨a, rfl⟩ := mem_U.1 ha
    rw [← lift1_powerset]
    exact lift1_mem_U _
  image := by
    intro A f hA hf
    obtain ⟨a, rfl⟩ := mem_U.1 hA
    let g : ZFSet.{u} → ZFSet.{u} := fun t =>
      Classical.epsilon (fun s : ZFSet.{u} => lift1 s = f (lift1 t))
    have hg : ∀ t ∈ a, lift1 (g t) = f (lift1 t) := by
      intro t ht
      have hex : ∃ s : ZFSet.{u}, lift1 s = f (lift1 t) :=
        mem_U.1 (hf (lift1 t) (lift1_mem_lift1.2 ht))
      exact Classical.epsilon_spec hex
    rw [range_lift1 a f g hg]
    exact lift1_mem_U _
  omega := by
    rw [← lift1_vomega]
    exact lift1_mem_U _

/-! ## The copy one universe up of a stage is a stage -/

theorem isStage_lift1 {S : ZFSet.{u}} (hS : IsStage S) : IsStage (lift1 S) where
  trans := by
    intro A x hA hx
    obtain ⟨a, ha, rfl⟩ := mem_lift1.1 hA
    obtain ⟨t, ht, rfl⟩ := mem_lift1.1 hx
    exact lift1_mem_lift1.2 (hS.trans ha ht)
  pair := by
    intro a0 b0 ha0 hb0
    obtain ⟨a, ha, rfl⟩ := mem_lift1.1 ha0
    obtain ⟨b, hb, rfl⟩ := mem_lift1.1 hb0
    rw [← lift1_pair]
    exact lift1_mem_lift1.2 (hS.pair ha hb)
  sUnion := by
    intro a0 ha0
    obtain ⟨a, ha, rfl⟩ := mem_lift1.1 ha0
    rw [← lift1_sUnion]
    exact lift1_mem_lift1.2 (hS.sUnion ha)
  powerset := by
    intro a0 ha0
    obtain ⟨a, ha, rfl⟩ := mem_lift1.1 ha0
    rw [← lift1_powerset]
    exact lift1_mem_lift1.2 (hS.powerset ha)
  image := by
    intro A f hA hf
    obtain ⟨a, ha, rfl⟩ := mem_lift1.1 hA
    let g : ZFSet.{u} → ZFSet.{u} := fun t =>
      Classical.epsilon (fun s : ZFSet.{u} => s ∈ S ∧ lift1 s = f (lift1 t))
    have hgt : ∀ t ∈ a, g t ∈ S ∧ lift1 (g t) = f (lift1 t) := by
      intro t ht
      have hex : ∃ s : ZFSet.{u}, s ∈ S ∧ lift1 s = f (lift1 t) :=
        mem_lift1.1 (hf (lift1 t) (lift1_mem_lift1.2 ht))
      exact Classical.epsilon_spec hex
    rw [range_lift1 a f g fun t ht => (hgt t ht).2]
    exact lift1_mem_lift1.2 (hS.image g ha fun t ht => (hgt t ht).1)
  omega := by
    rw [← lift1_vomega]
    exact lift1_mem_lift1.2 hS.omega

/-! ## A chain of five stages in `ZFSet.{u+5}`

`st k` is the copy of `ZFSet.{u+k-1}`, carried up to `ZFSet.{u+5}`: the stage a bounded
chain would use as `univ k` for `k = 1 … 5`. -/

noncomputable def st5 : ZFSet.{u+5} := U.{u+4}
noncomputable def st4 : ZFSet.{u+5} := lift1 U.{u+3}
noncomputable def st3 : ZFSet.{u+5} := lift1 (lift1 U.{u+2})
noncomputable def st2 : ZFSet.{u+5} := lift1 (lift1 (lift1 U.{u+1}))
noncomputable def st1 : ZFSet.{u+5} := lift1 (lift1 (lift1 (lift1 U.{u})))

theorem isStage_st5 : IsStage st5.{u} := isStage_U
theorem isStage_st4 : IsStage st4.{u} := isStage_lift1 isStage_U
theorem isStage_st3 : IsStage st3.{u} := isStage_lift1 (isStage_lift1 isStage_U)
theorem isStage_st2 : IsStage st2.{u} := isStage_lift1 (isStage_lift1 (isStage_lift1 isStage_U))
theorem isStage_st1 : IsStage st1.{u} :=
  isStage_lift1 (isStage_lift1 (isStage_lift1 (isStage_lift1 isStage_U)))

theorem st4_mem_st5 : st4.{u} ∈ st5.{u} := lift1_mem_U _
theorem st3_mem_st4 : st3.{u} ∈ st4.{u} := lift1_mem_lift1.2 (lift1_mem_U _)
theorem st2_mem_st3 : st2.{u} ∈ st3.{u} := lift1_mem_lift1.2 (lift1_mem_lift1.2 (lift1_mem_U _))
theorem st1_mem_st2 : st1.{u} ∈ st2.{u} :=
  lift1_mem_lift1.2 (lift1_mem_lift1.2 (lift1_mem_lift1.2 (lift1_mem_U _)))

theorem mono_12 {x : ZFSet.{u+5}} (h : x ∈ st1.{u}) : x ∈ st2.{u} :=
  isStage_st2.mem_of_mem st1_mem_st2 h
theorem mono_23 {x : ZFSet.{u+5}} (h : x ∈ st2.{u}) : x ∈ st3.{u} :=
  isStage_st3.mem_of_mem st2_mem_st3 h
theorem mono_34 {x : ZFSet.{u+5}} (h : x ∈ st3.{u}) : x ∈ st4.{u} :=
  isStage_st4.mem_of_mem st3_mem_st4 h
theorem mono_45 {x : ZFSet.{u+5}} (h : x ∈ st4.{u}) : x ∈ st5.{u} :=
  isStage_st5.mem_of_mem st4_mem_st5 h

/-- The stages are distinct (no stage is a member of itself, by foundation in `ZFSet`). -/
theorem st4_ne_st5 : st4.{u} ≠ st5.{u} := by
  intro h
  have h45 := st4_mem_st5.{u}
  rw [h] at h45
  exact ZFSet.mem_irrefl _ h45

end Route3
