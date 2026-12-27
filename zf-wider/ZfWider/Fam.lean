/-
SPDX-License-Identifier: Apache-2.0
Part of zf-wider 0.3.0. The lemmas of zf-stages' IndSem.lean that need a closed family, for the wider condition; that file is adapted from
con-leche (github.com/leanprover/con-leche), whitepaper/Fragment/IndSem.lean at 4d39834, Apache License 2.0, a copy in zf-stages/LICENSE-con-leche.
CHANGED: the closed family comes from `proof_fields` (Fields/Proof.lean), and what a block's fields have to satisfy in a model is `Bounded`.
-/
import ZfWider.Shape
import ZfWider.Fields.Proof

/-!
# A block's family in a model

`Bounded`: every ordinary field's domain lies in the block's stage (zf-stages' `DomsBounded`), and a datum's type speaks of no earlier field or is a proof
there. The installation derives it from the checker's verdict (InstallInd.lean).
-/

namespace ZfStages.Wider
open Fragment
open ZfStages ZfStages.SetLib ZfStages.IndLib

universe u

variable {V : Type u} [IndLib V]

namespace IndSpec
open Fragment.IndSpec

variable (S : IndSpec) (M : Name → List Nat → V) (ls : List Nat)

/-- **What the fields satisfy at the parameters `ps`**, at every family of the block's stage. -/
def Bounded (ps : List V) : Prop := IndSpec.DomsBounded S M ls ps ∧ (S.z ls = false → PlainOrProof S M ls ps)

/-- **A field that is a proof at one constant family is one at every family**: no field reads an earlier recursive field. -/
theorem proofField_of_fam {ps : List V} (hnr : S.NoRecDep) {Y y : V} (hy : y ∈ˢ IndSpec.adm S ls Y) (hz : S.z ls = false)
    {c : CtorSpec} (hc : c ∈ S.ctors) {k : Nat} {A : Expr} (hf : c.fields[c.fields.length - 1 - k]? = some (.ordinary A))
    (hk : k < c.fields.length)
    (h : ∀ fs, IndSpec.FitsFields S M ls (constFam Y) ps (c.fields.drop (c.fields.length - k)) fs →
      interp M (S.ψ ls) (consList fs (envP ps)) A ∈ˢ (univ 0 : V)) : ProofField S M ls ps c k A := by
  intro W _ fs hfs
  have hfs' := IndSpec.FitsFields_toFam S M ls hy (fun h => by rw [hz] at h; cases h) (S.noRecDep_drop hnr hc (c.fields.length - k)) hfs
  have hnrf : fieldNoRecDep (c.fields.drop (c.fields.length - k)) (.ordinary A) := by
    have := hnr c hc _ _ hf
    rwa [show c.fields.length - 1 - k + 1 = c.fields.length - k by omega] at this
  have := IndSpec.interp_toFam S M ls Y y ps (fs := fs) (ys := []) (d := 0) (envP ps) A rfl
    fun i f' hf' hr => by simpa using hnrf i f' hf' hr
  simp only [consList_nil] at this
  rw [← this]
  exact h _ hfs'

/-- **A closed family in the universe**: at a proposition as in zf-stages, above one by `proof_fields`. -/
theorem closedFam {ps : List V} (hb : IndSpec.Bounded S M ls ps) : ∃ L, IsClosedFam (S.u₀ ls) (IndSpec.famOp S M ls ps) L := by
  cases hz : S.z ls with
  | true =>
    rw [(S.z_iff ls).mp hz]
    refine closedFam_zero ?_
    rintro W is x ⟨j, c, fs, -, -, -, rfl⟩
    simp [ZfStages.IndSpec.ctorVal, hz]
  | false => exact (proof_fields V S M ls hz).1 ps hb.1 (hb.2 hz)

/-- **The family's case analysis** (the fixed-point equation). -/
theorem mem_Fam {ps : List V} (hb : IndSpec.Bounded S M ls ps) {is : List V} {t : V} :
    t ∈ˢ IndSpec.Fam S M ls ps is ↔ IndSpec.Inst S M ls (IndSpec.Fam S M ls ps) ps is t :=
  lfpFamSet_iff (IndSpec.closedFam S M ls hb) (IndSpec.famOp_mono S M ls ps)

/-- **A constructor's value is in the fibre** at its index expressions when its fields fit the family. -/
theorem ctorVal_mem_Fam {ps : List V} (hb : IndSpec.Bounded S M ls ps) {j : Nat}
    {c : CtorSpec} (hc : S.ctors[j]? = some c) {fs : List V}
    (hfit : IndSpec.FitsFields S M ls (IndSpec.Fam S M ls ps) ps c.fields fs) :
    IndSpec.ctorVal S ls j fs ∈ˢ IndSpec.Fam S M ls ps (IndSpec.idxVals S M ls (consList fs (envP ps)) c.idx) :=
  (IndSpec.mem_Fam S M ls hb).mpr ⟨j, c, fs, hc, hfit, rfl, rfl⟩

/-- At a proposition a member of the fibre is the point and some decoding exists. -/
theorem mem_Fam_true {ps : List V} (hb : IndSpec.Bounded S M ls ps) (hz : S.z ls = true) {is : List V} {t : V} :
    t ∈ˢ IndSpec.Fam S M ls ps is ↔ t = pt ∧ ∃ x, IndSpec.Mem S M ls ps is x := by
  rw [IndSpec.mem_Fam S M ls hb]
  unfold ZfStages.IndSpec.Inst ZfStages.IndSpec.Mem ZfStages.IndSpec.ctorVal
  simp only [hz, ite_true]
  constructor
  · rintro ⟨j, c, fs, hc, hfit, his, rfl⟩
    exact ⟨rfl, _, j, c, fs, hc, hfit, his, rfl⟩
  · rintro ⟨rfl, -, j, c, fs, hc, hfit, his, -⟩
    exact ⟨j, c, fs, hc, hfit, his, rfl⟩

/-- Above a proposition a member of the fibre is its own decoding. -/
theorem mem_Fam_false {ps : List V} (hb : IndSpec.Bounded S M ls ps) (hz : S.z ls = false) {is : List V} {t : V} :
    t ∈ˢ IndSpec.Fam S M ls ps is ↔ IndSpec.Mem S M ls ps is t := by
  rw [IndSpec.mem_Fam S M ls hb]
  unfold ZfStages.IndSpec.Inst ZfStages.IndSpec.Mem ZfStages.IndSpec.ctorVal
  simp only [hz, Bool.false_eq_true, ite_false]

/-- Above a proposition a block's fields have the shape a positive sort needs. -/
theorem fieldsShape_of {H : Heads} (hsh : BlockShape H S) (hz : S.z ls = false) {c : CtorSpec} (hc : c ∈ S.ctors) :
    FieldsShape H c.fields :=
  hsh.2.2.2.2.resolve_left (fun h => S.u₀_ne_zero ls hz (by unfold u₀; simp only [h, Level.eval_zero])) c hc

/-- **`Bounded` from one constant family**: what the installation shows of the fields at the one-fibre family. -/
theorem bounded_of_fam {H : Heads} (hsh : BlockShape H S) {ps : List V} (hnr : S.NoRecDep) {Y y : V} (hy : y ∈ˢ IndSpec.adm S ls Y)
    (h : S.z ls = false → ∀ c ∈ S.ctors, ∀ k A,
      c.fields[c.fields.length - 1 - k]? = some (.ordinary A) → k < c.fields.length →
      ∀ fs, IndSpec.FitsFields S M ls (constFam Y) ps (c.fields.drop (c.fields.length - k)) fs →
        interp M (S.ψ ls) (consList fs (envP ps)) A ∈ˢ (univ (S.u₀ ls) : V) ∧
        (isProp H A = true → interp M (S.ψ ls) (consList fs (envP ps)) A ∈ˢ (univ 0 : V))) :
    IndSpec.Bounded S M ls ps := by
  refine ⟨IndSpec.domsBounded_of_fam S M ls hnr hy fun hz c hc k A hf hk fs hfs => (h hz c hc k A hf hk fs hfs).1, fun hz c hc k f hf hk => ?_⟩
  have hfs := fieldShape_of_getElem? (IndSpec.fieldsShape_of S ls hsh hz hc) hf
  rw [show c.fields.length - 1 - (c.fields.length - 1 - k) = k by omega] at hfs
  cases f with
  | container => trivial
  | reflexive tele es => exact hfs
  | ordinary A =>
    rcases hfs.2 with hv | hp
    · exact .inl hv
    · exact .inr (IndSpec.proofField_of_fam S M ls hnr hy hz hc hf hk fun fs hfit => (h hz c hc k A hf hk fs hfit).2 hp)

end IndSpec

end ZfStages.Wider
