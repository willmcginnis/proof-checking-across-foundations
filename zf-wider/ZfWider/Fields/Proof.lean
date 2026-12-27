/-
SPDX-License-Identifier: Apache-2.0
Part of zf-wider 0.1.0. The proof of Statement.lean beside it.
-/
import ZfWider.Fields.Statement

namespace ZfStages.Wider
open Fragment
open Fragment.IndSpec
open ZfStages.SetLib ZfStages.IndLib

universe u

variable {V : Type u} [IndLib V] {S : IndSpec} {M : Name → List Nat → V}
  {ls : List Nat} {ps : List V} {Y : V}

private theorem proofField_sub_one {c : CtorSpec} {k : Nat} {A : Expr}
    (hp : ProofField S M ls ps c k A) (hY : Y ∈ˢ univ (S.u₀ ls)) {vs : List V}
    (hvs : IndSpec.FitsFields S M ls (constFam Y) ps (c.fields.drop (c.fields.length - k)) vs) :
    IndSpec.fieldSet S M ls (constFam Y) ps vs (.ordinary A) ⊆ˢ one := by
  have hprop := hp (constFam Y) (fun _ => hY) vs hvs
  exact fun _ hv => mem_one.mpr (eq_pt_of_mem_univ_zero hprop hv)

/-- A tuple- and tag-closed set suffices if it includes each field's set
at every fitting list of earlier values. -/
private theorem closed_const_of_fields (hz : S.z ls = false) (hY : Y ∈ˢ univ (S.u₀ ls))
    (htup : ∀ xs : List V, (∀ x ∈ xs, x ∈ˢ Y) → tuple xs ∈ˢ Y)
    (htag : ∀ i x, x ∈ˢ Y → tag i x ∈ˢ Y)
    (hfields : ∀ c ∈ S.ctors, ∀ k f, c.fields[c.fields.length - 1 - k]? = some f →
      k < c.fields.length → ∀ vs,
      IndSpec.FitsFields S M ls (constFam Y) ps (c.fields.drop (c.fields.length - k)) vs →
      IndSpec.fieldSet S M ls (constFam Y) ps vs f ⊆ˢ Y) :
    IsClosedFam (S.u₀ ls) (IndSpec.famOp S M ls ps) (constFam Y) := by
  refine ⟨fun _ => hY, ?_⟩
  rintro is x ⟨j, c, fs, hc, hfit, -, rfl⟩
  unfold IndSpec.ctorVal
  simp only [hz, Bool.false_eq_true, ite_false]
  refine htag _ _ (htup _ fun v hv => ?_)
  -- As in IndSpec.closedFam, position p in fs has length - 1 - p earlier fields.
  have hlen := IndSpec.FitsFields_length S M ls hfit
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem (List.mem_reverse.mp hv)
  obtain ⟨k, hk, hkp⟩ : ∃ k, k < c.fields.length ∧ c.fields.length - 1 - k = p :=
    ⟨c.fields.length - 1 - p, by omega, by omega⟩
  obtain ⟨f, hf⟩ : ∃ f, c.fields[c.fields.length - 1 - k]? = some f :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hget := IndSpec.FitsFields_get S M ls hfit hf hk
  have hfv : IndSpec.fieldVal fs k = fs[p] := by
    unfold IndSpec.fieldVal
    rw [show fs.length - 1 - k = p by omega]
    exact (List.getElem_eq_getD pt).symm
  rw [hfv] at hget
  exact hfields c (List.mem_of_getElem? hc) k f hf hk _
    (IndSpec.FitsFields_earlier S M ls hfit k (Nat.le_of_lt hk)) _ hget

private theorem closed_plain_or_proof (hz : S.z ls = false)
    (hb : IndSpec.DomsBounded S M ls ps) (hshape : PlainOrProof S M ls ps) :
    ∃ L, IsClosedFam (S.u₀ ls) (IndSpec.famOp S M ls ps) L := by
  obtain ⟨Y, hY, hsub, htup, htag⟩ := hull
    (one :: S.ctors.flatMap fun c => (List.range c.fields.length).map fun k =>
      IndSpec.inStage (S.u₀ ls) (IndSpec.domAt S M ls ps c k))
    (S.u₀_ne_zero ls hz) (by
      intro X hX
      rcases List.mem_cons.mp hX with rfl | hX
      · exact one_mem_univ _
      · obtain ⟨c, -, hX⟩ := List.mem_flatMap.mp hX
        obtain ⟨k, -, rfl⟩ := List.mem_map.mp hX
        exact IndSpec.inStage_mem_univ _ _)
  refine ⟨constFam Y, closed_const_of_fields hz hY htup htag ?_⟩
  intro c hc k f hf hk vs hvs
  have hs := hshape c hc k f hf hk
  cases f with
  | container => exact empty_sub Y
  | reflexive tele es =>
    have ht : tele = [] := hs
    subst tele
    exact SetLib.Sub.refl Y
  | ordinary A =>
    change (∀ j, j < k → A.usesVar j = false) ∨ ProofField S M ls ps c k A at hs
    rcases hs with hind | hproof
    · have hlen : vs.length = k := by
        rw [IndSpec.FitsFields_length S M ls hvs, List.length_drop]
        omega
      have hd : IndSpec.domAt S M ls ps c k = interp M (S.ψ ls) (consList vs (envP ps)) A := by
        unfold IndSpec.domAt
        rw [hf]
        exact IndSpec.interp_indep S M ls hind List.length_replicate hlen _
      have hdom := hb hz (constFam Y) (fun _ => hY) c hc k A hf hk vs hvs
      intro v hv
      refine hsub (IndSpec.inStage (S.u₀ ls) (IndSpec.domAt S M ls ps c k))
        (List.mem_cons.mpr (Or.inr (List.mem_flatMap.mpr
          ⟨c, hc, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩⟩))) v ?_
      rw [hd]
      exact mem_sep.mpr ⟨hv, hdom⟩
    · exact (proofField_sub_one hproof hY hvs).trans (hsub one (List.mem_cons.mpr (.inl rfl)))

theorem proof_fields : FieldsStatement.{u} := by
  intro V inst S M ls hz
  constructor
  · exact fun _ hb hs => closed_plain_or_proof hz hb hs
  · intro P hP
    -- This hull is chosen before the parameters, so it bounds all fibres together.
    obtain ⟨Y, hY, hsub, htup, htag⟩ := hull [(one : V)] (S.u₀_ne_zero ls hz)
      fun X hX => by rw [List.mem_singleton.mp hX]; exact one_mem_univ _
    refine ⟨Y, hY, ?_⟩
    intro ps hps is
    have hclosed : IsClosedFam (S.u₀ ls) (IndSpec.famOp S M ls ps) (constFam Y) := by
      refine closed_const_of_fields hz hY htup htag ?_
      intro c hc k f hf hk vs hvs
      obtain ⟨A, rfl, hp⟩ := hP ps hps c hc k f hf hk
      exact (proofField_sub_one hp hY hvs).trans (hsub one (List.mem_singleton.mpr rfl))
    exact lfpFamSet_least hclosed is

end ZfStages.Wider
