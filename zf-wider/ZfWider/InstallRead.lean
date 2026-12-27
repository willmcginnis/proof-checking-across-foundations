/-
SPDX-License-Identifier: Apache-2.0
Part of zf-wider 0.3.0. The part of zf-stages' InstallRead1.lean and InstallRead2.lean that speaks of the condition, for the wider one; adapted there from
con-leche (github.com/leanprover/con-leche), whitepaper/Fragment at 4d39834, Apache License 2.0, a copy in zf-stages/LICENSE-con-leche.
CHANGED: the shape is the wider one; a constructor's set is a member of its type where the fields are `Bounded`.
-/
import ZfWider.InstallDef
import ZfStages.InstallInd

/-!
# What a block of the condition gives the installation

-/

namespace ZfStages.Wider
open Fragment
open ZfStages ZfStages.SetLib ZfStages.IndLib

universe u

variable {H : Heads}

section OfBlock

variable {S : IndSpec}

/-- The block itself. -/
theorem DeclShape.ind_block (hD : DeclShape H (.ind S)) : BlockShape H S := hD.1

/-- The former, as stored. -/
theorem DeclShape.ind_former (hD : DeclShape H (.ind S)) : CIShape H S.indInfo ∧ NewConst H S.name S.indInfo := hD.2.1

/-- A constructor, as stored. -/
theorem DeclShape.ind_ctor (hD : DeclShape H (.ind S)) {c : CtorSpec} (hc : c ∈ S.ctors) :
    CIShape H (S.ctorInfo c) ∧ NewConst H c.name (S.ctorInfo c) := hD.2.2.1 c hc

/-- The recursor, as stored. -/
theorem DeclShape.ind_rec (hD : DeclShape H (.ind S)) : CIShape H S.recInfo ∧ NewConst H S.recName S.recInfo := hD.2.2.2

/-- The environment with the former has the shape. -/
theorem DeclShape.env_ind {env : Env} (hD : DeclShape H (.ind S)) (hE : EnvShape H env) :
    EnvShape H (S.envInd env) := envShape_envInd hE hD.ind_former

/-- The environment with the former and the constructors has the shape. -/
theorem DeclShape.env_ctors {env : Env} (hD : DeclShape H (.ind S)) (hE : EnvShape H env) :
    EnvShape H (S.envCtors env) := envShape_envCtors hE hD.ind_former fun _ hc => hD.ind_ctor hc

theorem indType_typ (hD : DeclShape H (.ind S)) : Typ H S.indType := hD.ind_former.1.1

theorem ctorType_typ (hD : DeclShape H (.ind S)) {c : CtorSpec} (hc : c ∈ S.ctors) : Typ H (S.ctorType c) :=
  (hD.ind_ctor hc).1.1

theorem recType_typ (hD : DeclShape H (.ind S)) : Typ H S.recType := hD.ind_rec.1.1

theorem ctxTyp_drop {Γ : List Expr} (h : CtxTyp H Γ) (i : Nat) : CtxTyp H (Γ.drop i) :=
  fun A hA => h A (List.mem_of_mem_drop hA)

/-- The field context and the parameters of a constructor's type are types. -/
theorem ctorType_ctx_typ (hD : DeclShape H (.ind S)) {c : CtorSpec} (hc : c ∈ S.ctors) :
    CtxTyp H (S.fieldCtx c.fields) ∧ CtxTyp H S.params := by
  have h := ctorType_typ hD hc
  unfold IndSpec.ctorType at h
  exact ctxTyp_append.1 ((typ_mkPis _ _).1 h).1

theorem ctxTyp_liftCtx_liftN (o : Nat) : ∀ {Γ : List Expr}, CtxTyp H Γ →
    CtxTyp H (Expr.liftCtx (fun k A => A.liftN o k) Γ)
  | [], _ => ctxTyp_nil
  | B :: Γ, h => by
    rw [Expr.liftCtx_cons, ctxTyp_cons]
    exact ⟨typ_liftN _ _ _ (ctxTyp_cons.1 h).1, ctxTyp_liftCtx_liftN o (ctxTyp_cons.1 h).2⟩

theorem val_varsAt (o n : Nat) : ∀ e ∈ Expr.varsAt o n, Val H e := by
  intro e he
  unfold Expr.varsAt at he
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 he
  exact trivial

/-- **A rule's type is a type**: its context is the recursor's prefix with the constructor's fields (lifted), its body
the motive at the constructor's index expressions, which are values, and the constructor. -/
theorem ruleType_typ (hD : DeclShape H (.ind S)) {c : CtorSpec} (hc : c ∈ S.ctors) : Typ H (S.ruleType c) := by
  have hrec := recType_typ hD
  unfold IndSpec.recType at hrec
  have hR := ((typ_mkPis _ _).1 hrec).1
  have hF := (ctorType_ctx_typ hD hc).1
  have hidx : ∀ e ∈ c.idx, Val H e := (hD.ind_block.2.2.2.1 c hc).2
  unfold IndSpec.ruleType IndSpec.ruleCtx IndSpec.ruleBodyTy
  rw [typ_mkPis]
  refine ⟨fun A hA => ?_, ?_⟩
  · simp only [List.mem_append, List.mem_singleton] at hA
    rcases hA with ((hA | hA) | hA) | hA
    · unfold IndSpec.fieldCtxAt at hA
      exact ctxTyp_liftCtx_liftN _ hF A hA
    · exact hR A (by simp [hA])
    · exact hR A (by simp [hA])
    · exact hR A (by simp [hA])
  · refine typ_of_val ((val_mkAppN _ _).2 ⟨trivial, fun a ha => ?_⟩)
    rw [List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
      unfold Expr.atCtx
      exact val_liftN _ _ _ (val_liftN _ _ _ (hidx e he))
    · rw [List.mem_singleton] at ha
      subst ha
      refine (val_mkAppN _ _).2 ⟨trivial, fun e he => ?_⟩
      rcases List.mem_append.1 he with he | he
      · exact val_varsAt _ _ e he
      · exact val_varsAt _ _ e he

/-- **An ordinary field's domain is a value** in a block above a proposition. -/
theorem ordinary_val (hD : DeclShape H (.ind S)) {ls : List Nat} (hz : S.z ls = false) {c : CtorSpec}
    (hc : c ∈ S.ctors) {i : Nat} {A : Expr} (h : c.fields[i]? = some (.ordinary A)) : Val H A :=
  have hf : FieldShape H (c.fields.length - 1 - i) (.ordinary A) :=
    fieldShape_of_getElem? (IndSpec.fieldsShape_of S ls hD.ind_block hz hc) h
  hf.1

end OfBlock

namespace IndSpec
open ZfStages.IndSpec
open Fragment.IndSpec hiding CtxWD_append'

variable {V : Type u} [IndLib V] {S : IndSpec} {M : Name → List Nat → V} {φ : Name → Nat} {env : Env}

/-- **A constructor's set is in the constructor's type**, read
anywhere the type is well-denoted, for a block whose ordinary fields' domains lie in the result universe
and which are proofs where they speak of an earlier field (`Bounded`). -/
theorem ctorSet_mem (hS : S.Scoped env) {M' : Name → List Nat → V} {φ' : Name → Nat}
    (R₂ : IndSpec.Reader₂ S (env := env) M φ M' φ') (hfresh : env.find? S.name = none)
    {j : Nat} {c : CtorSpec} (hc : S.ctors[j]? = some c) {ρ : Nat → V}
    (hwd : WellDenoted M' φ' ρ (S.ctorType c)) (hT : IsTy (interp M' φ' ρ (S.ctorType c)))
    (hpl : S.nest = none)
    (hb : ∀ ps, FitsVals M (S.ψ (S.lparams.map φ)) base S.params ps →
      IndSpec.Bounded S M (S.lparams.map φ) ps) :
    IndSpec.ctorSet S M (S.lparams.map φ) j c ∈ˢ interp M' φ' ρ (S.ctorType c) := by
  have R := R₂.R
  have hcm : c ∈ S.ctors := List.mem_of_getElem? hc
  have R₁ := IndSpec.reader₁A (S := S) (M := M) (φ := φ) R₂.R.adm hfresh
  have hwd' := hwd
  have hT' := hT
  unfold ctorType at hwd' hT' ⊢
  have hne := body_ne_pt_of_mkPis M' φ' hwd' hT'
  rw [WellDenoted_mkPis] at hwd'
  obtain ⟨hctx, hbody⟩ := hwd'
  obtain ⟨hpar, hfld⟩ := CtxWD_append' hctx
  rw [interp_mkPis]
  unfold ZfStages.IndSpec.ctorSet
  -- from the block's own reading to this one
  have hagree : CtxAgree (IndSpec.M₁ S M) M' (S.ψ (S.lparams.map φ)) φ' base ρ
      (S.fieldCtx c.fields ++ S.params) := by
    refine CtxAgree_append ?_ fun ps hps₁ => ?_
    · intro i A hA vs hvs
      have hl := FitsVals_length _ _ hvs
      have hi : i < S.params.length := (List.getElem?_eq_some_iff.mp hA).1
      have h1 := R₁.read (ps := []) (ρ := base) (hS.1 i A hA) (vs := vs)
        (by simp only [hl, List.length_drop, List.length_nil, Nat.add_zero, nP]; omega)
      have h2 := R.read (ps := []) (ρ := ρ) (hS.1 i A hA) (vs := vs)
        (by simp only [hl, List.length_drop, List.length_nil, Nat.add_zero, nP]; omega)
      simp only [consList_nil] at h1 h2
      rw [h1, h2]
    · have hp := (R₁.fits_params hS).mp hps₁
      have hpsl : ps.length = S.nP := by have := FitsVals_length _ _ hps₁; simpa [nP] using this
      have := R₁.agree_fieldCtx hS R hpsl hp hpl (hS.2.2.2.1 c hcm).1
        (hfld ps ((R.fits_params hS).mpr hp)) (ρ₁ := base)
      simpa [envP] using this
  rw [lamCtx_congr₂ hagree (G := fun ρ' => IndSpec.ctorVal S (S.lparams.map φ) j (readEnv c.fields.length ρ'))
    fun vs hvs => by
    have hl := FitsVals_length _ _ hvs
    simp only [List.length_append, S.length_fieldCtx] at hl
    rw [readEnv_consList_take (by omega), readEnv_consList_take (by omega)]]
  refine lamCtx_mem_piCtx M' φ' (interp_bddCtx ..) (fun vs hvs => ?_) fun vs hvs => ?_
  -- the values: fields over parameters (for both the membership and
  -- the fibre being a type)
  all_goals
    have hlv := FitsVals_length M' φ' hvs
    obtain ⟨fs, ps, rfl, hlf⟩ : ∃ fs ps, vs = fs ++ ps ∧ fs.length = (S.fieldCtx c.fields).length := by
      refine ⟨vs.take (S.fieldCtx c.fields).length, vs.drop (S.fieldCtx c.fields).length,
        (List.take_append_drop _ _).symm, ?_⟩
      simp at hlv; simp [hlv]
    obtain ⟨hps₁, hfs₁⟩ := (FitsVals_append M' φ' hlf).mp hvs
    have hp := (R.fits_params hS).mp hps₁
    have hpsl : ps.length = S.nP := by have := FitsVals_length _ _ hps₁; simpa [nP] using this
    obtain ⟨hwdF, hall⟩ := R.idxFit_of_wd hS hcm hwd hT hpl hpsl hp
    have hfit := (R.fits_fieldCtx hS hpl (hS.2.2.2.1 c hcm).1 hpsl hp hwdF (vs := fs)).1.mp hfs₁
    have hlf' : fs.length = c.fields.length := by rw [hlf, S.length_fieldCtx]
    have hbody' := (hbody (fs ++ ps) hvs).1
    have hne' := hne (fs ++ ps) hvs
    rw [consList_append] at hbody' hne' ⊢
    rw [(R.famAt_wd hS (o := c.fields.length) (ρ'' := consList fs (consList ps ρ)) (ps := ps)
      (by rw [← hlf', shiftE_consList, readEnv_consList hpsl]) (hS.2.2.2.1 c hcm).2.2.1 hbody'
      hne').2.2,
      R.idxVals_eq (hS.2.2.2.1 c hcm).2.2.2 (by simp [hlf', hpsl]; omega)]
  · rw [readEnv_consList hlf']
    exact IndSpec.ctorVal_mem_Fam S M _ (hb ps hp) hc hfit
  · exact IsTy_of_mem_typeU (IndSpec.Fam_mem_typeU S M _ _ _)

end IndSpec

end ZfStages.Wider
