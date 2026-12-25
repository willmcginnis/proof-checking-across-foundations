/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: `family_bound`, `reader` and `members` follow bounded-fragment/link/BoundedFragmentLink/Projections.lean, whose laws restate con-leche's `IndSpec.BlockLaw`.)
New in bounded-fragment. Helper lemmas of the proof of `ExpandStatement`: the members of a structure's type at well-denoted parameters are its constructor's values.
-/
import BoundedFragment.Eta.ExpandProof.Walk
import BoundedFragment.Census

/-!
# The members of a structure

At a use `S.{ls} ps` that is a type: the parameters fit, the type's value is the block's family there (`typeAt_eq_Fam`), each member is the constructor at fields that fit its telescope (`members`), and the constructor at such fields is a member (`ctor_mem`).
-/

namespace BoundedFragment.ExpandProof
open Fragment BoundedFragment
open BoundedFragment.SetLib BoundedFragment.UnivLib BoundedFragment.IndLib

universe u
variable {V : Type u} [IndLib V]

/-- A use `S.{ls} ps` of a stored structure whose value is a type. -/
structure Use {adm : Name → List Nat → Prop} {env : Env} (m : BlockModel V adm env) (S : IndSpec) (c : CtorSpec) (φ : Name → Nat) (ρ : Nat → V) (ls : List Level)
    (ps : List Expr) : Prop where
  below : EnvBelow adm (SetLib.bound (V := V)) env
  scope : Env.Scoped env
  covered : BlocksCovered adm (SetLib.bound (V := V)) env
  stored : IsStructure env S c
  levels : ls.length = S.lparams.length
  params : ps.length = S.nP
  admitted : adm S.name (ls.map (Level.eval φ))
  wd : WellDenoted m.M φ ρ (Struct.typeAt S ls ps)
  ty : IsTy (interp m.M φ ρ (Struct.typeAt S ls ps))

/-- Values that fit the constructor's telescope after the parameters. -/
def Fits (M : Name → List Nat → V) (S : IndSpec) (c : CtorSpec) (φ : Name → Nat) (ls : List Level) (pv fs : List V) : Prop :=
  fs.length = c.fields.length ∧ ∀ ρ₂, TeleFitV M φ ρ₂ ((S.ctorType c).instL S.lparams ls) (pv ++ fs)

section
variable {adm : Name → List Nat → Prop} {env : Env} {m : BlockModel V adm env} {S : IndSpec} {c : CtorSpec} {φ : Name → Nat}

/-- The family's sort is at most the bound, at admitted levels. -/
theorem family_bound (hE : EnvBelow adm (SetLib.bound (V := V)) env) (hS : env.find? S.name = some S.indInfo) (h1 : S.Scoped env) (φr : Name → Nat)
    (hadmS : adm S.name (S.lparams.map φr)) : S.u₀ (S.lparams.map φr) ≤ SetLib.bound (V := V) := by
  have h8 := (hE S.name S.indInfo hS φr S.lvls (by simp [IndSpec.lvls]; rfl) (by rw [IndSpec.lvls, List.map_map]; exact hadmS)).1
  rw [below_instL] at h8
  have h10 := below_sort.1 ((below_mkPis _ _).1 h8).2
  have h9 : S.sort.eval (Level.substVal φr S.indInfo.lparams S.lvls) = S.sort.eval (S.ψ (S.lparams.map φr)) := by
    refine eval_congr_of_paramsIn (fun n hn => ?_) S.sort h1.2.2.1
    have := substVal_eq_valOf (φ := φr) (ps := S.lparams) (ls := S.lvls) (by simp [IndSpec.lvls]) n hn
    rw [IndSpec.lvls, List.map_map] at this
    exact this
  rw [h9] at h10
  exact Nat.le_of_lt h10

/-- The model reads the block's own syntax, at any valuation of its level parameters that is admitted. -/
theorem reader (m : BlockModel V adm env) (hE : EnvBelow adm (SetLib.bound (V := V)) env) (hst : IsStructure env S c) (φ₁ φ₂ : Name → Nat)
    (hadmS : adm S.name (S.lparams.map φ₁)) (hv : ∀ n ∈ S.lparams, φ₂ n = φ₁ n) : IndSpec.Reader S (env := env) m.M φ₁ (IndSpec.Fam S m.M) m.M φ₂ := by
  obtain ⟨h1, -, -, -, h5, -, -⟩ := m.blocks S.name S.indInfo S.nP S.nI _ S hst.type rfl hst.plain
  exact
    { agree := fun _ _ _ => rfl
      fam := h5
      val := hv
      adm := fun ps is _ _ => IndSpec.adm_Fam_of S m.M _ (family_bound hE hst.type h1 φ₁ hadmS) (fun c hc => (h1.2.2.2.1 c hc).2.1)
        (IndSpec.contOk_of_plain S m.M _ hst.plain ps) is }

variable {ρ : Nat → V} {ls : List Level} {ps : List Expr}

theorem Use.block (h : Use m S c φ ρ ls ps) : S.Scoped env := (m.blocks S.name S.indInfo S.nP S.nI _ S h.stored.type rfl h.stored.plain).1

theorem Use.levels_eq (h : Use m S c φ ρ ls ps) : S.lparams.map (Level.substVal φ S.lparams ls) = ls.map (Level.eval φ) :=
  map_substVal_eq φ h.block.2.2.2.2.2.1 h.levels

theorem Use.ctor_mem_ctors (h : Use m S c φ ρ ls ps) : c ∈ S.ctors := by simp [h.stored.ctors]

theorem Use.idx (h : Use m S c φ ρ ls ps) : c.idx = [] := by
  have := (h.block.2.2.2.1 c h.ctor_mem_ctors).2.2.1
  rw [IndSpec.nI, h.stored.indices] at this
  exact List.eq_nil_of_length_eq_zero this

theorem Use.adm_ctor (h : Use m S c φ ρ ls ps) : adm c.name (ls.map (Level.eval φ)) := (h.covered S h.stored.type _ h.admitted).1 c h.ctor_mem_ctors

theorem Use.readerAt (h : Use m S c φ ρ ls ps) (φ₂ : Name → Nat) (hv : ∀ n ∈ S.lparams, φ₂ n = Level.substVal φ S.lparams ls n) :
    IndSpec.Reader S (env := env) m.M (Level.substVal φ S.lparams ls) (IndSpec.Fam S m.M) m.M φ₂ :=
  reader m h.below h.stored _ φ₂ (by rw [h.levels_eq]; exact h.admitted) hv

/-- **The parameters fit the block's parameter context.** -/
theorem Use.params_fit (h : Use m S c φ ρ ls ps) :
    FitsVals m.M (S.ψ (S.lparams.map (Level.substVal φ S.lparams ls))) base S.params (ps.map (interp m.M φ ρ)).reverse := by
  obtain ⟨wdT, -, memT⟩ := m.type_ok S.name S.indInfo h.stored.type φ ρ ls h.levels h.admitted
  have hp : (S.indInfo.type.instL S.indInfo.lparams ls).hasPis ps.length = true := by
    rw [Expr.hasPis_instL]
    show (Expr.mkPis (S.indices ++ S.params) (.sort S.sort)).hasPis ps.length = true
    rw [h.stored.indices, List.nil_append, h.params]
    exact hasPis_mkPis _ _
  have hf := teleFitV_of_teleFit m.M φ ρ hp (teleFit_of_ne_pt (m := m.toEnvModel) (f := .const S.name ls) wdT (by rw [interp_const]; exact memT) hp h.wd h.ty.ne_pt)
  rw [TeleFitV_instL] at hf
  change TeleFitV m.M (Level.substVal φ S.lparams ls) ρ (Expr.mkPis (S.indices ++ S.params) (.sort S.sort)) _ at hf
  rw [h.stored.indices, List.nil_append, TeleFitV_mkPis m.M _ (by simp [h.params, IndSpec.nP])] at hf
  exact ((h.readerAt _ fun _ _ => rfl).fits_params h.block).1 hf

theorem Use.length_params (h : Use m S c φ ρ ls ps) : (ps.map (interp m.M φ ρ)).reverse.length = S.nP := by simp [h.params]

/-- **The type's value is the family at the parameters.** -/
theorem Use.typeAt_eq_Fam (h : Use m S c φ ρ ls ps) :
    interp m.M φ ρ (Struct.typeAt S ls ps) = IndSpec.Fam S m.M (S.lparams.map (Level.substVal φ S.lparams ls)) (ps.map (interp m.M φ ρ)).reverse [] := by
  have R := h.readerAt _ fun _ _ => rfl
  have hr := R.famAt_fit h.block (o := 0) (es := []) (ρ'' := consList (ps.map (interp m.M φ ρ)).reverse ρ) (isv := [])
    (by rw [shiftE_zero_zero, readEnv_consList h.length_params]) rfl h.params_fit (by rw [h.stored.indices]; trivial)
  rw [← hr, IndSpec.famAt, List.append_nil, interp_mkAppN_appList, interp_varsAt, shiftE_zero_zero, readEnv_consList h.length_params, List.reverse_reverse, interp_const,
    R.lvls_map, h.levels_eq, Struct.typeAt, interp_mkAppN_appList, interp_const]

/-- **Each member is the constructor at fields that fit.** -/
theorem Use.members (h : Use m S c φ ρ ls ps) {x : V} (hx : x ∈ˢ interp m.M φ ρ (Struct.typeAt S ls ps)) :
    ∃ fs, Fits m.M S c φ ls (ps.map (interp m.M φ ρ)) fs ∧ x = appList (m.M c.name (ls.map (Level.eval φ))) (ps.map (interp m.M φ ρ) ++ fs) := by
  obtain ⟨h1, -, -, -, h5, h6, h7⟩ := m.blocks S.name S.indInfo S.nP S.nI _ S h.stored.type rfl h.stored.plain
  have hadmS : adm S.name (S.lparams.map (Level.substVal φ S.lparams ls)) := by rw [h.levels_eq]; exact h.admitted
  have hbd := family_bound (V := V) h.below h.stored.type h1 _ hadmS
  have hnr : S.NoRecDep := fun c hc => (h1.2.2.2.1 c hc).2.1
  have hfp := h.params_fit
  have hpl' := h.length_params
  have R := h.readerAt _ fun _ _ => rfl
  rw [h.typeAt_eq_Fam] at hx
  obtain ⟨j, c', fs, hc', hff, -, hx⟩ := (IndSpec.mem_Fam S m.M _ hbd hnr (h7 _ _ (by simp) hadmS hfp) (IndSpec.contOk_of_plain S m.M _ h.stored.plain _)).1 hx
  obtain ⟨rfl, rfl⟩ : 0 = j ∧ c = c' := by
    rw [h.stored.ctors] at hc'
    cases j with
    | zero => exact ⟨rfl, by simpa using hc'⟩
    | succ j => simp at hc'
  have hfl := IndSpec.FitsFields_length S m.M _ hff
  have hctx : ∀ ρ₂ : Nat → V, _ := fun ρ₂ => by
    obtain ⟨wdC, tyC, -⟩ := m.type_ok c.name (S.ctorInfo c) h.stored.ctor φ ρ₂ ls h.levels h.adm_ctor
    rw [WellDenoted_instL] at wdC
    rw [interp_instL] at tyC
    exact (R.idxFit_of_wd h1 h.ctor_mem_ctors wdC tyC (IndSpec.NestFit_of_plain h.stored.plain) hpl' hfp).2 fs hff
  refine ⟨fs.reverse, ⟨by simp [hfl], fun ρ₂ => ?_⟩, ?_⟩
  · have hfitC : FitsVals m.M (Level.substVal φ S.lparams ls) ρ₂ (S.fieldCtx c.fields ++ S.params) (fs ++ (ps.map (interp m.M φ ρ)).reverse) :=
      (FitsVals_append _ _ (by rw [hfl, S.length_fieldCtx])).2 ⟨(R.fits_params h1).2 hfp, (hctx ρ₂).1⟩
    rw [TeleFitV_instL, IndSpec.ctorType, TeleFitV_mkPis m.M _ (by simp [h.params, hfl, S.length_fieldCtx, IndSpec.nP]; omega)]
    simpa using hfitC
  · have hM : IndSpec.M₁ S m.M = m.M := by
      funext n ls'
      simp only [IndSpec.M₁, IndSpec.M₁F]
      split
      · next h' => rw [h', h5]; rfl
      · rfl
    rw [hx, ← h.levels_eq, h6 0 c hc']
    unfold IndSpec.ctorSet
    rw [hM]
    have R'' := h.readerAt (S.ψ (S.lparams.map (Level.substVal φ S.lparams ls))) fun n hn => (IndSpec.ψ_map_agree S _ n hn).symm
    have hfitC' : FitsVals m.M (S.ψ (S.lparams.map (Level.substVal φ S.lparams ls))) base (S.fieldCtx c.fields ++ S.params) (fs ++ (ps.map (interp m.M φ ρ)).reverse) :=
      (FitsVals_append _ _ (by rw [hfl, S.length_fieldCtx])).2
        ⟨(R''.fits_params h1).2 hfp, R''.fits_fieldCtx_of_idx h1 (h1.2.2.2.1 c h.ctor_mem_ctors).1 hpl' hfp hff (hctx ρ).2.1⟩
    have h' := appList_lamCtx m.M (S.ψ (S.lparams.map (Level.substVal φ S.lparams ls)))
      (F := fun ρ' => IndSpec.ctorVal S (S.lparams.map (Level.substVal φ S.lparams ls)) 0 (readEnv c.fields.length ρ')) hfitC'
    rw [show ps.map (interp m.M φ ρ) ++ fs.reverse = (fs ++ (ps.map (interp m.M φ ρ)).reverse).reverse by simp, h', consList_append, readEnv_consList hfl]

/-- **The constructor at fields that fit is a member.** -/
theorem Use.ctor_mem (h : Use m S c φ ρ ls ps) {fs : List V} (hf : Fits m.M S c φ ls (ps.map (interp m.M φ ρ)) fs) :
    appList (m.M c.name (ls.map (Level.eval φ))) (ps.map (interp m.M φ ρ) ++ fs) ∈ˢ interp m.M φ ρ (Struct.typeAt S ls ps) := by
  obtain ⟨-, -, memC⟩ := m.type_ok c.name (S.ctorInfo c) h.stored.ctor φ ρ ls h.levels h.adm_ctor
  have hfit := hf.2 ρ
  rw [TeleFitV_instL] at hfit
  rw [interp_instL] at memC
  change _ ∈ˢ interp m.M (Level.substVal φ S.lparams ls) ρ (S.ctorType c) at memC
  have hlen : (ps.map (interp m.M φ ρ) ++ fs).length = (S.fieldCtx c.fields ++ S.params).length := by
    simp [h.params, hf.1, S.length_fieldCtx, IndSpec.nP]; omega
  have key := mem_piBodyV m.M _ memC hfit (piBodyV_mkPis hlen)
  have e : (ps.map (interp m.M φ ρ) ++ fs).reverse = fs.reverse ++ (ps.map (interp m.M φ ρ)).reverse := by simp
  have R := h.readerAt _ fun _ _ => rfl
  rw [IndSpec.famAt, h.idx, List.append_nil, interp_mkAppN_appList, interp_varsAt, e, consList_append, shiftE_consList' (by simp [hf.1]), readEnv_consList h.length_params,
    List.reverse_reverse, interp_const, R.lvls_map, h.levels_eq] at key
  rw [Struct.typeAt, interp_mkAppN_appList, interp_const]
  exact key

/-- **Field `k` lies in the type that the projector's motive has for it**, once the earlier projectors have the values of the earlier fields. -/
theorem Use.field_mem (h : Use m S c φ ρ ls ps) {fs : List V} (hf : Fits m.M S c φ ls (ps.map (interp m.M φ ρ)) fs) {done : List Expr} {x : V}
    (hk : done.length < c.fields.length) (hd : done.map (fun q => app (interp m.M φ ρ q) x) = fs.take done.length) :
    fs[done.length]'(by rw [hf.1]; exact hk) ∈ˢ interp m.M φ (cons x ρ) (Struct.fieldOfVar S c ls ps done) := by
  have hsh : shiftE 1 0 (cons x ρ) = ρ := by rw [shiftE_succ_cons, shiftE_zero_zero]
  have hk' : done.length < fs.length := by rw [hf.1]; exact hk
  have e1 : (ps.map (Expr.liftN 1 ·)).map (interp m.M φ (cons x ρ)) = ps.map (interp m.M φ ρ) := by
    rw [List.map_map]
    exact List.map_congr_left fun a _ => by rw [Function.comp, interp_liftN, hsh]
  have e2 : (done.map Struct.atVar).map (interp m.M φ (cons x ρ)) = fs.take done.length := by
    rw [← hd, List.map_map]
    exact List.map_congr_left fun q _ => by rw [Function.comp, Struct.atVar, interp_app, interp_liftN, hsh, interp_bvar]; rfl
  refine mem_domOf ?_ ?_
  · rw [Expr.hasPis_instL, IndSpec.ctorType]
    have hl : (S.fieldCtx c.fields ++ S.params).length = (ps.map (Expr.liftN 1 ·) ++ done.map Struct.atVar).length + (c.fields.length - done.length) := by
      simp [S.length_fieldCtx, h.params, IndSpec.nP]; omega
    exact hasPis_le _ _ _ (hl ▸ hasPis_mkPis _ _)
  · have := hf.2 (cons x ρ)
    rw [List.map_append, e1, e2, List.append_assoc]
    refine teleFitV_prefix (ws := fs.drop (done.length + 1)) ?_
    rw [List.append_assoc, List.append_assoc, List.singleton_append, List.getElem_cons_drop, List.take_append_drop]
    exact this

end

end BoundedFragment.ExpandProof
