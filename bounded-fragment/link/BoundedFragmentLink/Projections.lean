/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the link package bounded-fragment/link/ 0.10.0. New: what is written for a projection has the value of the field, in the models built here. It imports only core packages (no Mathlib).
-/
import BoundedFragment.ProjField
import BoundedFragmentLink.ConstructorsApart

/-!
# A projection's value, for well-typed terms

`BoundedFragment.proj_value` speaks of a well-denoted term whose value is not the point, at a structure whose value is known to be the constructor's. Here both come from con-leche's rules and from the models `Checks.blockModel` builds
(which remember what an inductive type's members are): for every well-typed term within the bound that has the shape the reader writes for `s.k`, the value of `s` is the constructor's at the same parameters and some
fields that fit its type (`TeleFitV`: each in the value of its domain, at the levels of the term, where the constructor is covered), and the value of the term is that of field `k`, or its type is a proposition there (`projection_value`).
-/

namespace BoundedFragmentLink

open Fragment BoundedFragment BoundedFragment.SetLib BoundedFragment.UnivLib BoundedFragment.IndLib

universe u

variable {V : Type u} [BoundedFragment.IndLib V] [LevelOracle] {adm : Name → List Nat → Prop} {env : Env} {φ : Name → Nat}

/-- What is written for the projection to field `k` of the structure `S` with the one constructor `c`: the recursor at a function that has as many binders as its premise, and gives back the variable of field `k`. -/
def projectionTerm (S : IndSpec) (us : List Level) (params : List Expr) (motive : Expr) (binders : List Expr) (k : Nat) (s : Expr) : Expr :=
  Expr.mkAppN (.const S.recName us) (params ++ [motive, binders.foldr Expr.lam (.bvar (binders.length - 1 - k)), s])

/-- **A projection's value.** -/
theorem projection_value (m : BlockModel V adm env) (hE : EnvBelow adm (SetLib.bound (V := V)) env) (hs : Env.Scoped env) {S : IndSpec} {c : CtorSpec}
    (hS : env.find? S.name = some S.indInfo) (hpl : S.nest = none) (hrec : env.find? S.recName = some S.recInfo) (hone : S.ctors = [c]) (hidx : S.indices = [])
    {us : List Level} {params binders : List Expr} {motive s : Expr} {k : Nat} (hp : params.length = S.nP) (hb : binders.length = c.fields.length + c.recFields.length)
    (hk : k < c.fields.length) {Γ : List Expr} {T : Expr} (hi : Infer env Γ (projectionTerm S us params motive binders k s) T)
    (hΓ : CtxBelow adm (SetLib.bound (V := V)) φ Γ) (hbe : Below adm (SetLib.bound (V := V)) φ (projectionTerm S us params motive binders k s)) {ρ : Nat → V} (hsat : Sat m.M φ Γ ρ) :
    ∃ fs : List V, fs.length = c.fields.length ∧
      ((us.drop (us.length - S.lparams.length)).length = S.lparams.length ∧ adm c.name ((us.drop (us.length - S.lparams.length)).map (Level.eval φ)) ∧
        ∀ ρ₂, TeleFitV m.M φ ρ₂ ((S.ctorType c).instL S.lparams (us.drop (us.length - S.lparams.length))) (params.map (interp m.M φ ρ) ++ fs)) ∧
      interp m.M φ ρ s = appList (m.M c.name ((us.drop (us.length - S.lparams.length)).map (Level.eval φ))) (params.map (interp m.M φ ρ) ++ fs) ∧
      (fs[k]? = some (interp m.M φ ρ (projectionTerm S us params motive binders k s)) ∨ interp m.M φ ρ T ∈ˢ univ 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := law m hS hpl
  have hn : S.n = 1 := by simp [IndSpec.n, hone]
  have hnI : S.nI = 0 := by simp [IndSpec.nI, hidx]
  have hc : S.ctors[0]? = some c := by simp [hone]
  have hctor := h4 0 c hc
  have hcm : c ∈ S.ctors := by simp [hone]
  -- the term's values fit the recursor's telescope
  obtain ⟨hus, hfit⟩ := spine_fits m.toEnvModel hE hs (Γ₀ := S.recCtx) hrec rfl hi
    (by rw [IndSpec.length_recCtx]; simp [hp, hn, hnI]; omega) hΓ hbe hsat
  have hadm : adm S.recName (us.map (Level.eval φ)) := ((BoundedFragment.below_mkAppN _ _).1 hbe).1
  have hbr := (BoundedFragment.below_instL _ _ _).1 (hE S.recName S.recInfo hrec φ us hus hadm).1
  generalize hφr : valOf S.recInfo.lparams (us.map (Level.eval φ)) = φr at hfit
  have hφs : ∀ n ∈ S.recLparams, Level.substVal φ S.recLparams us n = φr n := fun n hn => by rw [← hφr]; exact BoundedFragment.substVal_eq_valOf hus n hn
  have hls : S.lparams.map φr = (us.drop (us.length - S.lparams.length)).map (Level.eval φ) := by
    rw [← IndSpec.lparams_map_substVal_rec h1 φ hus]
    exact List.map_congr_left fun n hn => (hφs n (S.lparams_sub_recLparams hn)).symm
  have hlm : S.lparams.map (Level.substVal φ S.recLparams us) = S.lparams.map φr := List.map_congr_left fun n hn => hφs n (S.lparams_sub_recLparams hn)
  have hψ : ∀ n ∈ S.lparams, S.ψ (S.lparams.map φr) n = φr n := by
    intro n hn
    have h := substVal_eq_valOf (φ := φr) (ps := S.lparams) (ls := S.lvls) (by simp [IndSpec.lvls]) n hn
    rw [IndSpec.lvls, List.map_map] at h
    have h' : Level.substVal φr S.lparams (S.lparams.map .param) n = φr n := congrFun (Level.substVal_self φr S.lparams) n
    exact h.symm.trans h'
  have hadmS : adm S.name (S.lparams.map φr) := by
    have h := fam_adm_of_recType_below hbr
    rw [← hlm]; exact h
  have hadmC : adm c.name (S.lparams.map φr) := by
    have h := ((below_mkPis _ _).1 hbr).1 (S.minorTy c 0) (by simp [IndSpec.minorsCtx, hn, hone])
    unfold IndSpec.minorTy at h
    have h' := ((below_mkAppN _ _).1 ((below_mkPis _ _).1 h).2).2 (.mkAppN (.const c.name S.lvls) (Expr.varsAt (c.recFields.length + c.fields.length + 0 + 1) S.nP ++ Expr.varsAt c.recFields.length c.fields.length)) (by simp)
    have h2 : adm c.name (S.lvls.map (Level.eval (Level.substVal φ S.recLparams us))) := ((below_mkAppN _ _).1 h').1
    rw [IndSpec.lvls, List.map_map] at h2
    rw [← hlm]; exact h2
  -- the family's sort is at most the bound
  have hbd : S.u₀ (S.lparams.map φr) ≤ SetLib.bound (V := V) := by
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
  have hnr : S.NoRecDep := fun c hc => (h1.2.2.2.1 c hc).2.1
  have R : BoundedFragment.IndSpec.Reader S (env := env) m.M φr (BoundedFragment.IndSpec.Fam S m.M) m.M φr :=
    { agree := fun _ _ _ => rfl
      fam := h5
      val := fun _ _ => rfl
      adm := fun ps is _ _ => BoundedFragment.IndSpec.adm_Fam_of S m.M _ hbd hnr (BoundedFragment.IndSpec.contOk_of_plain S m.M _ hpl ps) is }
  -- the structure's value is the constructor's
  obtain ⟨ps, hps⟩ : ∃ ps, ps = (params.map (interp m.M φ ρ)).reverse := ⟨_, rfl⟩
  have hpl' : ps.length = S.nP := by simp [hps, hp]
  have hrev : ((params ++ [motive, binders.foldr Expr.lam (.bvar (binders.length - 1 - k)), s]).map (interp m.M φ ρ)).reverse =
      interp m.M φ ρ s :: [] ++ [interp m.M φ ρ (binders.foldr Expr.lam (.bvar (binders.length - 1 - k)))] ++ [interp m.M φ ρ motive] ++ ps := by simp [hps]
  rw [hrev, R.fits_recCtx_iff h1 (by simp [hnI]) (by simp [hn]) hpl'] at hfit
  obtain ⟨hfp, -, -, -, hsv⟩ := hfit
  obtain ⟨j, c', fs, hc', hff, -, hx⟩ := (BoundedFragment.IndSpec.mem_Fam S m.M _ hbd hnr (h7 _ _ (by simp) hadmS hfp) (BoundedFragment.IndSpec.contOk_of_plain S m.M _ hpl _)).1 hsv
  obtain ⟨rfl, rfl⟩ : 0 = j ∧ c = c' := by
    rw [hone] at hc'
    cases j with
    | zero => exact ⟨rfl, by simpa using hc'⟩
    | succ j => simp at hc'
  have hfl := BoundedFragment.IndSpec.FitsFields_length S m.M _ hff
  -- the constructor's telescope, at the parameters and these fields
  have husj : (us.drop (us.length - S.lparams.length)).length = S.lparams.length := by
    have := congrArg List.length hls; simpa using this.symm
  generalize husjd : us.drop (us.length - S.lparams.length) = usj at hls husj ⊢
  have hφc : ∀ n ∈ S.lparams, Level.substVal φ S.lparams usj n = φr n :=
    List.map_inj_left.1 ((map_substVal_eq φ h1.2.2.2.2.2.1 husj).trans hls.symm)
  have R' : BoundedFragment.IndSpec.Reader S (env := env) m.M φr (BoundedFragment.IndSpec.Fam S m.M) m.M (Level.substVal φ S.lparams usj) :=
    { agree := fun _ _ _ => rfl
      fam := h5
      val := hφc
      adm := R.adm }
  have hctx₂ : ∀ ρ₂ : Nat → V, _ := fun ρ₂ => by
    obtain ⟨wdC, tyC, -⟩ := m.type_ok c.name (S.ctorInfo c) hctor φ ρ₂ usj husj (by rw [← hls]; exact hadmC)
    rw [WellDenoted_instL] at wdC
    rw [interp_instL] at tyC
    exact (R'.idxFit_of_wd h1 hcm wdC tyC (BoundedFragment.IndSpec.NestFit_of_plain hpl) hpl' hfp).2 fs hff
  have hctx := hctx₂ ρ
  have htele₂ : ∀ ρ₂, TeleFitV m.M φ ρ₂ ((S.ctorType c).instL S.lparams usj) (params.map (interp m.M φ ρ) ++ fs.reverse) := by
    intro ρ₂
    have hfitC : FitsVals m.M (Level.substVal φ S.lparams usj) ρ₂ (S.fieldCtx c.fields ++ S.params) (fs ++ ps) :=
      (FitsVals_append _ _ (by rw [hfl, S.length_fieldCtx])).2 ⟨(R'.fits_params h1).2 hfp, (hctx₂ ρ₂).1⟩
    rw [TeleFitV_instL, IndSpec.ctorType, TeleFitV_mkPis m.M _ (by simp [hp, hfl, S.length_fieldCtx, IndSpec.nP]; omega)]
    simpa [hps] using hfitC
  have htele := htele₂ ρ
  -- its value there
  have hM : BoundedFragment.IndSpec.M₁ S m.M = m.M := by
    funext n ls'
    simp only [BoundedFragment.IndSpec.M₁, BoundedFragment.IndSpec.M₁F]
    split
    · next h => rw [h, h5]; rfl
    · rfl
  have hval : interp m.M φ ρ s = appList (m.M c.name (usj.map (Level.eval φ))) (params.map (interp m.M φ ρ) ++ fs.reverse) := by
    rw [hx, ← hls, h6 0 c hc]
    unfold BoundedFragment.IndSpec.ctorSet
    rw [hM]
    have hfitC' : FitsVals m.M (S.ψ (S.lparams.map φr)) base (S.fieldCtx c.fields ++ S.params) (fs ++ ps) := by
      have R'' : BoundedFragment.IndSpec.Reader S (env := env) m.M φr (BoundedFragment.IndSpec.Fam S m.M) m.M (S.ψ (S.lparams.map φr)) :=
        { agree := fun _ _ _ => rfl
          fam := h5
          val := hψ
          adm := R.adm }
      exact (FitsVals_append _ _ (by rw [hfl, S.length_fieldCtx])).2 ⟨(R''.fits_params h1).2 hfp, R''.fits_fieldCtx_of_idx h1 (h1.2.2.2.1 c hcm).1 hpl' hfp hff hctx.2.1⟩
    have h := appList_lamCtx m.M (S.ψ (S.lparams.map φr)) (F := fun ρ' => BoundedFragment.IndSpec.ctorVal S (S.lparams.map φr) 0 (readEnv c.fields.length ρ')) hfitC'
    rw [show params.map (interp m.M φ ρ) ++ fs.reverse = (fs ++ ps).reverse by simp [hps], h, consList_append, readEnv_consList hfl]
  refine ⟨fs.reverse, by simp [hfl], ⟨husj, by rw [← hls]; exact hadmC, htele₂⟩, hval, ?_⟩
  -- the written term's value
  obtain ⟨wde, -, tyT, memT⟩ := infer_sound (m := m.toEnvModel) hE hi hΓ hbe ρ hsat
  by_cases hne : interp m.M φ ρ (projectionTerm S us params motive binders k s) = pt
  · refine .inr ?_
    rcases tyT with h | h
    · exact h
    · exact absurd (hne ▸ memT) h.2
  · refine .inl (proj_value m.toEnvModel φ hone hidx hrec hctor hus husj ?_ hadm (by rw [← hls]; exact hadmC) hp hb hk rfl wde hne (by simp [hfl]) hval htele)
    rw [husj, husjd]

end BoundedFragmentLink
