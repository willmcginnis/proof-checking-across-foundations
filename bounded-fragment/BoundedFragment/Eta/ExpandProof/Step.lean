/-
SPDX-License-Identifier: MIT OR Apache-2.0
New in bounded-fragment. Helper lemmas of the proof of `ExpandStatement`: one projector, given the earlier ones.
-/
import BoundedFragment.Eta.ExpandProof.Values

/-!
# One projector

`projector_step`: if the earlier projectors have the values of the earlier fields at every constructor value, then the next one is well denoted, is a function from the structure into the field's type, and has the value of its field at every
constructor value.
-/

namespace BoundedFragment.ExpandProof
open Fragment BoundedFragment
open BoundedFragment.SetLib BoundedFragment.UnivLib BoundedFragment.IndLib

universe u

theorem instL_mkPis (qs : List Name) (ls : List Level) : ∀ (Γ : List Expr) (b : Expr), (Expr.mkPis Γ b).instL qs ls = Expr.mkPis (Γ.map (Expr.instL qs ls)) (b.instL qs ls)
  | [], _ => rfl
  | A :: Γ, b => by rw [Expr.mkPis_cons, instL_mkPis qs ls Γ, List.map_cons, Expr.mkPis_cons, Expr.instL_pi]

/-- The recursor's type of a structure: the parameters, the motive, one premise, the major. -/
theorem recType_structure {S : IndSpec} {c : CtorSpec} (hone : S.ctors = [c]) (hidx : S.indices = []) :
    S.recType = Expr.mkPis (S.motiveTy :: S.params) (.pi (S.minorTy c 0) (.pi (S.famVars 2) (.app (.bvar 2) (.bvar 0)))) := by
  have hn : S.n = 1 := by simp [IndSpec.n, hone]
  have hnI : S.nI = 0 := by simp [IndSpec.nI, hidx]
  have hm : S.minorsCtx = [S.minorTy c 0] := by simp [IndSpec.minorsCtx, hn, hone]
  rw [IndSpec.recType, hm, hn, hnI, IndSpec.indicesAt, hidx]
  rfl

theorem minorTy_hasPis (S : IndSpec) (c : CtorSpec) : (S.minorTy c 0).hasPis (c.fields.length + c.recFields.length) = true := by
  have h := hasPis_mkPis (IndSpec.ihCtx c 0 ++ S.fieldCtxAt c 1)
    (Expr.mkAppN (.bvar (c.recFields.length + c.fields.length + 0)) (c.idx.map (Expr.atCtx c.fields.length c.fields.length c.recFields.length 1 0) ++
      [Expr.mkAppN (.const c.name S.lvls) (Expr.varsAt (c.recFields.length + c.fields.length + 0 + 1) S.nP ++ Expr.varsAt c.recFields.length c.fields.length)]))
  rw [List.length_append, IndSpec.length_ihCtx, IndSpec.fieldCtxAt, Expr.length_liftCtx, S.length_fieldCtx] at h
  rw [Nat.add_comm c.fields.length]
  exact h

variable {V : Type u} [IndLib V] {adm : Name → List Nat → Prop} {env : Env} {m : BlockModel V adm env} {S : IndSpec} {c : CtorSpec} {φ : Name → Nat} {ρ : Nat → V} {ls : List Level} {ps : List Expr}

theorem recLevels_length (S : IndSpec) {ls : List Level} (h : ls.length = S.lparams.length) (u : Level) : (Struct.recLevels S ls u).length = S.recLparams.length := by
  unfold Struct.recLevels IndSpec.recLparams
  split <;> simp [h]

theorem recLevels_drop (S : IndSpec) (ls : List Level) (u : Level) : (Struct.recLevels S ls u).drop ((Struct.recLevels S ls u).length - ls.length) = ls := by
  unfold Struct.recLevels
  split
  · rw [List.length_cons, Nat.add_sub_cancel_left]; rfl
  · rw [Nat.sub_self]; rfl

theorem eval_elim (S : IndSpec) {ls : List Level} (u : Level) (hl : S.large = true ∨ Level.eval φ u = 0) :
    Level.eval (Level.substVal φ S.recLparams (Struct.recLevels S ls u)) S.ℓ = Level.eval φ u := by
  unfold IndSpec.ℓ Struct.recLevels IndSpec.recLparams
  cases h : S.large
  · rcases hl with hl | hl
    · rw [h] at hl; cases hl
    · simp [hl]
  · simp [Level.substVal, Level.lookupLevel]

/-- What fits the recursor's premise: first fields that fit the constructor; the premise's conclusion is then the motive at the constructor's value. -/
theorem premise_read (h : Use m S c φ ρ ls ps) {φr : Name → Nat} (hφr : ∀ n ∈ S.lparams, φr n = Level.substVal φ S.lparams ls n) {mv : V} {vs : List V}
    (hf : TeleFitV m.M φr (consList (mv :: (ps.map (interp m.M φ ρ)).reverse) ρ) (S.minorTy c 0) vs) (hl : vs.length = c.fields.length + c.recFields.length) :
    Fits m.M S c φ ls (ps.map (interp m.M φ ρ)) (vs.take c.fields.length) ∧
      walkV m.M φr (consList (mv :: (ps.map (interp m.M φ ρ)).reverse) ρ) (S.minorTy c 0) vs =
        app mv (appList (m.M c.name (ls.map (Level.eval φ))) (ps.map (interp m.M φ ρ) ++ vs.take c.fields.length)) := by
  obtain ⟨fs, hs, rfl, hfl, hsl⟩ : ∃ fs hs, vs = fs ++ hs ∧ fs.length = c.fields.length ∧ hs.length = c.recFields.length :=
    ⟨vs.take c.fields.length, vs.drop c.fields.length, (List.take_append_drop _ _).symm, by simp; omega, by simp; omega⟩
  have hpl := h.length_params
  generalize hpv : (ps.map (interp m.M φ ρ)).reverse = pv at *
  have hpv' : ps.map (interp m.M φ ρ) = pv.reverse := by rw [← hpv, List.reverse_reverse]
  have R := h.readerAt φr hφr
  have hlen : (fs ++ hs).length = (IndSpec.ihCtx c 0 ++ S.fieldCtxAt c 1).length := by
    rw [hl, List.length_append, IndSpec.length_ihCtx, IndSpec.fieldCtxAt, Expr.length_liftCtx, S.length_fieldCtx, Nat.add_comm]
  rw [List.take_left' hfl]
  unfold IndSpec.minorTy at hf ⊢
  simp only [Nat.zero_add] at hf ⊢
  rw [TeleFitV_mkPis m.M _ hlen, List.reverse_append, FitsVals_append m.M _ (by simp [IndSpec.length_ihCtx, hsl])] at hf
  have hff := (FitsVals_liftCtx_liftN m.M φr (o := 1) (os := [mv]) (ps := pv) ρ (S.fieldCtx c.fields) fs.reverse rfl).1 hf.1
  refine ⟨⟨hfl, fun ρ₂ => ?_⟩, ?_⟩
  · have hpf : FitsVals m.M φr ρ S.params pv := (R.fits_params h.block).2 (by rw [← hpv]; exact h.params_fit)
    have hT : TeleFitV m.M φr ρ (S.ctorType c) (pv.reverse ++ fs) := by
      rw [IndSpec.ctorType, TeleFitV_mkPis m.M _ (by simp [hpl, hfl, S.length_fieldCtx, IndSpec.nP]; omega), List.reverse_append, List.reverse_reverse]
      exact (FitsVals_append _ _ (by simp [hfl, S.length_fieldCtx])).2 ⟨hpf, hff⟩
    obtain ⟨hcl, -, hlp⟩ := (h.scope c.name (S.ctorInfo c) h.stored.ctor).1
    rw [TeleFitV_instL, hpv']
    exact (teleFitV_scoped hφr _ (S.ctorType c) 0 ρ ρ₂ hcl hlp fun i hi => absurd hi (by omega)).1 hT
  · rw [walkV_mkPis hlen, h.idx, List.map_nil, List.nil_append, List.reverse_append, consList_append, interp_mkAppN_appList, List.map_singleton, interp_mkAppN_appList, List.map_append,
      interp_varsAt, interp_varsAt, interp_const, R.lvls_map, h.levels_eq, interp_bvar, hpv']
    have e1 : consList hs.reverse (consList fs.reverse (consList (mv :: pv) ρ)) = consList (hs.reverse ++ fs.reverse ++ [mv]) (consList pv ρ) := by
      simp [consList_append]
    have e2 : shiftE (c.recFields.length + c.fields.length + 0 + 1) 0 (consList hs.reverse (consList fs.reverse (consList (mv :: pv) ρ))) = consList pv ρ := by
      rw [e1]; exact shiftE_consList' (by simp [hsl, hfl]; omega) _
    have e3 : consList hs.reverse (consList fs.reverse (consList (mv :: pv) ρ)) (c.recFields.length + c.fields.length + 0) = mv := by
      rw [← consList_append, show c.recFields.length + c.fields.length + 0 = 0 + (hs.reverse ++ fs.reverse).length by simp [hsl, hfl], consList_ge]; rfl
    rw [e2, e3, shiftE_consList' (vs := hs.reverse) (by simp [hsl]), readEnv_consList (vs := fs.reverse) (n := c.fields.length) (by simp [hfl]), readEnv_consList hpl, List.reverse_reverse]
    rfl

/-- **One projector, given the earlier ones.** -/
theorem projector_step (h : Use m S c φ ρ ls ps) {u : Level} {done : List Expr} (hk : done.length < c.fields.length) (hu : Level.eval φ u < SetLib.bound (V := V))
    (hl : S.large = true ∨ Level.eval φ u = 0)
    (hF : ∀ x, x ∈ˢ interp m.M φ ρ (Struct.typeAt S ls ps) →
      WellDenoted m.M φ (cons x ρ) (Struct.fieldOfVar S c ls ps done) ∧ interp m.M φ (cons x ρ) (Struct.fieldOfVar S c ls ps done) ∈ˢ typeU (Level.eval φ u))
    (hd : ∀ fs, Fits m.M S c φ ls (ps.map (interp m.M φ ρ)) fs →
      done.map (fun q => app (interp m.M φ ρ q) (appList (m.M c.name (ls.map (Level.eval φ))) (ps.map (interp m.M φ ρ) ++ fs))) = fs.take done.length) :
    WellDenoted m.M φ ρ (Struct.projector S c ls ps u done) ∧
      interp m.M φ ρ (Struct.projector S c ls ps u done) ∈ˢ
        piV (interp m.M φ ρ (Struct.typeAt S ls ps)) (fun x => interp m.M φ (cons x ρ) (Struct.fieldOfVar S c ls ps done)) ∧
      ∀ fs, Fits m.M S c φ ls (ps.map (interp m.M φ ρ)) fs →
        fs[done.length]? = some (app (interp m.M φ ρ (Struct.projector S c ls ps u done)) (appList (m.M c.name (ls.map (Level.eval φ))) (ps.map (interp m.M φ ρ) ++ fs))) := by
  have hidx := h.stored.indices
  have hus := recLevels_length S h.levels u
  have hdrop := recLevels_drop S ls u
  have hadm : adm S.recName ((Struct.recLevels S ls u).map (Level.eval φ)) := by
    have := (h.covered S h.stored.type _ h.admitted).2 _ hu
    unfold Struct.recLevels
    split at this <;> rename_i hlg <;> simpa [hlg] using this
  obtain ⟨wdT, -, memT⟩ := m.type_ok S.recName S.recInfo h.stored.recursor φ ρ _ hus hadm
  change WellDenoted m.M φ ρ (S.recType.instL S.recLparams (Struct.recLevels S ls u)) at wdT
  change _ ∈ˢ interp m.M φ ρ (S.recType.instL S.recLparams (Struct.recLevels S ls u)) at memT
  have hell := eval_elim (φ := φ) S (ls := ls) u hl
  have hφr : ∀ n ∈ S.lparams, Level.substVal φ S.recLparams (Struct.recLevels S ls u) n = Level.substVal φ S.lparams ls n := by
    refine List.map_inj_left.1 ?_
    rw [IndSpec.lparams_map_substVal_rec h.block φ hus, ← h.levels, hdrop, h.levels_eq]
  -- the motive
  obtain ⟨mot, hmot⟩ : ∃ mot, mot = Struct.motive S c ls ps done := ⟨_, rfl⟩
  have hmv : interp m.M φ ρ mot = lamV (interp m.M φ ρ (Struct.typeAt S ls ps)) fun x => interp m.M φ (cons x ρ) (Struct.fieldOfVar S c ls ps done) := by
    rw [hmot, Struct.motive, interp_lam]
  have wdmot : WellDenoted m.M φ ρ mot := by
    rw [hmot, Struct.motive, WellDenoted_lam]; exact ⟨h.wd, h.ty, fun x hx => (hF x hx).1⟩
  have wdps : ∀ a ∈ ps, WellDenoted m.M φ ρ a := (WellDenoted_mkAppN m.M φ (f := .const S.name ls) h.wd).2
  have wdas : ∀ a ∈ ps ++ [mot], WellDenoted m.M φ ρ a := fun a ha => by
    rcases List.mem_append.1 ha with ha | ha
    · exact wdps a ha
    · rw [List.mem_singleton.1 ha]; exact wdmot
  have hrevs : ((ps ++ [mot]).map (interp m.M φ ρ)).reverse = interp m.M φ ρ mot :: (ps.map (interp m.M φ ρ)).reverse := by simp
  -- the recursor's type, up to its premise
  have hrT := recType_structure h.stored.ctors hidx
  have hrTi : S.recType.instL S.recLparams (Struct.recLevels S ls u) = Expr.mkPis ((S.motiveTy :: S.params).map (Expr.instL S.recLparams (Struct.recLevels S ls u)))
      (.pi ((S.minorTy c 0).instL S.recLparams (Struct.recLevels S ls u)) (Expr.instL S.recLparams (Struct.recLevels S ls u) (.pi (S.famVars 2) (.app (.bvar 2) (.bvar 0))))) := by rw [hrT, instL_mkPis, Expr.instL_pi]
  have hal : ((ps ++ [mot]).map (interp m.M φ ρ)).length = (S.motiveTy :: S.params).length := by simp [h.params, IndSpec.nP]
  have hpis : (S.recType.instL S.recLparams (Struct.recLevels S ls u)).hasPis (ps ++ [mot]).length = true := by
    rw [Expr.hasPis_instL, hrT, show (ps ++ [mot]).length = (S.motiveTy :: S.params).length by simpa using hal]
    exact hasPis_mkPis _ _
  have hdom : Struct.domOf (Expr.piResidual (S.recType.instL S.recLparams (Struct.recLevels S ls u)) (ps ++ [mot])) =
      Expr.instChain ((S.minorTy c 0).instL S.recLparams (Struct.recLevels S ls u)) (ps ++ [mot]) := by
    refine domOf_piResidual (M := m.M) (φ := φ) (ρ := ρ) (B := Expr.instL S.recLparams (Struct.recLevels S ls u) (.pi (S.famVars 2) (.app (.bvar 2) (.bvar 0))))
      (ρ' := consList ((ps ++ [mot]).map (interp m.M φ ρ)).reverse ρ) hpis ?_
    rw [hrTi]; exact piBodyV_mkPis (by rw [hal, List.length_map])
  obtain ⟨φr, hφre⟩ : ∃ φr, φr = Level.substVal φ S.recLparams (Struct.recLevels S ls u) := ⟨_, rfl⟩
  rw [WellDenoted_instL, ← hφre, hrT] at wdT
  rw [interp_instL, ← hφre, hrT] at memT
  rw [← hφre] at hφr hell
  have R := h.readerAt φr hφr
  have hmm : interp m.M φ ρ mot ∈ˢ interp m.M φr (consList (ps.map (interp m.M φ ρ)).reverse ρ) S.motiveTy := by
    rw [R.read_motiveTy h.block h.length_params h.params_fit, hidx, piCtx_nil, show readEnv S.nI _ = [] by rw [IndSpec.nI, hidx]; rfl, ← h.typeAt_eq_Fam, hell, hmv]
    exact lamV_mem (fun x hx => (hF x hx).2) fun _ _ => IsTy_typeU _ (Nat.le_of_lt hu)
  have hfit1 : FitsVals m.M φr ρ (S.motiveTy :: S.params) (interp m.M φ ρ mot :: (ps.map (interp m.M φ ρ)).reverse) := ⟨(R.fits_params h.block).2 h.params_fit, hmm⟩
  have wdT' := (((WellDenoted_mkPis m.M φr _ _ _).1 wdT).2 _ hfit1).1
  rw [WellDenoted_pi] at wdT'
  -- the premise
  obtain ⟨N, hN⟩ : ∃ N, N = c.fields.length + c.recFields.length := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = Expr.instChain ((S.minorTy c 0).instL S.recLparams (Struct.recLevels S ls u)) (ps ++ [mot]) := ⟨_, rfl⟩
  have hmp : ((S.minorTy c 0).instL S.recLparams (Struct.recLevels S ls u)).hasPis N = true := by rw [Expr.hasPis_instL, hN]; exact minorTy_hasPis S c
  have hAp : A.hasPis N = true := by rw [hA]; exact hasPis_instChain N _ _ hmp
  have wdA : WellDenoted m.M φ ρ A := by rw [hA, wd_instChain ρ _ _ wdas, WellDenoted_instL, ← hφre, hrevs]; exact wdT'.1
  have iA : interp m.M φ ρ A = interp m.M φr (consList (interp m.M φ ρ mot :: (ps.map (interp m.M φ ρ)).reverse) ρ) (S.minorTy c 0) := by
    rw [hA, interp_instChain, interp_instL, ← hφre, hrevs]
  obtain ⟨prem, hprem⟩ : ∃ prem, prem = Struct.premise S c ls u ps mot done.length := ⟨_, rfl⟩
  obtain ⟨hdl, b, hb⟩ := mkPis_doms N A hAp
  have hpremA : prem = (Struct.doms N A).foldr Expr.lam (.bvar (N - 1 - done.length)) := by rw [hprem, Struct.premise, hdom, ← hA, hN]
  have hpr : WellDenoted m.M φ ρ prem ∧ interp m.M φ ρ prem ∈ˢ interp m.M φ ρ A := by
    rw [hpremA, foldr_lam]
    rw [hb] at wdA
    have := mkLams_ok m.M φ (b := .bvar (N - 1 - done.length)) wdA fun vs hvs => ?_
    · rwa [← hb] at this
    have hvl : vs.length = N := by rw [FitsVals_length m.M φ hvs, List.length_reverse, hdl]
    refine ⟨trivial, ?_⟩
    have ht : TeleFitV m.M φ ρ A vs.reverse := by rw [hb, TeleFitV_mkPis m.M φ (by simp [hvl, hdl]), List.reverse_reverse]; exact hvs
    have hw : walkV m.M φ ρ A vs.reverse = interp m.M φ (consList vs ρ) b := by
      have := walkV_mkPis (M := m.M) (φ := φ) (Γ := (Struct.doms N A).reverse) (vs := vs.reverse) (b := b) (ρ := ρ) (by simp [hvl, hdl])
      rw [← hb, List.reverse_reverse] at this
      exact this
    rw [hA, teleFitV_instChain ρ _ _ _ (by rw [List.length_reverse, hvl]; exact hmp), TeleFitV_instL, ← hφre, hrevs] at ht
    obtain ⟨hfits, hval⟩ := premise_read h hφr ht (by rw [List.length_reverse, hvl, hN])
    rw [← hw, hA, walkV_instChain ρ _ _ _ (by rw [List.length_reverse, hvl]; exact hmp), walkV_instL, ← hφre, hrevs, hval, hmv, app_lamV (h.ctor_mem hfits)]
    have hfm := h.field_mem hfits hk (hd _ hfits)
    rw [interp_bvar, IndSpec.consList_getD (by omega)]
    have e : vs.getD (N - 1 - done.length) pt = (vs.reverse.take c.fields.length)[done.length]'(by rw [hfits.1]; exact hk) := by
      rw [List.getElem_take, List.getElem_reverse, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      simp only [hvl, Option.getD_some]
    rw [e]
    exact hfm
  -- the projector itself
  have hq : Struct.projector S c ls ps u done = Expr.mkAppN (.const S.recName (Struct.recLevels S ls u)) (ps ++ [mot, prem]) := by rw [hprem, hmot]; rfl
  have hqv : (ps ++ [mot, prem]).map (interp m.M φ ρ) = (ps ++ [mot]).map (interp m.M φ ρ) ++ [interp m.M φ ρ prem] := by simp
  have hfit2 : TeleFitV m.M φr ρ (Expr.mkPis (S.motiveTy :: S.params) (.pi (S.minorTy c 0) (.pi (S.famVars 2) (.app (.bvar 2) (.bvar 0)))))
      ((ps ++ [mot]).map (interp m.M φ ρ) ++ [interp m.M φ ρ prem]) := by
    rw [TeleFitV_mkPis_append m.M φr hal, hrevs]
    exact ⟨hfit1, by rw [← iA]; exact hpr.2, TeleFitV_nil _ _ _ _⟩
  have wdq : WellDenoted m.M φ ρ (Struct.projector S c ls ps u done) := by
    rw [hq]
    refine WellDenoted_mkAppN_of_spineOk m.M φ ρ trivial (fun a ha => ?_) ?_
    · rcases List.mem_append.1 ha with ha | ha
      · exact wdps a ha
      · rcases List.mem_cons.1 ha with ha | ha
        · rw [ha]; exact wdmot
        · rw [List.mem_singleton.1 ha]; exact hpr.1
    · rw [hqv, interp_const]
      exact spineOk_of_teleFitV m.M φr wdT memT hfit2
  have memq : interp m.M φ ρ (Struct.projector S c ls ps u done) ∈ˢ
      piV (interp m.M φ ρ (Struct.typeAt S ls ps)) (fun x => interp m.M φ (cons x ρ) (Struct.fieldOfVar S c ls ps done)) := by
    have hb2 : Expr.mkPis (S.motiveTy :: S.params) (.pi (S.minorTy c 0) (.pi (S.famVars 2) (.app (.bvar 2) (.bvar 0)))) =
        Expr.mkPis (S.minorTy c 0 :: S.motiveTy :: S.params) (.pi (S.famVars 2) (.app (.bvar 2) (.bvar 0))) := rfl
    have key := mem_piBodyV m.M φr memT hfit2 (by rw [hb2]; exact piBodyV_mkPis (by simp [h.params, IndSpec.nP]))
    rw [hq, interp_mkAppN_appList, interp_const, hqv]
    rw [interp_pi, List.reverse_append, hrevs] at key
    have hfam := R.read_famVars h.block (o := 2) (is := []) (os := [interp m.M φ ρ prem, interp m.M φ ρ mot]) (ps := (ps.map (interp m.M φ ρ)).reverse) (ρ := ρ) rfl h.length_params h.params_fit
      (by rw [hidx]; trivial)
    rw [← h.typeAt_eq_Fam] at hfam
    change _ ∈ˢ piV (interp m.M φr (consList [] (consList [interp m.M φ ρ prem, interp m.M φ ρ mot] (consList (ps.map (interp m.M φ ρ)).reverse ρ))) (S.famVars 2))
      (fun x => app (interp m.M φ ρ mot) x) at key
    rw [hfam] at key
    rw [piV_congr fun x hx => (show interp m.M φ (cons x ρ) (Struct.fieldOfVar S c ls ps done) = app (interp m.M φ ρ mot) x by rw [hmv, app_lamV hx])]
    exact key
  refine ⟨wdq, memq, fun fs hfs => ?_⟩
  -- its value at a constructor's value
  obtain ⟨x, hx⟩ : ∃ x, x = appList (m.M c.name (ls.map (Level.eval φ))) (ps.map (interp m.M φ ρ) ++ fs) := ⟨_, rfl⟩
  have hxE : x ∈ˢ interp m.M φ ρ (Struct.typeAt S ls ps) := by rw [hx]; exact h.ctor_mem hfs
  have hv := app_mem_piV memq hxE
  have hfm := h.field_mem hfs hk (hd _ hfs)
  rw [← hx] at hfm ⊢
  have hkf : done.length < fs.length := by rw [hfs.1]; exact hk
  rw [List.getElem?_eq_getElem hkf]
  refine congrArg some (IsTy.eq_of_ne_pt (IsTy_of_mem_typeU (hF x hxE).2) hfm hv fun _ hne => ?_)
  have hsh : shiftE 1 0 (cons x ρ) = ρ := by rw [shiftE_succ_cons, shiftE_zero_zero]
  obtain ⟨bs', hbl, hbe⟩ := liftN_pick 1 (N - 1 - done.length) (Struct.doms N A) 0 (by omega)
  rw [hdl] at hbl
  have hlps : (ps.map (Expr.liftN 1 ·)).map (interp m.M φ (cons x ρ)) = ps.map (interp m.M φ ρ) := by
    rw [List.map_map]
    exact List.map_congr_left fun a _ => by rw [Function.comp, interp_liftN, hsh]
  have hlift : Struct.atVar (Struct.projector S c ls ps u done) =
      Expr.mkAppN (.const S.recName (Struct.recLevels S ls u)) (ps.map (Expr.liftN 1 ·) ++ [mot.liftN 1, bs'.foldr Expr.lam (.bvar (bs'.length - 1 - done.length)), .bvar 0]) := by
    rw [Struct.atVar, hq, liftN_mkAppN, List.map_append, hbl, ← hbe, ← hpremA,
      show ∀ (l : List Expr) (a b d : Expr), l ++ [a, b, d] = (l ++ [a, b]) ++ [d] from fun l a b d => by simp, Expr.mkAppN_append _ (_ ++ [_, _]) [_]]
    rfl
  have hval : interp m.M φ (cons x ρ) (Struct.atVar (Struct.projector S c ls ps u done)) = app (interp m.M φ ρ (Struct.projector S c ls ps u done)) x := by
    rw [Struct.atVar, interp_app, interp_liftN, hsh, interp_bvar]; rfl
  have hwdv : WellDenoted m.M φ (cons x ρ) (Struct.atVar (Struct.projector S c ls ps u done)) := by
    rw [Struct.atVar, WellDenoted_app, WellDenoted_liftN, interp_liftN, hsh]
    exact ⟨wdq, trivial, appliesTo_of_mem_piV memq h.ty hxE⟩
  have hpv := proj_value m.toEnvModel φ h.stored.ctors hidx h.stored.recursor h.stored.ctor (us := Struct.recLevels S ls u) (usj := ls) hus h.levels (by rw [hdrop]) hadm h.adm_ctor
    (params := ps.map (Expr.liftN 1 ·)) (binders := bs') (motive := mot.liftN 1) (s := .bvar 0) (k := done.length) (by simp [h.params]) (by rw [hbl, hN]) hk hlift hwdv
    (by rw [hval]; exact hne) (fs := fs) hfs.1 (by rw [hlps, interp_bvar]; exact hx) (by rw [hlps]; exact hfs.2 _)
  rw [hval, List.getElem?_eq_getElem hkf] at hpv
  exact Option.some.inj hpv

end BoundedFragment.ExpandProof
