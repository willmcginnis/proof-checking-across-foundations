/-
SPDX-License-Identifier: Apache-2.0
Part of zf-wider 0.3.0. The part of zf-stages' InstallInd.lean that speaks of the condition, for the wider one; adapted there from
con-leche (github.com/leanprover/con-leche), whitepaper/Fragment at 4d39834, Apache License 2.0, a copy in zf-stages/LICENSE-con-leche.
CHANGED: the shape is the wider one; every model used on the way keeps `OneLaw`, since the block's own names are not on the list; the fields are shown
`Bounded` (`bounded_of`), which adds that a field that is a proposition by its form is one in the model.
-/
import ZfWider.InstallRead

/-!
# Installing an inductive block, part 1: the models with the former and the constructors, and the types of the block's constants

-/

namespace ZfStages.Wider
open Fragment
open ZfStages ZfStages.SetLib ZfStages.IndLib

universe u

variable {V : Type u} [IndLib V] [LevelOracle] {H : Heads}

namespace IndSpec
open ZfStages.IndSpec
open Fragment.IndSpec hiding CtxWD_append' CtxWD_append_of Fam_mem_typeU FitsVals_drop IsTy_indType MinorOk M₃ agree_M₁F agree_M₃ closedFam domsBounded_of domsBounded_of_fam
  eq_pt_of_mem_piCtx_pt fieldSet indFib_of_readers mCtors mCtors_M mInd mIndF mIndF_M mInd_M minorOk_of_fits m₃ m₃_M oneSet ordinary_univ read_recBody
  readerF reader₂ reader₃ recF_read recSet_mem ty_ctorType ty_ctorType_of type_ok_ctor type_ok_ind type_ok_indF type_ok_rec uniq_of univ_of_sort
  univ_of_sort_of wd_ctorType wd_ctorType_of wd_minorsFrom wd_recType wd_ruleType

variable {env : Env} {S : IndSpec}

variable (hpl : S.nest = none) (hs : Env.Scoped env) (m : EnvModel V env) (hok : S.Ok env)
  (hE : EnvShape H env) (hO : OneLaw H m) (hD : DeclShape H (.ind S))
include hpl hs m hok hE hO hD

omit [LevelOracle] hpl hs m hok hE hO in
/-- The former is not on the list `one` while its block is installed. -/
theorem new_envInd {c : Name} {ci : ConstInfo} {n : Nat} (hf : (S.envInd env).find? c = some ci) (h1 : H.one c n = true) :
    env.find? c = some ci := by
  rw [S.envInd_find?] at hf
  split at hf
  · rename_i h
    subst h
    rw [hD.ind_former.2.2 n] at h1
    cases h1
  · exact hf

omit [LevelOracle] hpl hok hE hD in
theorem oneLaw_transport {M' : Name → List Nat → V} (h : AgreeOn env m.M M') : OneLaw H (m.transport hs M' h) :=
  hO.of_agree (fun c hc ls => (h c hc ls).symm) fun _ _ _ hf _ => hf

/-! ## The model with the former assigned any family of types

The former's type `∀ params indices, Sort u` is inhabited by the graph
of ANY family of types of the result universe (`Sort u` denotes the
universe of types `typeU`), so the environment holding the former
has a model for each such family (`mIndF`).  In such a model the
checker's typing of the constructors reads as facts about instances of
that family, which is how the universe bound on the fields is
obtained at the one-fibre family, a family of types, and from it at
every family (`field_facts`, `bounded_of_fam`), the fact
`closedFam` consumes.  (An arbitrary family of the universe need
not be one of types, so it cannot be the former's denotation.)  Con-leche checks the constructor with the
holes in context (`nestCtors`, `Positivity.lean`) and records
`FieldsOkB` at every hole frame; the fragment gets the same from the
ordinary typing, read in these models. -/

omit hpl in
/-- **The former's type law at any family of types.** -/
theorem type_ok_indF (F : List Nat → List V → List V → V)
    (hF : ∀ ls' ps is, F ls' ps is ∈ˢ (typeU (S.u₀ ls') : V))
    (hFa : ∀ ls' ps is, IndSpec.adm (S := S) ls' (F ls' ps is) = F ls' ps is) (φ : Name → Nat) (ρ : Nat → V)
    {ls : List Level} (hls : ls.length = S.indInfo.lparams.length) :
    WellDenoted (IndSpec.M₁F (S := S) m.M F) φ ρ (S.indInfo.type.instL S.indInfo.lparams ls) ∧
    IsTy (interp (IndSpec.M₁F (S := S) m.M F) φ ρ (S.indInfo.type.instL S.indInfo.lparams ls)) ∧
    IndSpec.M₁F (S := S) m.M F S.name (ls.map (Level.eval φ)) ∈ˢ
      interp (IndSpec.M₁F (S := S) m.M F) φ ρ (S.indInfo.type.instL S.indInfo.lparams ls) := by
  obtain ⟨T, hT⟩ := hok.2.2.2.1
  simp only [indInfo] at hls ⊢
  have hsound := ((infer_sound (m := m.transport hs (IndSpec.M₁F (S := S) m.M F) (agree_M₁F hok m.M F))
    (φ := Level.substVal φ S.lparams ls) hE (oneLaw_transport hs m hO _) hT ctxTyp_nil (indType_typ hD)).wd ρ (Sat_nil _ _ _)).1
  refine ⟨(WellDenoted_instL _ _ _ _ _ _).mpr hsound, by rw [interp_instL]; exact IsTy_indType _ _ _ _,
    ?_⟩
  rw [interp_instL, (readerF hok m.M F hF hFa φ).fam, ← lparams_map_substVal hok φ hls]
  exact (readerF hok m.M F hF hFa (Level.substVal φ S.lparams ls)).famSet_mem hok.scoped
    (fun ps is _ _ => hF _ ps is) ρ

/-- **The environment with the former has a model for every family of
the universe**, the former its graph. -/
noncomputable def mIndF (F : List Nat → List V → List V → V)
    (hF : ∀ ls' ps is, F ls' ps is ∈ˢ (typeU (S.u₀ ls') : V))
    (hFa : ∀ ls' ps is, IndSpec.adm (S := S) ls' (F ls' ps is) = F ls' ps is) :
    EnvModel V (S.envInd env) where
  M := IndSpec.M₁F (S := S) m.M F
  type_ok := fun c ci hfind φ ρ ls hls => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · rename_i h
      subst h
      cases hfind
      exact type_ok_indF hs m hok hE hO hD F hF hFa φ ρ hls
    · exact (m.transport hs (IndSpec.M₁F (S := S) m.M F) (agree_M₁F hok m.M F)).type_ok c ci hfind φ ρ ls hls
  unfold := fun c ci v hfind hv φ ρ ls hls => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · cases hfind; simp [indInfo, ConstInfo.value?, ConstKind.value?] at hv
    · exact (m.transport hs (IndSpec.M₁F (S := S) m.M F) (agree_M₁F hok m.M F)).unfold c ci v hfind hv φ ρ ls hls
  rec_rules := fun c ci nP nM nMin nI rules hfind hkind rl hrl hinst cij hcij => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · cases hfind; simp [indInfo] at hkind
    · rw [S.envInd_find?] at hcij
      split at hcij
      · rename_i h
        exfalso
        have := ((hs c ci hfind).2.2 nP nM nMin nI rules hkind rl hrl).2
        rw [h, hok.freshI] at this
        simp at this
      · exact (m.transport hs (IndSpec.M₁F (S := S) m.M F) (agree_M₁F hok m.M F)).rec_rules c ci nP nM nMin nI
          rules hfind hkind rl hrl hinst cij hcij
  rec_rules_slot := fun c ci nP nM nMin nI rules hfind hkind rl hrl cij hcij => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · cases hfind; simp [indInfo] at hkind
    · rw [S.envInd_find?] at hcij
      split at hcij
      · rename_i h
        exfalso
        have := ((hs c ci hfind).2.2 nP nM nMin nI rules hkind rl hrl).2
        rw [h, hok.freshI] at this
        simp at this
      · exact (m.transport hs (IndSpec.M₁F (S := S) m.M F) (agree_M₁F hok m.M F)).rec_rules_slot c ci nP nM nMin nI
          rules hfind hkind rl hrl cij hcij
  ind_fib := fun I ci nP nI cs S' hfind hkind => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · rename_i h
      subst h
      cases hfind
      simp only [indInfo, ConstKind.induct.injEq] at hkind
      obtain ⟨rfl, rfl, -, rfl⟩ := hkind
      exact indFib_of_readers hok.scoped (fun φ => readerF hok m.M F hF hFa φ)
        fun _ ps is _ _ => hF _ ps is
    · exact (m.transport hs (IndSpec.M₁F (S := S) m.M F) (agree_M₁F hok m.M F)).ind_fib I ci nP nI cs S'
        hfind hkind
  rec_rules_k := fun c ci nP nM nMin nI rules hfind hkind rl hrl hk => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · cases hfind; simp [indInfo] at hkind
    · exact (m.transport hs (IndSpec.M₁F (S := S) m.M F) (agree_M₁F hok m.M F)).rec_rules_k c ci nP nM nMin nI rules hfind hkind rl hrl hk

omit hpl in
theorem mIndF_M (F : List Nat → List V → List V → V)
    (hF : ∀ ls' ps is, F ls' ps is ∈ˢ (typeU (S.u₀ ls') : V))
    (hFa : ∀ ls' ps is, IndSpec.adm (S := S) ls' (F ls' ps is) = F ls' ps is) :
    (mIndF hs m hok hE hO hD F hF hFa).M = IndSpec.M₁F (S := S) m.M F := rfl

omit hpl in
theorem oneLaw_mIndF (F : List Nat → List V → List V → V)
    (hF : ∀ ls' ps is, F ls' ps is ∈ˢ (typeU (S.u₀ ls') : V))
    (hFa : ∀ ls' ps is, IndSpec.adm (S := S) ls' (F ls' ps is) = F ls' ps is) :
    OneLaw H (mIndF hs m hok hE hO hD F hF hFa) :=
  hO.of_agree (fun c hc ls => (agree_M₁F hok m.M F c hc ls).symm) fun _ _ _ hf h1 => new_envInd hD hf h1

omit hpl hs hO m in
/-- A constructor's type is well-denoted at every valuation, in any
model of the environment with the former. -/
theorem wd_ctorType_of (mX : EnvModel V (S.envInd env)) (hOX : OneLaw H mX) {c : CtorSpec} (hc : c ∈ S.ctors)
    (φ : Name → Nat) (ρ : Nat → V) :
    WellDenoted mX.M φ ρ (S.ctorType c) := by
  obtain ⟨T, u, hT, -⟩ := (hok.2.2.2.2.1 c hc).1
  exact ((infer_sound (m := mX) (φ := φ) (hD.env_ind hE) hOX hT ctxTyp_nil
    (ctorType_typ hD hc)).wd ρ (Sat_nil _ _ _)).1

omit hpl hs hO m in
/-- A constructor's type is a type: the checker found it a sort. -/
theorem ty_ctorType_of (mX : EnvModel V (S.envInd env)) (hOX : OneLaw H mX) {c : CtorSpec} (hc : c ∈ S.ctors)
    (φ : Name → Nat) (ρ : Nat → V) :
    IsTy (interp mX.M φ ρ (S.ctorType c)) := by
  obtain ⟨T, u, hT, hR⟩ := (hok.2.2.2.2.1 c hc).1
  exact (type_sound mX φ (hD.env_ind hE) hOX ctxTyp_nil (ctorType_typ hD hc) hT hR).ty ρ (Sat_nil _ _ _)

/-! ## The domains met along a fitting instance are members -/

omit hpl hs hO m hok in
/-- **The checker's sort fact on a domain, read**: the domain is a well-denoted type at every satisfying
environment, a truth value where the sort is zero, and a member of the sort's set if it is a value; in any model of the
environment with the former. -/
theorem typeSem_of_sort_of (mX : EnvModel V (S.envInd env)) (hOX : OneLaw H mX) {Γ : List Expr} {A s : Expr} {v : Level}
    (hI : Infer (S.envInd env) Γ A s) (hR : Red (S.envInd env) Γ s (.sort v)) (φ : Name → Nat)
    (hΓ : CtxTyp H Γ) (hA : Typ H A) : TypeSem H mX φ Γ A v :=
  type_sound mX φ (hD.env_ind hE) hOX hΓ hA hI hR

omit hpl hs hO m hok in
/-- The sort of a field's domain bounds its set (the universe bound), for a domain that is a value,
read off the checker's sort facts at a satisfying environment, in any
model of the environment with the former. -/
theorem univ_of_sort_of (mX : EnvModel V (S.envInd env)) (hOX : OneLaw H mX) {Γ : List Expr} {A s : Expr} {v : Level}
    (hI : Infer (S.envInd env) Γ A s) (hR : Red (S.envInd env) Γ s (.sort v)) (φ : Name → Nat)
    (hΓ : CtxTyp H Γ) (hA : Val H A)
    {ρ : Nat → V} (hsat : Sat mX.M φ Γ ρ) :
    interp mX.M φ ρ A ∈ˢ (univ (Level.eval φ v) : V) :=
  mem_univ_of_mem_typeU ((typeSem_of_sort_of hE hD mX hOX hI hR φ hΓ (typ_of_val hA)).mem hA ρ hsat)

/-- **The universe bound on the fields, at every family of the result
universe**: the one-fibre family (`oneSet`, a family of types) is the
former's denotation in the model `mIndF`; the checker's sort fact on
every ordinary field, whose domain is a value above a proposition (`ordinary_val`), read
there at the values fitting the earlier fields, bounds the field's set
at that family, hence at every family (`bounded_of_fam`: no field
reads an earlier recursive field).  Con-leche:
`FieldsOkB` at every hole frame, from the holes-in-context check. -/
theorem field_facts (φ : Name → Nat) (ρ : Nat → V) {ps : List V}
    (hps : ps.length = S.nP)
    (hp : FitsVals m.M (S.ψ (S.lparams.map φ)) base S.params ps) :
    S.z (S.lparams.map φ) = false → ∀ c ∈ S.ctors, ∀ k A,
      c.fields[c.fields.length - 1 - k]? = some (.ordinary A) → k < c.fields.length →
      ∀ fs, IndSpec.FitsFields S m.M (S.lparams.map φ) (constFam (IndSpec.oneSet S (S.lparams.map φ))) ps
          (c.fields.drop (c.fields.length - k)) fs →
        interp m.M (S.ψ (S.lparams.map φ)) (consList fs (envP ps)) A ∈ˢ (univ (S.u₀ (S.lparams.map φ)) : V) ∧
        (isProp H A = true ∨ isPropParam S k A = true →
          interp m.M (S.ψ (S.lparams.map φ)) (consList fs (envP ps)) A ∈ˢ (univ 0 : V)) := by
  intro hz c hc k A hpos hk fs hfs
  -- the one-fibre family, at every level list: a family of types
  let F : List Nat → List V → List V → V := fun ls' _ _ => IndSpec.oneSet (S := S) ls'
  have hF : ∀ ls' ps' is, F ls' ps' is ∈ˢ (typeU (S.u₀ ls') : V) :=
    fun ls' _ _ => IndSpec.oneSet_mem_typeU (S := S) ls'
  have hFa : ∀ ls' ps' is, IndSpec.adm (S := S) ls' (F ls' ps' is) = F ls' ps' is := fun ls' _ _ => IndSpec.adm_oneSet (S := S) ls'
  have hFps : F (S.lparams.map φ) ps = constFam (IndSpec.oneSet (S := S) (S.lparams.map φ)) := rfl
  have R := readerF hok m.M F hF hFa φ
  have hS := hok.scoped
  -- the constructor's type is well-denoted in that model: its contexts are
  have hwd := wd_ctorType_of hok hE hD (mIndF hs m hok hE hO hD F hF hFa) (oneLaw_mIndF hs m hok hE hO hD F hF hFa) hc φ ρ
  obtain ⟨hFld, hPar⟩ := ctorType_ctx_typ hD hc
  unfold ctorType at hwd
  rw [WellDenoted_mkPis] at hwd
  obtain ⟨hctx, -⟩ := hwd
  obtain ⟨hpar, hfld⟩ := CtxWD_append' hctx
  have hp' : FitsVals (mIndF hs m hok hE hO hD F hF hFa).M φ ρ S.params ps := (R.fits_params hS).mpr hp
  have hwdF := hfld ps hp'
  have hsc := (hS.2.2.2.1 c hc).1
  -- the fields before position `k`, in scope and well-denoted; the values fit them
  have hscD : ∀ i f', (c.fields.drop (c.fields.length - k))[i]? = some f' →
      S.fieldScoped env ((c.fields.drop (c.fields.length - k)).length - 1 - i) f' := by
    intro i f' hf'
    rw [List.getElem?_drop] at hf'
    have := hsc _ f' hf'
    rwa [List.length_drop, show c.fields.length - (c.fields.length - k) - 1 - i
      = c.fields.length - 1 - (c.fields.length - k + i) by omega]
  have hwdD : CtxWD (mIndF hs m hok hE hO hD F hF hFa).M φ (consList ps ρ) (S.fieldCtx (c.fields.drop (c.fields.length - k))) := by
    rw [← S.fieldCtx_drop]; exact CtxWD_drop _ _ _ hwdF
  have hfs' : FitsVals (mIndF hs m hok hE hO hD F hF hFa).M φ (consList ps ρ) (S.fieldCtx (c.fields.drop (c.fields.length - k))) fs := by
    refine (R.fits_fieldCtx hS hpl hscD hps hp hwdD).1.mpr ?_
    rwa [hFps]
  have hl : fs.length = k := by
    have := IndSpec.FitsFields_length (S := S) m.M _ hfs
    rw [this, List.length_drop]; omega
  -- the position, and the field's own context satisfied
  have hki : c.fields.length - 1 - k + 1 = c.fields.length - k := by omega
  have hkk : c.fields.length - 1 - (c.fields.length - 1 - k) = k := by omega
  have hget : (S.fieldCtx c.fields)[c.fields.length - 1 - k]? = some A := by
    rw [S.fieldCtx_getElem?, hpos, hkk]; rfl
  have hsc' : S.fieldScoped env k (.ordinary A) := by
    have := hsc _ _ hpos
    rw [hkk] at this
    exact this
  have hfsE : FitsVals (mIndF hs m hok hE hO hD F hF hFa).M φ (consList ps ρ)
      ((S.fieldCtx c.fields).drop (c.fields.length - 1 - k + 1)) fs := by
    rw [hki, S.fieldCtx_drop]; exact hfs'
  have hsatF : Sat (mIndF hs m hok hE hO hD F hF hFa).M φ ((S.fieldCtx c.fields).drop (c.fields.length - 1 - k + 1) ++ S.params)
      (consList (fs ++ ps) ρ) := by
    refine Sat_of_fits _ _ (CtxWD_append_of _ _ hpar fun ws hws => CtxWD_drop _ _ _ (hfld ws hws)) ?_
    exact (FitsVals_append _ _ (by simp [hl, S.length_fieldCtx]; omega)).mpr ⟨hp', hfsE⟩
  -- the universe bound on the field
  have hz' : S.u₀ (S.lparams.map φ) ≠ 0 := S.u₀_ne_zero _ hz
  have hu₀ := R.u₀_eq hS.2.2.1
  have hbound : ∀ {v : Level}, S.FieldBound v → Level.eval φ v ≤ S.u₀ (S.lparams.map φ) := by
    intro v hb
    rcases hb with h | h
    · exfalso
      have := (LevelOracle.eq_iff _ _).mp h φ
      simp only [Level.eval_zero] at this
      exact hz' (by rw [hu₀, this])
    · rw [hu₀]; exact (LevelOracle.le_iff _ _).mp h φ
  obtain ⟨s, v, hI, hR, hb, -⟩ := (hok.2.2.2.2.1 c hc).2.1 _ A hget
  have hT := typeSem_of_sort_of hE hD (mIndF hs m hok hE hO hD F hF hFa) (oneLaw_mIndF hs m hok hE hO hD F hF hFa) hI hR φ
    (ctxTyp_append.2 ⟨ctxTyp_drop hFld _, hPar⟩) (hFld _ (List.mem_of_getElem? hget))
  have hread : interp (mIndF hs m hok hE hO hD F hF hFa).M φ (consList (fs ++ ps) ρ) A
      = interp m.M (S.ψ (S.lparams.map φ)) (consList fs (envP ps)) A := by
    rw [mIndF_M, consList_append, R.read hsc' (vs := fs) (ps := ps) (ρ := ρ) (by simp [hl, hps]; omega)]
  rw [← hread]
  refine ⟨univ_mono (hbound hb) (mem_univ_of_mem_typeU (hT.mem (ordinary_val hD hz hc hpos) _ hsatF)),
    fun hp => ?_⟩
  refine hT.zero ?_ (consList (fs ++ ps) ρ) hsatF
  rcases hp with hp | hp
  · exact zero_of_isProp (hD.env_ind hE) hI hR hp φ
  · cases A <;> simp only [isPropParam, Bool.and_eq_true, decide_eq_true_eq] at hp <;> try contradiction
    rename_i j
    refine zero_of_propVar hI hR ?_ φ
    have hlen : ((S.fieldCtx c.fields).drop (c.fields.length - 1 - k + 1)).length = k := by
      rw [List.length_drop, S.length_fieldCtx]; omega
    rw [List.getElem?_append_right (by rw [hlen]; exact hp.1), hlen]
    have h2 := hp.2
    split at h2
    · assumption
    · cases h2

/-- The fields satisfy `Bounded` at fitting parameters. -/
theorem bounded_of (φ : Name → Nat) (ρ : Nat → V) {ps : List V} (hps : ps.length = S.nP)
    (hp : FitsVals m.M (S.ψ (S.lparams.map φ)) base S.params ps) : IndSpec.Bounded S m.M (S.lparams.map φ) ps :=
  IndSpec.bounded_of_fam S m.M _ hD.ind_block (fun c hc => (hok.scoped.2.2.2.1 c hc).2.1) (IndSpec.oneVal_mem_adm (S := S) _)
    fun hz c hc k A hf hk fs hfs => (field_facts hpl hs m hok hE hO hD φ ρ hps hp hz c hc k A hf hk fs hfs).imp id fun h h1 => h (.inl h1)

/-- In a block of the list `one` every field is a proof at fitting parameters. -/
theorem allProofs_of (hP : ProofBlock H S) (φ : Name → Nat) (hz : S.z (S.lparams.map φ) = false) {ps : List V} (hps : ps.length = S.nP)
    (hp : FitsVals m.M (S.ψ (S.lparams.map φ)) base S.params ps) : AllProofs S m.M (S.lparams.map φ) ps := by
  intro c hc k f hf hk
  have hP' := proofField_of_getElem? (hP c hc) hf
  rw [show c.fields.length - 1 - (c.fields.length - 1 - k) = k by omega] at hP'
  obtain ⟨A, rfl, hA⟩ : ∃ A, f = .ordinary A ∧ (isProp H A = true ∨ isPropParam S k A = true) := by
    cases f with
    | ordinary A => exact ⟨A, rfl, hP'⟩
    | _ => exact hP'.elim
  exact ⟨A, rfl, IndSpec.proofField_of_fam S m.M _ (fun c hc => (hok.scoped.2.2.2.1 c hc).2.1) (IndSpec.oneVal_mem_adm (S := S) _) hz hc hf hk
    fun fs hfs => (field_facts hpl hs m hok hE hO hD φ base hps hp hz c hc k A hf hk fs hfs).2 hA⟩

/-! ## The model of the environment with the former, at the final assignment -/

omit hpl in
/-- **The former's type law**: its type is a well-denoted type and its
set is a member: the fibres are types (`Fam_mem_typeU`). -/
theorem type_ok_ind (φ : Name → Nat) (ρ : Nat → V) {ls : List Level}
    (hls : ls.length = S.indInfo.lparams.length) :
    WellDenoted (IndSpec.M₃ (S := S) m.M) φ ρ (S.indInfo.type.instL S.indInfo.lparams ls) ∧
    IsTy (interp (IndSpec.M₃ (S := S) m.M) φ ρ (S.indInfo.type.instL S.indInfo.lparams ls)) ∧
    IndSpec.M₃ (S := S) m.M S.name (ls.map (Level.eval φ)) ∈ˢ
      interp (IndSpec.M₃ (S := S) m.M) φ ρ (S.indInfo.type.instL S.indInfo.lparams ls) := by
  obtain ⟨T, hT⟩ := hok.2.2.2.1
  simp only [indInfo] at hls ⊢
  have hsound := ((infer_sound (m := m₃ hs m hok) (φ := Level.substVal φ S.lparams ls) hE (oneLaw_transport hs m hO _) hT ctxTyp_nil
    (indType_typ hD)).wd ρ (Sat_nil _ _ _)).1
  rw [m₃_M] at hsound
  refine ⟨(WellDenoted_instL _ _ _ _ _ _).mpr hsound, by rw [interp_instL]; exact IsTy_indType _ _ _ _,
    ?_⟩
  rw [interp_instL, (reader₃ hok m.M φ).R.fam, ← lparams_map_substVal hok φ hls]
  exact (reader₃ hok m.M (Level.substVal φ S.lparams ls)).R.famSet_mem hok.scoped
    (fun ps is _ _ => IndSpec.Fam_mem_typeU (S := S) m.M _ ps is) ρ

/-- The environment with the former has a model at the final
assignment. -/
noncomputable def mInd : EnvModel V (S.envInd env) where
  M := IndSpec.M₃ (S := S) m.M
  type_ok := fun c ci hfind φ ρ ls hls => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · rename_i h
      subst h
      cases hfind
      exact type_ok_ind hs m hok hE hO hD φ ρ hls
    · exact (m₃ hs m hok).type_ok c ci hfind φ ρ ls hls
  unfold := fun c ci v hfind hv φ ρ ls hls => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · cases hfind; simp [indInfo, ConstInfo.value?, ConstKind.value?] at hv
    · exact (m₃ hs m hok).unfold c ci v hfind hv φ ρ ls hls
  rec_rules := fun c ci nP nM nMin nI rules hfind hkind rl hrl hinst cij hcij => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · cases hfind; simp [indInfo] at hkind
    · rw [S.envInd_find?] at hcij
      split at hcij
      · rename_i h
        -- the constructor of a stored rule is stored, so it is not the fresh former
        exfalso
        have := ((hs c ci hfind).2.2 nP nM nMin nI rules hkind rl hrl).2
        rw [h, hok.freshI] at this
        simp at this
      · exact (m₃ hs m hok).rec_rules c ci nP nM nMin nI rules hfind hkind rl hrl hinst cij hcij
  rec_rules_slot := fun c ci nP nM nMin nI rules hfind hkind rl hrl cij hcij => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · cases hfind; simp [indInfo] at hkind
    · rw [S.envInd_find?] at hcij
      split at hcij
      · rename_i h
        -- the constructor of a stored rule is stored, so it is not the fresh former
        exfalso
        have := ((hs c ci hfind).2.2 nP nM nMin nI rules hkind rl hrl).2
        rw [h, hok.freshI] at this
        simp at this
      · exact (m₃ hs m hok).rec_rules_slot c ci nP nM nMin nI rules hfind hkind rl hrl cij hcij
  ind_fib := fun I ci nP nI cs S' hfind hkind => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · rename_i h
      subst h
      cases hfind
      simp only [indInfo, ConstKind.induct.injEq] at hkind
      obtain ⟨rfl, rfl, -, rfl⟩ := hkind
      exact indFib_of_readers hok.scoped
        (fun φ => (reader₃ hok m.M φ).R)
        fun _ ps is _ _ => IndSpec.Fam_mem_typeU (S := S) m.M _ ps is
    · exact (m₃ hs m hok).ind_fib I ci nP nI cs S' hfind hkind
  rec_rules_k := fun c ci nP nM nMin nI rules hfind hkind rl hrl hk => by
    rw [S.envInd_find?] at hfind
    split at hfind
    · cases hfind; simp [indInfo] at hkind
    · exact (m₃ hs m hok).rec_rules_k c ci nP nM nMin nI rules hfind hkind rl hrl hk

omit hpl in
theorem mInd_M : (mInd hs m hok hE hO hD).M = IndSpec.M₃ (S := S) m.M := rfl

omit hpl in
theorem oneLaw_mInd : OneLaw H (mInd hs m hok hE hO hD) :=
  hO.of_agree (fun c hc ls => (agree_M₃ hok m.M c hc ls).symm) fun _ _ _ hf h1 => new_envInd hD hf h1

omit hpl in
/-- A constructor's type is well-denoted at every valuation. -/
theorem wd_ctorType {c : CtorSpec} (hc : c ∈ S.ctors) (φ : Name → Nat) (ρ : Nat → V) :
    WellDenoted (IndSpec.M₃ (S := S) m.M) φ ρ (S.ctorType c) :=
  wd_ctorType_of hok hE hD (mInd hs m hok hE hO hD) (oneLaw_mInd hs m hok hE hO hD) hc φ ρ

omit hpl in
/-- A constructor's type is a type in the final model. -/
theorem ty_ctorType {c : CtorSpec} (hc : c ∈ S.ctors) (φ : Name → Nat) (ρ : Nat → V) :
    IsTy (interp (IndSpec.M₃ (S := S) m.M) φ ρ (S.ctorType c)) :=
  ty_ctorType_of hok hE hD (mInd hs m hok hE hO hD) (oneLaw_mInd hs m hok hE hO hD) hc φ ρ

omit hpl in
/-- The checker's sort fact on a domain in the final model. -/
theorem typeSem_of_sort {Γ : List Expr} {A s : Expr} {v : Level}
    (hI : Infer (S.envInd env) Γ A s) (hR : Red (S.envInd env) Γ s (.sort v)) (φ : Name → Nat)
    (hΓ : CtxTyp H Γ) (hA : Typ H A) : TypeSem H (mInd hs m hok hE hO hD) φ Γ A v :=
  typeSem_of_sort_of hE hD (mInd hs m hok hE hO hD) (oneLaw_mInd hs m hok hE hO hD) hI hR φ hΓ hA

omit hpl in
/-- The universe bound in the final model, for a domain that is a value. -/
theorem univ_of_sort {Γ : List Expr} {A s : Expr} {v : Level}
    (hI : Infer (S.envInd env) Γ A s) (hR : Red (S.envInd env) Γ s (.sort v)) (φ : Name → Nat)
    (hΓ : CtxTyp H Γ) (hA : Val H A)
    {ρ : Nat → V} (hsat : Sat (IndSpec.M₃ (S := S) m.M) φ Γ ρ) :
    interp (IndSpec.M₃ (S := S) m.M) φ ρ A ∈ˢ (univ (Level.eval φ v) : V) :=
  univ_of_sort_of hE hD (mInd hs m hok hE hO hD) (oneLaw_mInd hs m hok hE hO hD) hI hR φ hΓ hA hsat

/-! ## Uniqueness of decodings under the subsingleton criterion -/

/-- An ordinary field's set at fitting fields, and the checker's criteria on its sort: the set is in the universe its
sort names if the domain is a value, and a truth value where that sort is zero whatever the domain is. -/
theorem ordinary_univ (φ : Name → Nat) (ρ : Nat → V) {ps : List V}
    (hps : ps.length = S.nP)
    (hp : FitsVals m.M (S.ψ (S.lparams.map φ)) base S.params ps) {c : CtorSpec} (hc : c ∈ S.ctors)
    {fs : List V} (hfit : IndSpec.FitsFields (S := S) m.M (S.lparams.map φ) (IndSpec.Fam (S := S) m.M (S.lparams.map φ) ps) ps c.fields fs) {k : Nat} {A : Expr}
    (hpos : c.fields[c.fields.length - 1 - k]? = some (.ordinary A)) (hk : k < c.fields.length) :
    ∃ v : Level, S.FieldBound v ∧ S.SubsingletonField v (c.fields.length - 1 - k) c.idx ∧
      (Val H A → interp m.M (S.ψ (S.lparams.map φ)) (consList (earlier fs k) (envP ps)) A ∈ˢ
        (univ (Level.eval φ v) : V)) ∧
      (Level.eval φ v = 0 → interp m.M (S.ψ (S.lparams.map φ)) (consList (earlier fs k) (envP ps)) A ∈ˢ
        (univ 0 : V)) := by
  have R := (reader₃ hok m.M φ).R
  obtain ⟨hFld, hPar⟩ := ctorType_ctx_typ hD hc
  have hS := hok.scoped
  have hwd := wd_ctorType hs m hok hE hO hD hc φ ρ
  unfold ctorType at hwd
  rw [WellDenoted_mkPis] at hwd
  obtain ⟨hctx, -⟩ := hwd
  obtain ⟨hpar, hfld⟩ := CtxWD_append' hctx
  have hp' : FitsVals (IndSpec.M₃ (S := S) m.M) φ ρ S.params ps := (R.fits_params hS).mpr hp
  have hwdF := hfld ps hp'
  have hsc := (hS.2.2.2.1 c hc).1
  have hfs := (R.fits_fieldCtx hS hpl hsc hps hp hwdF (vs := fs)).1.mpr hfit
  have hl := IndSpec.FitsFields_length (S := S) m.M _ hfit
  have hki : c.fields.length - 1 - k + 1 = c.fields.length - k := by omega
  have hkk : c.fields.length - 1 - (c.fields.length - 1 - k) = k := by omega
  have hget : (S.fieldCtx c.fields)[c.fields.length - 1 - k]? = some A := by
    rw [S.fieldCtx_getElem?, hpos, hkk]; rfl
  have hsc' : S.fieldScoped env k (.ordinary A) := by
    have := hsc _ _ hpos
    rw [hkk] at this
    exact this
  have hearlier : earlier fs k = fs.drop (c.fields.length - 1 - k + 1) := by
    rw [earlier, hl, hki]
  have hel : (earlier fs k).length = k := by simp [earlier, hl]; omega
  have hfsE : FitsVals (IndSpec.M₃ (S := S) m.M) φ (consList ps ρ)
      ((S.fieldCtx c.fields).drop (c.fields.length - 1 - k + 1)) (earlier fs k) := by
    rw [hearlier]; exact FitsVals_drop _ _ _ hfs
  have hsatF : Sat (IndSpec.M₃ (S := S) m.M) φ ((S.fieldCtx c.fields).drop (c.fields.length - 1 - k + 1) ++ S.params)
      (consList (earlier fs k ++ ps) ρ) := by
    refine Sat_of_fits _ _ (CtxWD_append_of _ _ hpar fun ws hws => CtxWD_drop _ _ _ (hfld ws hws)) ?_
    exact (FitsVals_append _ _ (by simp [hel, S.length_fieldCtx]; omega)).mpr ⟨hp', hfsE⟩
  obtain ⟨s, v, hI, hR, hb, hsub⟩ := (hok.2.2.2.2.1 c hc).2.1 _ A hget
  have hT := typeSem_of_sort hs m hok hE hO hD hI hR φ (ctxTyp_append.2 ⟨ctxTyp_drop hFld _, hPar⟩)
    (hFld _ (List.mem_of_getElem? hget))
  have hread : interp (IndSpec.M₃ (S := S) m.M) φ (consList (earlier fs k ++ ps) ρ) A
      = interp m.M (S.ψ (S.lparams.map φ)) (consList (earlier fs k) (envP ps)) A := by
    rw [consList_append, R.read hsc' (vs := earlier fs k) (ps := ps) (ρ := ρ) (by simp [hel, hps]; omega)]
  rw [← hread]
  exact ⟨v, hb, hsub, fun hA => mem_univ_of_mem_typeU (hT.mem hA _ hsatF), fun h0 => hT.zero h0 _ hsatF⟩

/-- **Uniqueness of decodings** under the subsingleton
criterion: at a proposition with a large eliminator the checker admits
at most one constructor, every field of which is a proposition or one
of the indices. -/
theorem uniq_of (φ : Name → Nat) (hz : S.z (S.lparams.map φ) = true)
    (hlarge : S.large = true) :
    IndSpec.Uniq (S := S) m.M (S.lparams.map φ) := by
  have hnp : ¬ S.NeverProp := fun h => by
    have := (LevelOracle.le_iff _ _).mp h (S.ψ (S.lparams.map φ))
    simp only [Level.eval_succ, Level.eval_zero] at this
    have h0 := (S.z_iff _).mp hz
    unfold u₀ at h0
    omega
  refine IndSpec.uniq_of_subsingleton (S := S) m.M _ ⟨hok.2.2.2.2.2.1 hlarge hnp, ?_⟩
  intro c hc ps hp fs hfit k hk
  have hps : ps.length = S.nP := by have := FitsVals_length _ _ hp; simpa [nP] using this
  obtain ⟨f, hpos⟩ : ∃ f, c.fields[c.fields.length - 1 - k]? = some f :=
    ⟨_, List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩⟩
  have hget := IndSpec.FitsFields_get (S := S) m.M _ hfit hpos hk
  cases f with
  | container =>
    have := (hok.scoped.2.2.2.1 c hc).1 _ _ hpos
    simp [fieldScoped, hpl] at this
  | reflexive tele es =>
    left
    simp only [fieldSet] at hget
    exact eq_pt_of_mem_piCtx_pt _ _
      (fun _ _ hy => eq_pt_of_mem_univ_zero (IndSpec.fibre_mem_univ_zero (S := S) _ (IndSpec.Fam_inUniv (S := S) m.M _ ps) hz _)
        (IndSpec.reflBody_sub (S := S) _ _ _ _ hy))
      hget
  | ordinary A =>
    obtain ⟨v, -, hsub, -, hmem⟩ := ordinary_univ hpl hs m hok hE hO hD φ base hps hp hc hfit hpos hk
    rcases hsub hlarge hnp with hv | hidx
    · left
      have := (LevelOracle.eq_iff _ _).mp hv φ
      simp only [Level.eval_zero] at this
      simp only [fieldSet] at hget
      exact eq_pt_of_mem_univ_zero (hmem this) hget
    · right; exact hidx

/-! ## The constructors' type laws and the model with the constructors -/

/-- **A constructor's type law.** -/
theorem type_ok_ctor {j : Nat} {c : CtorSpec} (hc : S.ctors[j]? = some c) (φ : Name → Nat)
    (ρ : Nat → V) {ls : List Level} (hls : ls.length = (S.ctorInfo c).lparams.length) :
    WellDenoted (IndSpec.M₃ (S := S) m.M) φ ρ ((S.ctorInfo c).type.instL (S.ctorInfo c).lparams ls) ∧
    IsTy (interp (IndSpec.M₃ (S := S) m.M) φ ρ ((S.ctorInfo c).type.instL (S.ctorInfo c).lparams ls)) ∧
    IndSpec.M₃ (S := S) m.M c.name (ls.map (Level.eval φ)) ∈ˢ
      interp (IndSpec.M₃ (S := S) m.M) φ ρ ((S.ctorInfo c).type.instL (S.ctorInfo c).lparams ls) := by
  simp only [ctorInfo] at hls ⊢
  have hcm : c ∈ S.ctors := List.mem_of_getElem? hc
  -- the checker found it a sort
  have hIsTy : IsTy (interp (IndSpec.M₃ (S := S) m.M) (Level.substVal φ S.lparams ls) ρ (S.ctorType c)) :=
    ty_ctorType_of hok hE hD (mInd hs m hok hE hO hD) (oneLaw_mInd hs m hok hE hO hD) hcm _ ρ
  refine ⟨(WellDenoted_instL _ _ _ _ _ _).mpr (wd_ctorType hs m hok hE hO hD hcm _ ρ),
    by rw [interp_instL]; exact hIsTy, ?_⟩
  rw [interp_instL, (reader₃ hok m.M φ).ctor j c hc, ← lparams_map_substVal hok φ hls]
  exact IndSpec.ctorSet_mem hok.scoped (reader₃ hok m.M (Level.substVal φ S.lparams ls)) hok.freshI hc
    (wd_ctorType hs m hok hE hO hD hcm _ ρ) hIsTy hpl
    fun ps hp => bounded_of hpl hs m hok hE hO hD _ ρ (by have := FitsVals_length _ _ hp; simpa [nP] using this) hp

/-- The environment with the former and the constructors has a model
at the final assignment. -/
noncomputable def mCtors : EnvModel V (S.envCtors env) where
  M := IndSpec.M₃ (S := S) m.M
  type_ok := fun c ci hfind φ ρ ls hls => by
    rw [S.envCtors_find? env hok.nodup_ctors] at hfind
    split at hfind
    · rename_i j c' hco
      cases hfind
      obtain ⟨hc', rfl⟩ := S.ctorOf?_some hco
      exact type_ok_ctor hpl hs m hok hE hO hD hc' φ ρ hls
    · exact (mInd hs m hok hE hO hD).type_ok c ci hfind φ ρ ls hls
  unfold := fun c ci v hfind hv φ ρ ls hls => by
    rw [S.envCtors_find? env hok.nodup_ctors] at hfind
    split at hfind
    · cases hfind; simp [ctorInfo, ConstInfo.value?, ConstKind.value?] at hv
    · exact (mInd hs m hok hE hO hD).unfold c ci v hfind hv φ ρ ls hls
  rec_rules := fun c ci nP nM nMin nI rules hfind hkind rl hrl hinst cij hcij => by
    rw [S.envCtors_find? env hok.nodup_ctors] at hfind
    split at hfind
    · cases hfind; simp [ctorInfo] at hkind
    · rw [S.envCtors_find? env hok.nodup_ctors] at hcij
      -- a stored rule's constructor is stored in `env`, so it is not one of the new ones
      have hstored : ((S.envInd env).find? rl.ctor).isSome := by
        rw [S.envInd_find?] at hfind ⊢
        split at hfind
        · cases hfind; simp [indInfo] at hkind
        · have := ((hs c ci hfind).2.2 nP nM nMin nI rules hkind rl hrl).2
          split
          · simp
          · exact this
      have hnone : S.ctorOf? rl.ctor = none := by
        apply S.ctorOf?_none
        intro c' hc' h
        rw [S.envInd_find?] at hstored
        split at hstored
        · rename_i h'
          rw [h'] at h
          exact hok.name_not_mem (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c', hc', h⟩))
        · rw [← h, hok.fresh _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_map.mpr ⟨c', hc', rfl⟩)))] at hstored
          simp at hstored
      rw [hnone] at hcij
      exact (mInd hs m hok hE hO hD).rec_rules c ci nP nM nMin nI rules hfind hkind rl hrl hinst cij hcij
  rec_rules_slot := fun c ci nP nM nMin nI rules hfind hkind rl hrl cij hcij => by
    rw [S.envCtors_find? env hok.nodup_ctors] at hfind
    split at hfind
    · cases hfind; simp [ctorInfo] at hkind
    · rw [S.envCtors_find? env hok.nodup_ctors] at hcij
      -- a stored rule's constructor is stored in `env`, so it is not one of the new ones
      have hstored : ((S.envInd env).find? rl.ctor).isSome := by
        rw [S.envInd_find?] at hfind ⊢
        split at hfind
        · cases hfind; simp [indInfo] at hkind
        · have := ((hs c ci hfind).2.2 nP nM nMin nI rules hkind rl hrl).2
          split
          · simp
          · exact this
      have hnone : S.ctorOf? rl.ctor = none := by
        apply S.ctorOf?_none
        intro c' hc' h
        rw [S.envInd_find?] at hstored
        split at hstored
        · rename_i h'
          rw [h'] at h
          exact hok.name_not_mem (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨c', hc', h⟩))
        · rw [← h, hok.fresh _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_map.mpr ⟨c', hc', rfl⟩)))] at hstored
          simp at hstored
      rw [hnone] at hcij
      exact (mInd hs m hok hE hO hD).rec_rules_slot c ci nP nM nMin nI rules hfind hkind rl hrl cij hcij
  ind_fib := fun I ci nP nI cs S' hfind hkind => by
    rw [S.envCtors_find? env hok.nodup_ctors] at hfind
    split at hfind
    · cases hfind; simp [ctorInfo] at hkind
    · exact (mInd hs m hok hE hO hD).ind_fib I ci nP nI cs S' hfind hkind
  rec_rules_k := fun c ci nP nM nMin nI rules hfind hkind rl hrl hk => by
    rw [S.envCtors_find? env hok.nodup_ctors] at hfind
    split at hfind
    · cases hfind; simp [ctorInfo] at hkind
    · exact (mInd hs m hok hE hO hD).rec_rules_k c ci nP nM nMin nI rules hfind hkind rl hrl hk

theorem mCtors_M : (mCtors hpl hs m hok hE hO hD).M = IndSpec.M₃ (S := S) m.M := rfl

omit hpl hs hO m hE in
/-- No name of the block's is on the list `one` while the block is installed. -/
theorem new_envCtors {c : Name} {ci : ConstInfo} {n : Nat} (hf : (S.envCtors env).find? c = some ci) (h1 : H.one c n = true) :
    env.find? c = some ci := by
  rw [S.envCtors_find? env hok.nodup_ctors] at hf
  split at hf
  · rename_i j c' hco
    obtain ⟨hc', rfl⟩ := S.ctorOf?_some hco
    rw [(hD.ind_ctor (List.mem_of_getElem? hc')).2.2 n] at h1
    cases h1
  · exact new_envInd hD hf h1

theorem oneLaw_mCtors : OneLaw H (mCtors hpl hs m hok hE hO hD) :=
  hO.of_agree (fun c hc ls => (agree_M₃ hok m.M c hc ls).symm) fun _ _ _ hf h1 => new_envCtors hok hD hf h1

/-- The recursor's type is well-denoted at every valuation. -/
theorem wd_recType (φ : Name → Nat) (ρ : Nat → V) :
    WellDenoted (IndSpec.M₃ (S := S) m.M) φ ρ S.recType := by
  obtain ⟨T, hT⟩ := hok.2.2.2.2.2.2
  have := ((infer_sound (m := mCtors hpl hs m hok hE hO hD) (φ := φ) (hD.env_ctors hE) (oneLaw_mCtors hpl hs m hok hE hO hD) hT
    ctxTyp_nil (recType_typ hD)).wd ρ (Sat_nil _ _ _)).1
  rwa [mCtors_M] at this

/-- A rule's type is well-denoted at every valuation. -/
theorem wd_ruleType {c : CtorSpec} (hc : c ∈ S.ctors) (φ : Name → Nat) (ρ : Nat → V) :
    WellDenoted (IndSpec.M₃ (S := S) m.M) φ ρ (S.ruleType c) := by
  obtain ⟨T, hT⟩ := (hok.2.2.2.2.1 c hc).2.2.2
  have := ((infer_sound (m := mCtors hpl hs m hok hE hO hD) (φ := φ) (hD.env_ctors hE) (oneLaw_mCtors hpl hs m hok hE hO hD) hT
    ctxTyp_nil (ruleType_typ hD hc)).wd ρ (Sat_nil _ _ _)).1
  rwa [mCtors_M] at this

/-! ## The recursor's type law -/

/-- **The minors' typing gives `MinorOk`** for every constructor, from
the minors fitting their context, and the minor's application chain
along the fields and hypotheses is well-formed. -/
theorem minorOk_of_fits (φr : Name → Nat) (ρ : Nat → V)
    {ps : List V} (hps : ps.length = S.nP)
    (hp : FitsVals m.M (S.ψ (S.lparams.map φr)) base S.params ps) {m' : V}
    (hm : m' ∈ˢ interp (IndSpec.M₃ (S := S) m.M) φr (consList ps ρ) S.motiveTy) {mins : List V}
    (hmins : mins.length = S.n)
    (hmn : FitsVals (IndSpec.M₃ (S := S) m.M) φr (cons m' (consList ps ρ)) S.minorsCtx mins) :
    ∀ j c, S.ctors[j]? = some c →
      ∀ fs, IndSpec.FitsFields (S := S) m.M (S.lparams.map φr) (IndSpec.Fam (S := S) m.M (S.lparams.map φr) ps) ps c.fields fs →
        ∀ ihs, ListRel (IndSpec.IhTyped (S := S) m.M (S.lparams.map φr) ps m' fs) c.recFields ihs →
          appList (IndSpec.minorAt (S := S) mins j) (fs.reverse ++ ihs) ∈ˢ
            appList m' ((IndSpec.idxVals (S := S) m.M (S.lparams.map φr) (consList fs (envP ps)) c.idx).reverse ++
              [IndSpec.ctorVal (S := S) (S.lparams.map φr) j fs]) ∧
          SpineOk (IndSpec.minorAt (S := S) mins j) (fs.reverse ++ ihs) := by
  intro j c hc
  have hS := hok.scoped
  have R₃ := reader₃ hok m.M φr
  have hcm : c ∈ S.ctors := List.mem_of_getElem? hc
  have hj : j < S.n := (List.getElem?_eq_some_iff.mp hc).1
  rw [minorsCtx_eq] at hmn
  have hmem := IndSpec.fits_minorsFrom (S := S) S.ctors 0 _ mins hmn j c hc
  rw [Nat.zero_add] at hmem
  have hminsE : (mins.drop (S.n - j)).length = j := by simp [hmins]; omega
  have hidx := R₃.R.idxFit_of_wd hS hcm (wd_ctorType hs m hok hE hO hD hcm φr ρ)
    (ty_ctorType hs m hok hE hO hD hcm φr ρ) hpl hps hp
  -- the minor's type is well-denoted: an entry of the recursor's context
  have hwm : WellDenoted (IndSpec.M₃ (S := S) m.M) φr (consList (mins.drop (S.n - j)) (cons m' (consList ps ρ)))
      (S.minorTy c j) := by
    have hrec := wd_recType hpl hs m hok hE hO hD φr ρ
    rw [recType_eq, WellDenoted_mkPis] at hrec
    have h1 := (CtxWD_append' (Γ := S.famVars (S.n + 1) :: S.indicesAt (S.n + 1) ++ S.minorsCtx ++
      [S.motiveTy]) (Δ := S.params) hrec.1).2 ps ((R₃.R.fits_params hS).mpr hp)
    have h2 := (CtxWD_append' (Γ := S.famVars (S.n + 1) :: S.indicesAt (S.n + 1) ++ S.minorsCtx)
      (Δ := [S.motiveTy]) h1).2 [m'] ⟨trivial, by simpa using hm⟩
    have h3 := (CtxWD_append' (Γ := S.famVars (S.n + 1) :: S.indicesAt (S.n + 1))
      (Δ := S.minorsCtx) h2).1
    rw [minorsCtx_eq] at h3
    have := (wd_minorsFrom (S := S) (M' := IndSpec.M₃ (S := S) m.M) (φ' := φr) S.ctors 0 _ mins h3 hmn j c hc).1
    simpa [n] using this
  exact R₃.minorOk hS hpl hok.freshI hc hminsE hps hp hidx.1 hmem hwm

/-- **The recursor's set is in the recursor's type.** -/
theorem recSet_mem (φ : Name → Nat) (ρ : Nat → V) {lsr : List Level}
    (hlsr : lsr.length = S.recLparams.length) :
    IndSpec.recSet (S := S) m.M (lsr.map (Level.eval φ)) ∈ˢ
      interp (IndSpec.M₃ (S := S) m.M) (Level.substVal φ S.recLparams lsr) ρ S.recType := by
  have hS := hok.scoped
  have hagr := recAgree_of (S := S) φ hlsr
  have hval : ∀ n ∈ S.lparams, valOf S.recLparams (lsr.map (Level.eval φ)) n
      = Level.substVal φ S.recLparams lsr n :=
    fun n hn => recVal_agree φ hlsr n (S.lparams_sub_recLparams hn)
  have hls := block_levels_eq (S := S) φ hlsr
  have R₃ := reader₃ hok m.M (Level.substVal φ S.recLparams lsr)
  have R₂ := reader₂ hok m.M (Level.substVal φ S.recLparams lsr) hval
  have hwdC : ∀ c ∈ S.ctors, ∀ ps, ps.length = S.nP →
      FitsVals m.M (S.ψ (S.lparams.map (Level.substVal φ S.recLparams lsr))) base S.params ps →
      CtxWD (IndSpec.M₃ (S := S) m.M) (Level.substVal φ S.recLparams lsr) (consList ps ρ) (S.fieldCtx c.fields) :=
    fun c hc ps hps hp => (R₃.R.idxFit_of_wd hS hc (wd_ctorType hs m hok hE hO hD hc _ ρ) (ty_ctorType hs m hok hE hO hD hc _ ρ) hpl hps hp).1
  have hagree := R₂.agree_recCtx hS R₃ hagr hpl hok.freshI base ρ hwdC
  rw [recType_eq, interp_mkPis]
  show lamCtx (IndSpec.M₂ (S := S) m.M) (valOf S.recLparams (lsr.map (Level.eval φ))) base S.recCtx
      (fun ρ' => if S.qv (valOf S.recLparams (lsr.map (Level.eval φ))) then pt else
        IndSpec.recSem (S := S) m.M (S.lparams.map (valOf S.recLparams (lsr.map (Level.eval φ))))
          (readEnv S.nP (shiftE (1 + S.nI + S.n + 1) 0 ρ')) (ρ' (1 + S.nI + S.n))
          (readEnv S.n (shiftE (1 + S.nI) 0 ρ')) (readEnv S.nI (shiftE 1 0 ρ')) (ρ' 0)) ∈ˢ _
  rw [hls, hagr.q_holds]
  rw [lamCtx_congr₂ hagree (G := fun ρ' => if S.qv (Level.substVal φ S.recLparams lsr) then pt else
      IndSpec.recSem (S := S) m.M (S.lparams.map (Level.substVal φ S.recLparams lsr))
        (readEnv S.nP (shiftE (1 + S.nI + S.n + 1) 0 ρ')) (ρ' (1 + S.nI + S.n))
        (readEnv S.n (shiftE (1 + S.nI) 0 ρ')) (readEnv S.nI (shiftE 1 0 ρ')) (ρ' 0))
    fun vs hvs => by
      obtain ⟨t, is, mins, m', ps, rfl, hi, hmins, hps⟩ := IndSpec.fits_recCtx_split (S := S) hvs
      rw [recF_read S m.M _ hi hmins hps, recF_read S m.M _ hi hmins hps]]
  -- the motive's fibres over the family are types of the elimination universe
  have hmoT : ∀ ps m' (ρ' : Nat → V), ps.length = S.nP →
      FitsVals m.M (S.ψ (S.lparams.map (Level.substVal φ S.recLparams lsr))) base S.params ps →
      m' ∈ˢ interp (IndSpec.M₃ (S := S) m.M) (Level.substVal φ S.recLparams lsr) (consList ps ρ') S.motiveTy →
      ∀ is t, t ∈ˢ IndSpec.Fam (S := S) m.M (S.lparams.map (Level.substVal φ S.recLparams lsr)) ps is →
        appList m' (is.reverse ++ [t]) ∈ˢ
          (typeU (Level.eval (Level.substVal φ S.recLparams lsr) S.ℓ) : V) := by
    intro ps m' _ hps hp hm is t ht
    refine R₃.R.motiveOk_of_mem hS hps hp hm is
      (IndSpec.idx_fits_of_mem_Fam (S := S) m.M _ ?_ ht) t ht
    intro j c hc fs hfit
    have hcm : c ∈ S.ctors := List.mem_of_getElem? hc
    exact ((R₃.R.idxFit_of_wd hS hcm (wd_ctorType hs m hok hE hO hD hcm _ ρ)
      (ty_ctorType hs m hok hE hO hD hcm _ ρ) hpl hps hp).2 fs hfit).2.2
  refine lamCtx_mem_piCtx_if _ _ (interp_bddCtx ..) ?_ ?_ ?_
  · intro hq vs hvs
    obtain ⟨t, is, mins, m', ps, rfl, hi, hmins, hps⟩ := IndSpec.fits_recCtx_split (S := S) hvs
    obtain ⟨hp, hm, hmn, his, ht⟩ := (R₃.R.fits_recCtx_iff hS hi hmins hps).mp hvs
    rw [recF_read S m.M _ hi hmins hps, read_recBody S _ _ hi hmins]
    have hu : IndSpec.Uniq (S := S) m.M (S.lparams.map (Level.substVal φ S.recLparams lsr)) :=
      fun hz => uniq_of hpl hs m hok hE hO hD _ hz (large_of_q_false hq) hz
    exact IndSpec.recSem_mem (S := S) m.M _ hu hp m' mins
      (fun j c hc fs hfit ihs hihs => (minorOk_of_fits hpl hs m hok hE hO hD _ ρ hps hp hm hmins hmn j c hc fs hfit ihs hihs).1)
      (fun is t ht => IsTy_of_mem_typeU (hmoT ps m' _ hps hp hm is t ht)) ht
  · intro hq vs hvs
    obtain ⟨t, is, mins, m', ps, rfl, hi, hmins, hps⟩ := IndSpec.fits_recCtx_split (S := S) hvs
    obtain ⟨hp, hm, hmn, his, ht⟩ := (R₃.R.fits_recCtx_iff hS hi hmins hps).mp hvs
    rw [read_recBody S _ _ hi hmins]
    -- into `Prop` the motive's fibres are truth values, and inhabited
    have hz := S.q_holds (Level.substVal φ S.recLparams lsr)
    rw [hq, Bool.true_eq, beq_iff_eq] at hz
    have hmo : ∀ is t, t ∈ˢ IndSpec.Fam (S := S) m.M (S.lparams.map (Level.substVal φ S.recLparams lsr)) ps is →
        appList m' (is.reverse ++ [t]) ∈ˢ (univ 0 : V) := fun is t ht => by
      rw [← mem_typeU_zero, ← hz]; exact hmoT ps m' _ hps hp hm is t ht
    obtain ⟨v, hv⟩ := IndSpec.motive_inhabited (S := S) m.M _ m' mins
      (fun j c hc fs hfit ihs hihs => (minorOk_of_fits hpl hs m hok hE hO hD _ ρ hps hp hm hmins hmn j c hc fs hfit ihs hihs).1)
      (fun is t ht => Or.inl (hmo is t ht)) ht
    rw [← eq_pt_of_mem_univ_zero (hmo is t ht) hv]
    exact hv
  · intro vs hvs
    obtain ⟨t, is, mins, m', ps, rfl, hi, hmins, hps⟩ := IndSpec.fits_recCtx_split (S := S) hvs
    obtain ⟨hp, hm, hmn, his, ht⟩ := (R₃.R.fits_recCtx_iff hS hi hmins hps).mp hvs
    rw [read_recBody S _ _ hi hmins]
    exact IsTy_of_mem_typeU (hmoT ps m' _ hps hp hm is t ht)

/-- **The recursor's type law.** -/
theorem type_ok_rec (φ : Name → Nat) (ρ : Nat → V) {ls : List Level}
    (hls : ls.length = S.recInfo.lparams.length) :
    WellDenoted (IndSpec.M₃ (S := S) m.M) φ ρ (S.recInfo.type.instL S.recInfo.lparams ls) ∧
    IsTy (interp (IndSpec.M₃ (S := S) m.M) φ ρ (S.recInfo.type.instL S.recInfo.lparams ls)) ∧
    IndSpec.M₃ (S := S) m.M S.recName (ls.map (Level.eval φ)) ∈ˢ
      interp (IndSpec.M₃ (S := S) m.M) φ ρ (S.recInfo.type.instL S.recInfo.lparams ls) := by
  simp only [recInfo] at hls ⊢
  refine ⟨(WellDenoted_instL _ _ _ _ _ _).mpr (wd_recType hpl hs m hok hE hO hD _ ρ), ?_, ?_⟩
  · rw [interp_instL, recType_eq]
    exact IsTy_interp_mkPis _ _ fun h => by simp [recCtx] at h
  rw [interp_instL]
  have : IndSpec.M₃ (S := S) m.M S.recName (ls.map (Level.eval φ)) = IndSpec.recSet (S := S) m.M (ls.map (Level.eval φ)) := by
    simp [M₃]
  rw [this]
  exact recSet_mem hpl hs m hok hE hO hD φ ρ hls

end IndSpec

end ZfStages.Wider
