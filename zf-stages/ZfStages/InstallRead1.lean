/-
SPDX-License-Identifier: Apache-2.0
Copied from con-leche (github.com/leanprover/con-leche), whitepaper/Fragment/InstallRead1.lean at commit
4d3983423b57b7aa127118e1677517e5b40b959e,
Apache License 2.0, a copy in zf-stages/LICENSE-con-leche;
by way of bounded-fragment 0.1.0 (bounded-fragment/BoundedFragment/InstallRead1.lean); part of zf-stages 0.1.0.
CHANGED: classic file in namespace ZfStages, over the stage interface; class-free names are imported from the unchanged
`Fragment.InstallRead1`. `IndSpec.idx_fits_of_mem_Fam` and `IndSpec.motive_inhabited` ask nothing of the block any more
(inversion and induction over the family are unconditional here). New, V-free (section `BlockShape`): what
`DeclShape (.ind S)` gives the installation of a block: the shape of the former, the constructors and the recursor, and
that the generated types may stand as types. Every other statement is con-leche's text.
-/

import ZfStages.Read
import ZfStages.InstallDef
import Fragment.InstallRead1

/-!
# Reading the recursor's declaration, part 1

Small bridges the installation of a recursor needs, in three groups:

* **Contexts**: the invariant of an abstraction over a context from a
  well-denoted body (`WellDenoted_mkLams`), the invariant
  moved by the one lifting as the interpretation is
  (`WellDenoted_atCtx`), the
  abstraction over a lifted telescope (`Reader.lamCtx_liftCtx_atCtx`),
  suffixes of a well-denoted context (`CtxWD_drop`) and fitting values
  as satisfaction (`Sat_of_fits`).
* **Level instantiation**: the value walks through `instL`
  (`TeleFitV_instL`, `piBodyV_instL`) and the substituted valuation
  read back positionally (`map_substVal_eq`).

And one fact about the model of a block: **the motive is inhabited on
the family** (`IndSpec.motive_inhabited`) — by induction over the
family from the minors' typing, without uniqueness of decodings, since
at a proposition the inductive hypotheses are inhabited truth values,
whatever their value.
-/

namespace ZfStages
open Fragment
open ZfStages.SetLib ZfStages.IndLib

universe u

variable {V : Type u} [IndLib V]

/-! ## Contexts -/

/-- The invariant of an abstraction over a context: the domains are
well-denoted types and the body is well-denoted under fitting values. -/
theorem WellDenoted_mkLams (M : Name → List Nat → V) (φ : Name → Nat) :
    ∀ {Γ : List Expr} {b : Expr} {ρ : Nat → V}, CtxWD M φ ρ Γ →
      (∀ vs, FitsVals M φ ρ Γ vs → WellDenoted M φ (consList vs ρ) b) →
      WellDenoted M φ ρ (Expr.mkLams Γ b)
  | [], b, ρ, _, hb => hb [] trivial
  | A :: Γ, b, ρ, hctx, hb => by
    rw [Expr.mkLams_cons]
    refine WellDenoted_mkLams M φ hctx.1 fun vs hvs => ?_
    rw [WellDenoted_lam]
    exact ⟨(hctx.2 vs hvs).1, (hctx.2 vs hvs).2, fun x hx => hb (x :: vs) ⟨hvs, hx⟩⟩

/-- The invariant is moved by the one lifting as the interpretation is
(`interp_atCtx`). -/
theorem WellDenoted_atCtx (M : Name → List Nat → V) (φ : Name → Nat) {nF k l o d : Nat}
    {ys ihs fs os ps : List V} (ρ : Nat → V) (e : Expr)
    (hy : ys.length = d) (hi : ihs.length = l) (hf : fs.length = nF) (ho : os.length = o)
    (hk : k ≤ nF) :
    WellDenoted M φ (consList ys (consList ihs (consList fs (consList os (consList ps ρ)))))
        (Expr.atCtx nF k l o d e)
      ↔ WellDenoted M φ (consList ys (consList (fs.drop (nF - k)) (consList ps ρ))) e := by
  rw [Expr.atCtx, WellDenoted_liftN, WellDenoted_liftN, shiftE_atCtx ρ hy hi hf ho hk]

/-- The abstraction over a lifted telescope is the abstraction over
the telescope at its own frame (the `lamCtx` twin of
`Reader.piCtx_liftCtx_atCtx`). -/
theorem IndSpec.Reader.lamCtx_liftCtx_atCtx {S : IndSpec} {M : Name → List Nat → V} {φ : Name → Nat}
    {env : Env} {F : List Nat → List V → List V → V} {M' : Name → List Nat → V} {φ' : Name → Nat}
    (R : IndSpec.Reader (S := S) (env := env) M φ F M' φ') {nF k l o : Nat} {ihsE fs os ps : List V} {ρ : Nat → V}
    (hi : ihsE.length = l) (hf : fs.length = nF) (ho : os.length = o) (hk : k ≤ nF)
    (hps : ps.length = S.nP) :
    ∀ (tele : List Expr),
      (∀ t T, tele[t]? = some T →
        Expr.Scoped env S.lparams (S.nP + k + (tele.length - 1 - t)) T) →
      ∀ (F : (Nat → V) → V),
        lamCtx M' φ' (consList ihsE (consList fs (consList os (consList ps ρ))))
            (Expr.liftCtx (fun t T => Expr.atCtx nF k l o t T) tele) F
          = lamCtx M (S.ψ (S.lparams.map φ)) (consList (fs.drop (nF - k)) (envP ps)) tele
              fun ρ' => F (consList (readEnv tele.length ρ')
                (consList ihsE (consList fs (consList os (consList ps ρ)))))
  | [], _, F => by simp [readEnv]
  | T :: rest, hsc, F => by
    have hsc' : ∀ t T', rest[t]? = some T' →
        Expr.Scoped env S.lparams (S.nP + k + (rest.length - 1 - t)) T' := by
      intro t T' hT'
      have := hsc (t + 1) T' (by simpa using hT')
      simpa [Nat.sub_sub, Nat.add_comm] using this
    simp only [Expr.liftCtx_cons, lamCtx_cons]
    rw [R.lamCtx_liftCtx_atCtx hi hf ho hk hps rest hsc']
    refine lamCtx_congr M _ fun ys hys => ?_
    have hl := FitsVals_length M _ hys
    rw [readEnv_consList hl, interp_atCtx M' φ' ρ T hl hi hf ho hk]
    have hT : interp M' φ' (consList ys (consList (fs.drop (nF - k)) (consList ps ρ))) T
        = interp M (S.ψ (S.lparams.map φ)) (consList ys (consList (fs.drop (nF - k)) (envP ps))) T := by
      rw [← consList_append ys (fs.drop (nF - k)) (consList ps ρ),
        ← consList_append ys (fs.drop (nF - k)) (envP ps)]
      refine R.read (hsc 0 T rfl) ?_
      simp only [List.length_append, hl, List.length_drop, hf, hps, List.length_cons,
        Nat.add_sub_cancel]
      omega
    rw [hT]
    refine lamV_congr fun x hx => ?_
    rw [show cons x (consList ys (consList (fs.drop (nF - k)) (envP ps)))
        = consList (x :: ys) (consList (fs.drop (nF - k)) (envP ps)) from rfl,
      readEnv_consList (by simp [hl])]
    rfl

/-- The domains of a suffix of a context are well-denoted. -/
theorem CtxWD_drop (M : Name → List Nat → V) (φ : Name → Nat) {ρ : Nat → V} :
    ∀ {Γ : List Expr} (i : Nat), CtxWD M φ ρ Γ → CtxWD M φ ρ (Γ.drop i)
  | [], _, _ => by rw [List.drop_nil]; trivial
  | _ :: _, 0, h => h
  | _ :: Γ, i + 1, h => by rw [List.drop_succ_cons]; exact CtxWD_drop M φ i h.1

/-- Fitting values under well-denoted domains satisfy the context
(`Sat`). -/
theorem Sat_of_fits (M : Name → List Nat → V) (φ : Name → Nat) {ρ : Nat → V} :
    ∀ {Γ : List Expr} {vs : List V}, CtxWD M φ ρ Γ → FitsVals M φ ρ Γ vs →
      Sat M φ Γ (consList vs ρ)
  | [], [], _, _ => trivial
  | [], _ :: _, _, hfit => hfit.elim
  | _ :: _, [], _, hfit => hfit.elim
  | A :: Γ, v :: vs, hctx, hfit => by
    rw [consList_cons, Sat_cons]
    exact ⟨Sat_of_fits M φ hctx.1 hfit.1, (hctx.2 vs hfit.1).1, (hctx.2 vs hfit.1).2, hfit.2⟩

/-! ## Level instantiation -/

/-- A value walk along a level-instantiated telescope is the walk at
the composed valuation. -/
theorem TeleFitV_instL (M : Name → List Nat → V) (φ : Name → Nat) (ps : List Name)
    (ls : List Level) : ∀ {ρ : Nat → V} {T : Expr} {vs : List V},
    TeleFitV M φ ρ (T.instL ps ls) vs ↔ TeleFitV M (Level.substVal φ ps ls) ρ T vs
  | _, _, [] => ⟨fun _ => TeleFitV_nil _ _ _ _, fun _ => TeleFitV_nil _ _ _ _⟩
  | ρ, .pi A B, v :: vs => by
    rw [Expr.instL_pi, TeleFitV_pi_cons, TeleFitV_pi_cons, interp_instL, TeleFitV_instL]
  | _, .bvar _, _ :: _ => Iff.rfl
  | _, .sort _, _ :: _ => Iff.rfl
  | _, .const _ _, _ :: _ => Iff.rfl
  | _, .app _ _, _ :: _ => Iff.rfl
  | _, .lam _ _, _ :: _ => Iff.rfl
  | _, .letE _ _ _, _ :: _ => Iff.rfl

/-! Class-free, so not copied: `shiftE_atCtx`, `piBodyV_instL`, `map_substVal_eq`, `ListRel.exists` are imported from
the unchanged `Fragment.InstallRead1`. -/

/-! ## The motive is inhabited on the family -/

/-- Some member of a set, if it has one; the point if not. -/
noncomputable def pickMem (A : V) : V :=
  open Classical in if h : ∃ v, v ∈ˢ A then Classical.choose h else pt

theorem pickMem_mem {A : V} (h : ∃ v, v ∈ˢ A) : pickMem A ∈ˢ A := by
  unfold pickMem; rw [dite_eq_left h]; exact Classical.choose_spec h

namespace IndSpec

variable (S : IndSpec) (M : Name → List Nat → V) (ls : List Nat)

/-- The indices of a member of the family fit the index context, once
every constructor's index expressions fit at fitting fields. -/
theorem idx_fits_of_mem_Fam {ps : List V}
    (hidx : ∀ (j : Nat) (c : CtorSpec), S.ctors[j]? = some c → ∀ fs,
      IndSpec.FitsFields (S := S) M ls (IndSpec.Fam (S := S) M ls ps) ps c.fields fs →
      FitsVals M (S.ψ ls) (envP ps) S.indices (IndSpec.idxVals (S := S) M ls (consList fs (envP ps)) c.idx))
    {is : List V} {t : V} (ht : t ∈ˢ IndSpec.Fam (S := S) M ls ps is) :
    FitsVals M (S.ψ ls) (envP ps) S.indices is := by
  obtain ⟨j, c, fs, hc, hfit, his, -⟩ := IndSpec.inst_of_mem_Fam (S := S) M ls ht
  rw [his]
  exact hidx j c hc fs hfit

/-- **The motive is inhabited on the family** (without uniqueness of
decodings): by induction over the family, from the minors' typing — at
a proposition the inductive hypotheses are inhabited truth values, so
their values need not be the recursor's. -/
theorem motive_inhabited {ps : List V} (m : V) (mins : List V)
    (hmin : ∀ j c, S.ctors[j]? = some c → IndSpec.MinorOk (S := S) M ls ps m mins j c)
    (hmo : ∀ is t, t ∈ˢ IndSpec.Fam (S := S) M ls ps is → IsTy (appList m (is.reverse ++ [t])))
    {is : List V} {t : V} (ht : t ∈ˢ IndSpec.Fam (S := S) M ls ps is) : ∃ v, v ∈ˢ appList m (is.reverse ++ [t]) := by
  refine IndSpec.Fam_induction (S := S) M ls (fun is t => ∃ v, v ∈ˢ appList m (is.reverse ++ [t])) ?_ is t ht
  intro is t hs
  obtain ⟨j, c, fs, hc, hfit, his, rfl⟩ := hs
  have hfitF := IndSpec.FitsFields_of_sep (S := S) M ls _ hfit
  subst his
  -- the inductive hypotheses: one inhabitant of each hypothesis' type
  obtain ⟨ihs, hihs⟩ : ∃ ihs, ListRel (IndSpec.IhTyped (S := S) M ls ps m fs) c.recFields ihs := by
    refine ListRel.exists fun kf hkf => ?_
    obtain ⟨hf, hk, hrec⟩ := mem_recFields hkf
    have hget := IndSpec.FitsFields_get (S := S) M ls hfit hf hk
    obtain ⟨k, f⟩ := kf
    cases f with
    | ordinary _ => simp [Field.isRec] at hrec
    | container => exact absurd hget (IndSpec.not_mem_container S M ls _ ps _ _)
    | reflexive tele es =>
      dsimp only [IhTyped]
      refine ⟨lamCtx M (S.ψ ls) _ tele fun ρ' => pickMem (appList m ((IndSpec.idxVals (S := S) M ls ρ' es).reverse ++
        [appList (fieldVal fs k) (readEnv tele.length ρ').reverse])),
        lamCtx_mem_piCtx M _ (.spine m _) (fun ys hys => ?_) fun ys hys => ?_⟩
      · have hlen := FitsVals_length M _ hys
        have hmem := IndSpec.app_mem_of_reflexive S M ls (IndSpec.sepFam_inUniv S M ls ps _) hget hys
        refine pickMem_mem ?_
        simp only [readEnv_consList hlen]
        exact (mem_sep.mp hmem).2
      · have hlen := FitsVals_length M _ hys
        have hmem := IndSpec.app_mem_of_reflexive S M ls (IndSpec.sepFam_inUniv S M ls ps _) hget hys
        simp only [readEnv_consList hlen]
        exact hmo _ _ (mem_sep.mp hmem).1
  exact ⟨_, hmin j c hc fs hfitF ihs hihs⟩

end IndSpec

/-! ## The shape of a block (new)

What `DeclShape (.ind S)` gives the installation: the shape of the constants the block stores, and that the types the
checker infers types for (the former's, the constructors', the recursor's, a rule's) may stand as types. V-free. -/

section BlockShape

variable {S : IndSpec}

/-- The block itself. -/
theorem DeclShape.ind_block (hD : DeclShape (.ind S)) : BlockShape S := hD.1

/-- The former, as stored. -/
theorem DeclShape.ind_former (hD : DeclShape (.ind S)) : CIShape S.indInfo := hD.2.1

/-- A constructor, as stored. -/
theorem DeclShape.ind_ctor (hD : DeclShape (.ind S)) {c : CtorSpec} (hc : c ∈ S.ctors) :
    CIShape (S.ctorInfo c) := hD.2.2.1 c hc

/-- The recursor, as stored. -/
theorem DeclShape.ind_rec (hD : DeclShape (.ind S)) : CIShape S.recInfo := hD.2.2.2

/-- The environment with the former has the shape. -/
theorem DeclShape.env_ind {env : Env} (hD : DeclShape (.ind S)) (hE : EnvShape env) :
    EnvShape (S.envInd env) := envShape_envInd hE hD.ind_former

/-- The environment with the former and the constructors has the shape. -/
theorem DeclShape.env_ctors {env : Env} (hD : DeclShape (.ind S)) (hE : EnvShape env) :
    EnvShape (S.envCtors env) := envShape_envCtors hE hD.ind_former fun _ hc => hD.ind_ctor hc

theorem indType_typ (hD : DeclShape (.ind S)) : Typ S.indType := hD.ind_former.1

theorem ctorType_typ (hD : DeclShape (.ind S)) {c : CtorSpec} (hc : c ∈ S.ctors) : Typ (S.ctorType c) :=
  (hD.ind_ctor hc).1

theorem recType_typ (hD : DeclShape (.ind S)) : Typ S.recType := hD.ind_rec.1

theorem ctxTyp_drop {Γ : List Expr} (h : CtxTyp Γ) (i : Nat) : CtxTyp (Γ.drop i) :=
  fun A hA => h A (List.mem_of_mem_drop hA)

/-- The field context and the parameters of a constructor's type are types. -/
theorem ctorType_ctx_typ (hD : DeclShape (.ind S)) {c : CtorSpec} (hc : c ∈ S.ctors) :
    CtxTyp (S.fieldCtx c.fields) ∧ CtxTyp S.params := by
  have h := ctorType_typ hD hc
  unfold IndSpec.ctorType at h
  exact ctxTyp_append.1 ((typ_mkPis _ _).1 h).1

theorem ctxTyp_liftCtx_liftN (o : Nat) : ∀ {Γ : List Expr}, CtxTyp Γ →
    CtxTyp (Expr.liftCtx (fun k A => A.liftN o k) Γ)
  | [], _ => ctxTyp_nil
  | B :: Γ, h => by
    rw [Expr.liftCtx_cons, ctxTyp_cons, typ_liftN]
    exact ⟨(ctxTyp_cons.1 h).1, ctxTyp_liftCtx_liftN o (ctxTyp_cons.1 h).2⟩

theorem val_varsAt (o n : Nat) : ∀ e ∈ Expr.varsAt o n, Val e := by
  intro e he
  unfold Expr.varsAt at he
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 he
  exact trivial

/-- **A rule's type is a type**: its context is the recursor's prefix with the constructor's fields (lifted), its body
the motive at the constructor's index expressions, which are values, and the constructor. -/
theorem ruleType_typ (hD : DeclShape (.ind S)) {c : CtorSpec} (hc : c ∈ S.ctors) : Typ (S.ruleType c) := by
  have hrec := recType_typ hD
  unfold IndSpec.recType at hrec
  have hR := ((typ_mkPis _ _).1 hrec).1
  have hF := (ctorType_ctx_typ hD hc).1
  have hidx : ∀ e ∈ c.idx, Val e := (hD.ind_block.2.2.2.1 c hc).2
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
      rw [val_liftN, val_liftN]
      exact hidx e he
    · rw [List.mem_singleton] at ha
      subst ha
      refine (val_mkAppN _ _).2 ⟨trivial, fun e he => ?_⟩
      rcases List.mem_append.1 he with he | he
      · exact val_varsAt _ _ e he
      · exact val_varsAt _ _ e he

/-- **An ordinary field's domain is a value** in a block above a proposition. -/
theorem ordinary_val (hD : DeclShape (.ind S)) {ls : List Nat} (hz : S.z ls = false) {c : CtorSpec}
    (hc : c ∈ S.ctors) {i : Nat} {A : Expr} (h : c.fields[i]? = some (.ordinary A)) : Val A :=
  have hf : FieldShape (c.fields.length - 1 - i) (.ordinary A) :=
    fieldShape_of_getElem? (IndSpec.fieldsShape_of S ls hD.ind_block hz hc) h
  hf.1

end BlockShape

end ZfStages
