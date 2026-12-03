/-
SPDX-License-Identifier: Apache-2.0
Copied from con-leche (github.com/leanprover/con-leche), whitepaper/Fragment/InstallRead1.lean at commit
4d3983423b57b7aa127118e1677517e5b40b959e,
Apache License 2.0, a copy in bounded-fragment/LICENSE-con-leche;
part of bounded-fragment.
CHANGED: classic file in namespace BoundedFragment (made by this project's unpublished copy script); calls
`S.f` of a copied `IndSpec` declaration written `IndSpec.f (S := S)`. Bound premise
`hbd : S.u₀ ls ≤ SetLib.bound` added to `IndSpec.idx_fits_of_mem_Fam` and `IndSpec.motive_inhabited`
(they read the family, built in the bounded universe at its level). Class-free declarations deleted
(4; the imported `Fragment` ones are used): `shiftE_atCtx`, `piBodyV_instL`, `map_substVal_eq`,
`ListRel.exists`. New, V-free (section `BlockBelow`): what `DeclBelow adm N (.ind S)` gives a plain
block's installation (its stores; `CIBelow` of the former, the constructors and the recursor; the
block-uniform clause; `Below` of the generated types at admissible valuations; the family's level
`< N`; `EnvBelow` of the extended environments). Text otherwise upstream's.
-/

import BoundedFragment.Read
import BoundedFragment.InstallDef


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

namespace BoundedFragment
open Fragment
open BoundedFragment.SetLib BoundedFragment.UnivLib BoundedFragment.IndLib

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

-- (class-free, reused by import: Fragment.shiftE_atCtx)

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

-- (class-free, reused by import: Fragment.piBodyV_instL)

-- (class-free, reused by import: Fragment.map_substVal_eq)

/-! ## The motive is inhabited on the family -/

-- (class-free, reused by import: Fragment.ListRel.exists)

/-- Some member of a set, if it has one; the point if not. -/
noncomputable def pickMem (A : V) : V :=
  open Classical in if h : ∃ v, v ∈ˢ A then Classical.choose h else pt

theorem pickMem_mem {A : V} (h : ∃ v, v ∈ˢ A) : pickMem A ∈ˢ A := by
  unfold pickMem; rw [dite_eq_left h]; exact Classical.choose_spec h

namespace IndSpec

variable (S : IndSpec) (M : Name → List Nat → V) (ls : List Nat)

/-- The indices of a member of the family fit the index context, once
every constructor's index expressions fit at fitting fields. -/
theorem idx_fits_of_mem_Fam {ps : List V} (hbd : S.u₀ ls ≤ SetLib.bound (V := V)) (hnr : S.NoRecDep) (hb : IndSpec.DomsBounded (S := S) M ls ps)
    (hco : IndSpec.ContOk (S := S) M ls ps)
    (hidx : ∀ (j : Nat) (c : CtorSpec), S.ctors[j]? = some c → ∀ fs,
      IndSpec.FitsFields (S := S) M ls (IndSpec.Fam (S := S) M ls ps) ps c.fields fs →
      FitsVals M (S.ψ ls) (envP ps) S.indices (IndSpec.idxVals (S := S) M ls (consList fs (envP ps)) c.idx))
    {is : List V} {t : V} (ht : t ∈ˢ IndSpec.Fam (S := S) M ls ps is) :
    FitsVals M (S.ψ ls) (envP ps) S.indices is := by
  obtain ⟨j, c, fs, hc, hfit, his, -⟩ := (IndSpec.mem_Fam (S := S) M ls hbd hnr hb hco).mp ht
  rw [his]
  exact hidx j c hc fs hfit

/-- **The motive is inhabited on the family** (without uniqueness of
decodings): by induction over the family, from the minors' typing — at
a proposition the inductive hypotheses are inhabited truth values, so
their values need not be the recursor's. -/
theorem motive_inhabited {ps : List V} (hpl : S.nest = none) (hbd : S.u₀ ls ≤ SetLib.bound (V := V))
    (hnr : S.NoRecDep)
    (hb : IndSpec.DomsBounded (S := S) M ls ps)
    (m : V) (mins : List V)
    (hmin : ∀ j c, S.ctors[j]? = some c → IndSpec.MinorOk (S := S) M ls ps m mins j c)
    (hmo : ∀ is t, t ∈ˢ IndSpec.Fam (S := S) M ls ps is → IsTy (appList m (is.reverse ++ [t])))
    {is : List V} {t : V} (ht : t ∈ˢ IndSpec.Fam (S := S) M ls ps is) : ∃ v, v ∈ˢ appList m (is.reverse ++ [t]) := by
  have hco := IndSpec.contOk_of_plain (S := S) M ls hpl ps
  refine IndSpec.Fam_induction (S := S) M ls hbd hnr hb hco (fun is t => ∃ v, v ∈ˢ appList m (is.reverse ++ [t])) ?_ is t ht
  intro is t hs
  obtain ⟨j, c, fs, hc, hfit, his, rfl⟩ := hs
  have hfitF := IndSpec.FitsFields_of_sep (S := S) M ls hbd hco _ hfit
  subst his
  -- the inductive hypotheses: one inhabitant of each hypothesis' type
  obtain ⟨ihs, hihs⟩ : ∃ ihs, ListRel (IndSpec.IhTyped (S := S) M ls ps m fs) c.recFields ihs := by
    refine ListRel.exists fun kf hkf => ?_
    obtain ⟨hf, hk, hrec⟩ := mem_recFields hkf
    have hget := IndSpec.FitsFields_get (S := S) M ls hfit hf hk
    obtain ⟨k, f⟩ := kf
    cases f with
    | ordinary _ => simp [Field.isRec] at hrec
    | container =>
      rw [IndSpec.fieldSet_container_none (S := S) M ls hpl] at hget
      exact absurd hget (not_mem_empty _)
    | reflexive tele es =>
      dsimp only [fieldSet] at hget
      dsimp only [IhTyped]
      refine ⟨lamCtx M (S.ψ ls) _ tele fun ρ' => pickMem (appList m ((IndSpec.idxVals (S := S) M ls ρ' es).reverse ++
        [appList (fieldVal fs k) (readEnv tele.length ρ').reverse])),
        lamCtx_mem_piCtx M _ (fun ys hys => ?_) fun ys hys => ?_⟩
      · have hlen := FitsVals_length M _ hys
        have hmem := IndSpec.reflBody_sub (S := S) ls _ _ _ (appList_mem_of_piCtx M (S.ψ ls) hget hys)
        refine pickMem_mem ?_
        simp only [readEnv_consList hlen]
        exact (mem_sep.mp hmem).2
      · have hlen := FitsVals_length M _ hys
        have hmem := IndSpec.reflBody_sub (S := S) ls _ _ _ (appList_mem_of_piCtx M (S.ψ ls) hget hys)
        simp only [readEnv_consList hlen]
        exact hmo _ _ (mem_sep.mp hmem).1
  exact ⟨_, hmin j c hc fs hfitF ihs hihs⟩

end IndSpec

/-! ## The level invariant of a plain block (new in the bounded copy)

What `DeclBelow adm N (.ind S)` gives the installation of a plain block (the level invariant's
clause for a block): the generated syntax is `Below` at every valuation of the block's level parameters that
`adm` admits for the constant concerned (the constructors wherever the family is admitted, by the
block-uniform clause), and there the family's level is below `N`. V-free. -/

section BlockBelow

variable {adm : Name → List Nat → Prop} {N : Nat} {φ : Name → Nat}

/-- Instantiating parameters by themselves looks each one up as itself. -/
theorem lookupLevel_params_self (ps : List Name) (n : Name) :
    Level.lookupLevel ps (ps.map Level.param) n = Level.param n := by
  unfold Level.lookupLevel
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, List.zip_cons_cons]
    cases h : (n == p) with
    | true =>
      have hnp : n = p := beq_iff_eq.mp h
      subst hnp
      simp [List.lookup]
    | false =>
      simp only [List.lookup, h]
      exact ih

/-- The valuation of the identity instantiation is the valuation itself. -/
theorem substVal_params_self (φ : Name → Nat) (ps : List Name) :
    Level.substVal φ ps (ps.map Level.param) = φ := by
  funext n
  unfold Level.substVal
  rw [lookupLevel_params_self]
  rfl

/-- A `Π` telescope is `Below` exactly when its domains and its body are. -/
theorem below_mkPis : ∀ (Γ : List Expr) (b : Expr),
    Below adm N φ (Expr.mkPis Γ b) ↔ (∀ A ∈ Γ, Below adm N φ A) ∧ Below adm N φ b
  | [], b => by simp
  | A :: Γ, b => by
    rw [Expr.mkPis_cons, below_mkPis Γ (.pi A b), below_pi]
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨fun ⟨hΓ, hA, hb⟩ => ⟨⟨hA, hΓ⟩, hb⟩, fun ⟨⟨hA, hΓ⟩, hb⟩ => ⟨hΓ, hA, hb⟩⟩

theorem ctxBelow_drop {Γ : List Expr} (h : CtxBelow adm N φ Γ) (i : Nat) :
    CtxBelow adm N φ (Γ.drop i) :=
  fun A hA => h A (List.mem_of_mem_drop hA)

theorem ctxBelow_append {Γ Δ : List Expr} (h₁ : CtxBelow adm N φ Γ) (h₂ : CtxBelow adm N φ Δ) :
    CtxBelow adm N φ (Γ ++ Δ) :=
  fun A hA => (List.mem_append.1 hA).elim (h₁ A) (h₂ A)

/-- **A stored constant's syntax at a valuation of its own level parameters** that `adm`
admits (the identity instantiation). -/
theorem CIBelow.below_type_at {c : Name} {ci : ConstInfo} (h : CIBelow adm N c ci)
    (φ : Name → Nat) (hadm : adm c (ci.lparams.map φ)) : Below adm N φ ci.type := by
  have hadm' : adm c ((ci.lparams.map Level.param).map (Level.eval φ)) := by
    rw [List.map_map]; exact hadm
  have hb := (h φ (ci.lparams.map Level.param) (by simp) hadm').1
  rwa [below_instL, substVal_params_self] at hb

/-- What a plain block stores: the recursor, the constructors, the former. -/
theorem stores_ind_eq (S : IndSpec) (hpl : S.nest = none) :
    (Decl.ind S).stores = (S.recName, S.recInfo) ::
      ((S.ctors.map fun c => (c.name, S.ctorInfo c)).reverse ++ [(S.name, S.indInfo)]) := by
  have hi : S.install Env.empty = (S.envCtors Env.empty).add S.recName S.recInfo := by
    unfold IndSpec.install; rw [hpl]
  show (S.install Env.empty).consts = _
  rw [hi]
  show (S.recName, S.recInfo) :: (S.envCtors Env.empty).consts = _
  congr 1
  exact IndSpec.foldl_add_empty S S.ctors [(S.name, S.indInfo)]

theorem DeclBelow.ind_parts {S : IndSpec} (hD : DeclBelow adm N (.ind S)) :
    (∀ p ∈ (Decl.ind S).stores, CIBelow adm N p.1 p.2) ∧
      ∀ vs, adm S.name vs → ∀ c ∈ S.ctors, adm c.name vs := hD

theorem DeclBelow.ind_former {S : IndSpec} (hD : DeclBelow adm N (.ind S)) (hpl : S.nest = none) :
    CIBelow adm N S.name S.indInfo :=
  hD.ind_parts.1 (S.name, S.indInfo) (by rw [stores_ind_eq S hpl]; simp)

theorem DeclBelow.ind_ctor {S : IndSpec} (hD : DeclBelow adm N (.ind S)) (hpl : S.nest = none)
    {c : CtorSpec} (hc : c ∈ S.ctors) : CIBelow adm N c.name (S.ctorInfo c) := by
  refine hD.ind_parts.1 (c.name, S.ctorInfo c) ?_
  rw [stores_ind_eq S hpl]
  simp only [List.mem_cons, List.mem_append, List.mem_reverse, List.mem_map]
  exact Or.inr (Or.inl ⟨c, hc, rfl⟩)

theorem DeclBelow.ind_rec {S : IndSpec} (hD : DeclBelow adm N (.ind S)) (hpl : S.nest = none) :
    CIBelow adm N S.recName S.recInfo :=
  hD.ind_parts.1 (S.recName, S.recInfo) (by rw [stores_ind_eq S hpl]; simp)

/-- The block-uniform clause: the constructors are admitted wherever the family is. -/
theorem DeclBelow.ind_uniform {S : IndSpec} (hD : DeclBelow adm N (.ind S)) {vs : List Nat}
    (h : adm S.name vs) {c : CtorSpec} (hc : c ∈ S.ctors) : adm c.name vs :=
  hD.ind_parts.2 vs h c hc

theorem indType_below {S : IndSpec} (hD : DeclBelow adm N (.ind S)) (hpl : S.nest = none)
    (hφ : adm S.name (S.lparams.map φ)) : Below adm N φ S.indType :=
  (hD.ind_former hpl).below_type_at φ hφ

theorem ctorType_below {S : IndSpec} (hD : DeclBelow adm N (.ind S)) (hpl : S.nest = none)
    {c : CtorSpec} (hc : c ∈ S.ctors) (hφ : adm S.name (S.lparams.map φ)) :
    Below adm N φ (S.ctorType c) :=
  (hD.ind_ctor hpl hc).below_type_at φ (hD.ind_uniform hφ hc)

theorem recType_below {S : IndSpec} (hD : DeclBelow adm N (.ind S)) (hpl : S.nest = none)
    (hφ : adm S.recName (S.recLparams.map φ)) : Below adm N φ S.recType :=
  (hD.ind_rec hpl).below_type_at φ hφ

/-- The former's type ends in the family's sort, so where it is `Below` that sort is below `N`. -/
theorem indType_sort_lt {S : IndSpec} (h : Below adm N φ S.indType) : Level.eval φ S.sort < N := by
  unfold IndSpec.indType at h
  exact ((below_mkPis _ _).1 h).2

/-- **The family's level is below `N`** at an admissible valuation: the family's sort is a `sort`
node of the former's stored type. -/
theorem u₀_lt_of_below {S : IndSpec} (hsort : S.sort.paramsIn S.lparams = true)
    (h : Below adm N φ S.indType) : S.u₀ (S.lparams.map φ) < N := by
  unfold IndSpec.indType at h
  have hlt : Level.eval φ S.sort < N := ((below_mkPis _ _).1 h).2
  show Level.eval (S.ψ (S.lparams.map φ)) S.sort < N
  rw [Level.eval_congr (fun n hn => (IndSpec.ψ_map_agree S φ n hn).symm) hsort]
  exact hlt

theorem u₀_le_of_adm {S : IndSpec} (hD : DeclBelow adm N (.ind S)) (hpl : S.nest = none)
    (hsort : S.sort.paramsIn S.lparams = true) (hφ : adm S.name (S.lparams.map φ)) :
    S.u₀ (S.lparams.map φ) ≤ N :=
  Nat.le_of_lt (u₀_lt_of_below hsort (indType_below hD hpl hφ))

/-- The recursor's type mentions the family at the block's levels (the major's domain), so where
the recursor is admitted the family is. -/
theorem fam_adm_of_recType_below {S : IndSpec} (h : Below adm N φ S.recType) :
    adm S.name (S.lparams.map φ) := by
  unfold IndSpec.recType at h
  have hf := ((below_mkPis _ _).1 h).1 (S.famVars (S.n + 1)) (by simp)
  unfold IndSpec.famVars IndSpec.famAt at hf
  have h2 : adm S.name (S.lvls.map (Level.eval φ)) := ((below_mkAppN _ _).1 hf).1
  rw [IndSpec.lvls, List.map_map] at h2
  exact h2

/-- A constructor's type is `Below` in its field context and its parameters. -/
theorem ctorType_ctx_below {S : IndSpec} {c : CtorSpec} (h : Below adm N φ (S.ctorType c)) :
    CtxBelow adm N φ (S.fieldCtx c.fields) ∧ CtxBelow adm N φ S.params := by
  unfold IndSpec.ctorType at h
  have h1 := ((below_mkPis _ _).1 h).1
  exact ⟨fun A hA => h1 A (List.mem_append_left _ hA), fun A hA => h1 A (List.mem_append_right _ hA)⟩

/-- A constructor's type ends in the family at the block's levels, so where the constructor is
admitted the family is. -/
theorem fam_adm_of_ctorType_below {S : IndSpec} {c : CtorSpec} (h : Below adm N φ (S.ctorType c)) :
    adm S.name (S.lparams.map φ) := by
  unfold IndSpec.ctorType at h
  have hf := ((below_mkPis _ _).1 h).2
  unfold IndSpec.famAt at hf
  have h2 : adm S.name (S.lvls.map (Level.eval φ)) := ((below_mkAppN _ _).1 hf).1
  rw [IndSpec.lvls, List.map_map] at h2
  exact h2

theorem ctorType_idx_below {S : IndSpec} {c : CtorSpec} (h : Below adm N φ (S.ctorType c)) :
    ∀ e ∈ c.idx, Below adm N φ e := by
  unfold IndSpec.ctorType at h
  have hf := ((below_mkPis _ _).1 h).2
  unfold IndSpec.famAt at hf
  exact fun e he => ((below_mkAppN _ _).1 hf).2 e (List.mem_append_right _ he)

theorem below_varsAt (o n : Nat) : ∀ e ∈ Expr.varsAt o n, Below adm N φ e := by
  intro e he
  unfold Expr.varsAt at he
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 he
  exact trivial

theorem below_liftCtx_liftN (o : Nat) : ∀ (Γ : List Expr), (∀ A ∈ Γ, Below adm N φ A) →
    ∀ A ∈ Expr.liftCtx (fun k A => A.liftN o k) Γ, Below adm N φ A
  | [], _, A, hA => by simp at hA
  | B :: Γ, h, A, hA => by
    simp only [Expr.liftCtx_cons, List.mem_cons] at hA
    rcases hA with rfl | hA
    · exact (below_liftN o B _).2 (h B List.mem_cons_self)
    · exact below_liftCtx_liftN o Γ (fun A' h' => h A' (List.mem_cons_of_mem _ h')) A hA

/-- **A rule's type is `Below`** where the recursor's type and the constructor's are and the
constructor is admitted: its context is the recursor's prefix with the constructor's fields
(lifted), its body the motive at the constructor's index expressions and the constructor. -/
theorem ruleType_below {S : IndSpec} {c : CtorSpec} (hrec : Below adm N φ S.recType)
    (hctor : Below adm N φ (S.ctorType c)) (hc : adm c.name (S.lparams.map φ)) :
    Below adm N φ (S.ruleType c) := by
  unfold IndSpec.recType at hrec
  have hR := ((below_mkPis _ _).1 hrec).1
  have hF := (ctorType_ctx_below hctor).1
  unfold IndSpec.ruleType IndSpec.ruleCtx IndSpec.ruleBodyTy
  rw [below_mkPis]
  refine ⟨fun A hA => ?_, ?_⟩
  · simp only [List.mem_append, List.mem_singleton] at hA
    rcases hA with ((hA | hA) | hA) | hA
    · unfold IndSpec.fieldCtxAt at hA
      exact below_liftCtx_liftN _ _ hF A hA
    · exact hR A (by simp [hA])
    · exact hR A (by simp [hA])
    · exact hR A (by simp [hA])
  · dsimp only
    rw [below_mkAppN]
    refine ⟨trivial, fun a ha => ?_⟩
    rw [List.mem_append] at ha
    rcases ha with ha | ha
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
      unfold Expr.atCtx
      rw [below_liftN, below_liftN]
      exact ctorType_idx_below hctor e he
    · rw [List.mem_singleton] at ha
      subst ha
      rw [below_mkAppN]
      refine ⟨?_, fun e he => ?_⟩
      · show adm c.name (S.lvls.map (Level.eval φ))
        rw [IndSpec.lvls, List.map_map]; exact hc
      · rw [List.mem_append] at he
        rcases he with he | he
        · exact below_varsAt _ _ e he
        · exact below_varsAt _ _ e he

/-- The block's own valuation `S.ψ (S.lparams.map φ)` agrees with `φ` on the block's level
parameters, so it admits the family where `φ` does. -/
theorem fam_adm_ψ (S : IndSpec) (φ : Name → Nat) (h : adm S.name (S.lparams.map φ)) :
    adm S.name (S.lparams.map (S.ψ (S.lparams.map φ))) := by
  rw [List.map_congr_left (fun n hn => (IndSpec.ψ_map_agree S φ n hn).symm)]
  exact h

/-- The recursor's level parameters are distinct (upstream's `IndSpec.recLparams_nodup`, stated in
`InstallIota.lean`, after this module; needed here to read an admissible recursor valuation
positionally). -/
theorem recLparams_nodup_of {env : Env} {S : IndSpec} (hS : S.Scoped env) : S.recLparams.Nodup := by
  unfold IndSpec.recLparams
  cases hl : S.large
  · simpa using hS.2.2.2.2.2.1
  · simpa using List.nodup_cons.mpr ⟨hS.2.2.2.2.1 hl, hS.2.2.2.2.2.1⟩

theorem envBelow_add {env : Env} {c : Name} {ci : ConstInfo} (hE : EnvBelow adm N env)
    (h : CIBelow adm N c ci) : EnvBelow adm N (env.add c ci) := by
  intro n cj hn
  rw [Env.find?_add] at hn
  split at hn
  · rename_i heq; subst heq; cases hn; exact h
  · exact hE n cj hn

theorem envBelow_envInd {env : Env} {S : IndSpec} (hE : EnvBelow adm N env)
    (hD : DeclBelow adm N (.ind S)) (hpl : S.nest = none) : EnvBelow adm N (S.envInd env) :=
  envBelow_add hE (hD.ind_former hpl)

theorem envBelow_foldl_ctors {S : IndSpec} (hc : ∀ c ∈ S.ctors, CIBelow adm N c.name (S.ctorInfo c)) :
    ∀ (cs : List CtorSpec), (∀ c ∈ cs, c ∈ S.ctors) → ∀ {E : Env}, EnvBelow adm N E →
      EnvBelow adm N (cs.foldl (fun e c => e.add c.name (S.ctorInfo c)) E)
  | [], _, _, hE => hE
  | c :: cs, hsub, _, hE => by
    rw [List.foldl_cons]
    exact envBelow_foldl_ctors hc cs (fun c' h => hsub c' (List.mem_cons_of_mem _ h))
      (envBelow_add hE (hc c (hsub c List.mem_cons_self)))

theorem envBelow_envCtors {env : Env} {S : IndSpec} (hE : EnvBelow adm N env)
    (hD : DeclBelow adm N (.ind S)) (hpl : S.nest = none) : EnvBelow adm N (S.envCtors env) :=
  envBelow_foldl_ctors (fun _ hc => hD.ind_ctor hpl hc) S.ctors (fun _ h => h)
    (envBelow_envInd hE hD hpl)

theorem envBelow_install {env : Env} {S : IndSpec} (hE : EnvBelow adm N env)
    (hD : DeclBelow adm N (.ind S)) : EnvBelow adm N (S.install env) :=
  envBelow_apply (d := .ind S) hE hD

end BlockBelow

end BoundedFragment
