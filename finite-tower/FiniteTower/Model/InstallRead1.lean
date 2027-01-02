/-
SPDX-License-Identifier: Apache-2.0
Changed copy, by way of zf-stages/ZfStages/InstallRead1.lean, of con-leche's whitepaper/Fragment/InstallRead1.lean (github.com/leanprover/con-leche at 4d39834,
Apache License 2.0). Part of finite-tower 0.4.0.
-/
import FiniteTower.Model.Read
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

namespace FiniteTower
open Fragment
open TowerLib TowerIndLib

universe u

variable {V : Type u} [TowerIndLib V] {adm : Name → List Nat → Prop}

/-! ## Contexts -/

/-- The invariant of an abstraction over a context: the domains are
well-denoted types and the body is well-denoted under fitting values. -/
theorem WellDenoted_mkLams (adm : Name → List Nat → Prop) (M : Name → List Nat → V) (φ : Name → Nat) :
    ∀ {Γ : List Expr} {b : Expr} {ρ : Nat → V}, CtxWD adm M φ ρ Γ →
      (∀ vs, FitsVals M φ ρ Γ vs → WellDenoted adm M φ (consList vs ρ) b) →
      WellDenoted adm M φ ρ (Expr.mkLams Γ b)
  | [], b, ρ, _, hb => hb [] trivial
  | A :: Γ, b, ρ, hctx, hb => by
    rw [Expr.mkLams_cons]
    refine WellDenoted_mkLams adm M φ hctx.1 fun vs hvs => ?_
    rw [WellDenoted_lam]
    exact ⟨(hctx.2 vs hvs).1, (hctx.2 vs hvs).2, fun x hx => hb (x :: vs) ⟨hvs, hx⟩⟩

/-- The invariant is moved by the one lifting as the interpretation is
(`interp_atCtx`). -/
theorem WellDenoted_atCtx (adm : Name → List Nat → Prop) (M : Name → List Nat → V) (φ : Name → Nat) {nF k l o d : Nat}
    {ys ihs fs os ps : List V} (ρ : Nat → V) (e : Expr)
    (hy : ys.length = d) (hi : ihs.length = l) (hf : fs.length = nF) (ho : os.length = o)
    (hk : k ≤ nF) :
    WellDenoted adm M φ (consList ys (consList ihs (consList fs (consList os (consList ps ρ)))))
        (Expr.atCtx nF k l o d e)
      ↔ WellDenoted adm M φ (consList ys (consList (fs.drop (nF - k)) (consList ps ρ))) e := by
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
theorem CtxWD_drop (adm : Name → List Nat → Prop) (M : Name → List Nat → V) (φ : Name → Nat) {ρ : Nat → V} :
    ∀ {Γ : List Expr} (i : Nat), CtxWD adm M φ ρ Γ → CtxWD adm M φ ρ (Γ.drop i)
  | [], _, _ => by rw [List.drop_nil]; trivial
  | _ :: _, 0, h => h
  | _ :: Γ, i + 1, h => by rw [List.drop_succ_cons]; exact CtxWD_drop adm M φ i h.1

/-- Fitting values under well-denoted domains satisfy the context
(`Sat`). -/
theorem Sat_of_fits (adm : Name → List Nat → Prop) (M : Name → List Nat → V) (φ : Name → Nat) {ρ : Nat → V} :
    ∀ {Γ : List Expr} {vs : List V}, CtxWD adm M φ ρ Γ → FitsVals M φ ρ Γ vs →
      Sat adm M φ Γ (consList vs ρ)
  | [], [], _, _ => trivial
  | [], _ :: _, _, hfit => hfit.elim
  | _ :: _, [], _, hfit => hfit.elim
  | A :: Γ, v :: vs, hctx, hfit => by
    rw [consList_cons, Sat_cons]
    exact ⟨Sat_of_fits adm M φ hctx.1 hfit.1, (hctx.2 vs hfit.1).1, (hctx.2 vs hfit.1).2, hfit.2⟩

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
theorem idx_fits_of_mem_Fam {ps : List V} (hbd : S.u₀ ls ≤ top (V := V)) (hb : IndSpec.DomsBounded S M ls ps)
    (hidx : ∀ (j : Nat) (c : CtorSpec), S.ctors[j]? = some c → ∀ fs,
      IndSpec.FitsFields (S := S) M ls (IndSpec.Fam (S := S) M ls ps) ps c.fields fs →
      FitsVals M (S.ψ ls) (envP ps) S.indices (IndSpec.idxVals (S := S) M ls (consList fs (envP ps)) c.idx))
    {is : List V} {t : V} (ht : t ∈ˢ IndSpec.Fam (S := S) M ls ps is) :
    FitsVals M (S.ψ ls) (envP ps) S.indices is := by
  obtain ⟨j, c, fs, hc, hfit, his, -⟩ := IndSpec.inst_of_mem_Fam (S := S) M ls hbd hb ht
  rw [his]
  exact hidx j c hc fs hfit

/-- **The motive is inhabited on the family** (without uniqueness of
decodings): by induction over the family, from the minors' typing — at
a proposition the inductive hypotheses are inhabited truth values, so
their values need not be the recursor's. -/
theorem motive_inhabited {ps : List V} (hbd : S.u₀ ls ≤ top (V := V)) (hb : IndSpec.DomsBounded S M ls ps)
    (hts : IndSpec.TelesSmall S M ls (IndSpec.Fam S M ls ps) ps) (m : V) (mins : List V)
    (hmin : ∀ j c, S.ctors[j]? = some c → IndSpec.MinorOk (S := S) M ls ps m mins j c)
    (hmo : ∀ is t, t ∈ˢ IndSpec.Fam (S := S) M ls ps is → IsTy (appList m (is.reverse ++ [t])))
    {is : List V} {t : V} (ht : t ∈ˢ IndSpec.Fam (S := S) M ls ps is) : ∃ v, v ∈ˢ appList m (is.reverse ++ [t]) := by
  refine IndSpec.Fam_induction S M ls hbd hb (fun is t => ∃ v, v ∈ˢ appList m (is.reverse ++ [t])) ?_ is t ht
  rintro is t ⟨j, c, fs, hc, hfit, rfl, rfl⟩
  have hcm := List.mem_of_getElem? hc
  have hfitF := IndSpec.FitsFields_of_sep S M ls hbd hb _ hcm hfit
  obtain ⟨ihs, hihs⟩ : ∃ ihs, ListRel (IndSpec.IhTyped S M ls ps m fs) c.recFields ihs := by
    refine ListRel.exists fun kf hkf => ?_
    obtain ⟨hf, hk, hrec⟩ := mem_recFields hkf
    have hget := IndSpec.FitsFields_get S M ls hfit hf hk
    obtain ⟨k, f⟩ := kf
    cases f with
    | ordinary _ => simp [Field.isRec] at hrec
    | container => exact absurd hget (IndSpec.not_mem_container S M ls _ ps _ _)
    | reflexive tele es =>
      have hearlier := IndSpec.FitsFields_earlier S M ls hfitF k (Nat.le_of_lt hk)
      have hsm := hts c hcm k tele es hf hk _ hearlier
      dsimp only [IhTyped]
      refine ⟨lamCtx M (S.ψ ls) _ tele fun ρ' => pickMem (appList m ((IndSpec.idxVals S M ls ρ' es).reverse ++
        [appList (fieldVal fs k) (readEnv tele.length ρ').reverse])),
        lamCtx_mem_piCtx M _ hsm ?_ ?_⟩
      all_goals
        intro ys hys
        have hmem := mem_sep.mp (IndSpec.app_mem_of_reflexive S M ls hget hys)
        simp only [readEnv_consList (FitsVals_length M _ hys)]
      · exact pickMem_mem hmem.2
      · exact hmo _ _ hmem.1
  exact ⟨_, hmin j c hc fs hfitF ihs hihs⟩

end IndSpec



end FiniteTower
