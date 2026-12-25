/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: `ChecksGiven.blockModel`, `etaModel` and `value_of_proof` restate con-leche's `Checks.blockModel` and `model_exists`, its ModularModel.lean and Main.lean at 4d39834, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche, as
BoundedFragment/Choice/All.lean has them, modified: for lists checked with structure eta.)
New in bounded-fragment. The proof of `EtaModelStatement`.
-/
import BoundedFragment.Eta.ModelStatement
import BoundedFragment.Eta.ModelProof.Install
import BoundedFragment.Eta.ModelProof.Lists
import BoundedFragment.Eta.Expand
import BoundedFragment.Eta.ProjectorsBelow
import BoundedFragment.Eta.EtaSound

/-!
# The model of a list of declarations checked with structure eta

The model is built along the list, as in Choice/All.lean. A definition or a theorem goes in by the soundness of the rules with structure eta (EtaSound.lean), at the model of what comes before it (`DefOk.extend`, `ThmOk.extend`); an inductive type, an axiom
and the quotient constants go in by the steps there are. The new rule asks one thing more of the list: where a type is covered, its constructors and its recursor are (`BlocksCovered`), which `CoversAll` has already.
-/

namespace BoundedFragment.Eta
open Fragment BoundedFragment.SetLib

universe u

variable {V : Type u} [IndLib V] {adm : Name → List Nat → Prop} [LevelOracle] {E : Env} {φ : Name → Nat}

/-! ## A closed term that has a type -/

/-- A type that the rules find to be one is well denoted, and a type, in every model. -/
theorem type_value (m : BlockModel V adm E) (hE : EnvBelow adm (bound (V := V)) E) (hs : Env.Scoped E) (hC : BlocksCovered adm (bound (V := V)) E) {F s : Expr} {u : Level}
    (hF : Infer E [] F s) (hu : Red E [] s (.sort u)) (hb : Below adm (bound (V := V)) φ F) (ρ : Nat → V) :
    WellDenoted m.M φ ρ F ∧ interp m.M φ ρ F ∈ˢ typeU (Level.eval φ u) :=
  Infer.mem_typeU_of (infer_sound (m := m) (φ := φ) expand_value BoundedFragment.projectors_below hE hs hC hF ctxBelow_nil hb)
    (red_sound (m := m) (φ := φ) expand_value BoundedFragment.projectors_below hE hs hC hu ctxBelow_nil (infer_belowTy BoundedFragment.projectors_below hE hC hF ctxBelow_nil hb)) (Sat_nil m.M φ ρ)

/-- **A closed term is a member of a type equal to its own**, in every model (`BoundedFragment.value_of_proof`, by the rules with structure eta). -/
theorem value_of_proof (m : BlockModel V adm E) (hE : EnvBelow adm (bound (V := V)) E) (hs : Env.Scoped E) (hC : BlocksCovered adm (bound (V := V)) E) {t T F s : Expr} {u : Level}
    (hF : Infer E [] F s) (hu : Red E [] s (.sort u)) (hbF : Below adm (bound (V := V)) φ F)
    (hbt : Below adm (bound (V := V)) φ t) (ht : Infer E [] t T) (hd : DefEq E [] T F) (ρ : Nat → V) :
    WellDenoted m.M φ ρ t ∧ interp m.M φ ρ t ∈ˢ interp m.M φ ρ F := by
  obtain ⟨hwt, hwT, hTT, hm⟩ := infer_sound (m := m) (φ := φ) expand_value BoundedFragment.projectors_below hE hs hC ht ctxBelow_nil hbt ρ (Sat_nil m.M φ ρ)
  obtain ⟨hwF, hmF⟩ := type_value m hE hs hC hF hu hbF ρ
  refine ⟨hwt, ?_⟩
  rwa [defeq_sound (m := m) (φ := φ) expand_value BoundedFragment.projectors_below hE hs hC hd ctxBelow_nil (infer_belowTy BoundedFragment.projectors_below hE hC ht ctxBelow_nil hbt) (belowTy_of_below hbF) ρ
    (Sat_nil m.M φ ρ) hwT hwF hTT.ne_pt (IsTy_of_mem_typeU hmF).ne_pt] at hm

/-! ## One declaration -/

omit [IndLib V] in
/-- A term with a type is closed below its context (con-leche's `Infer.closedAt`). -/
theorem closedAt_of_infer : ∀ {Γ : List Expr} {e T : Expr}, Infer E Γ e T → e.closedAt Γ.length = true
  | _, _, _, .bvar h => by
    simp only [Expr.closedAt, decide_eq_true_eq]
    exact (List.getElem?_eq_some_iff.mp h).1
  | _, _, _, .sort => rfl
  | _, _, _, .const _ _ => rfl
  | _, _, _, .pi hA _ hB _ => by
    simp only [Expr.closedAt, Bool.and_eq_true]
    exact ⟨closedAt_of_infer hA, closedAt_of_infer hB⟩
  | _, _, _, .lam hA _ hb => by
    simp only [Expr.closedAt, Bool.and_eq_true]
    exact ⟨closedAt_of_infer hA, closedAt_of_infer hb⟩
  | _, _, _, .app hf _ ha _ => by
    simp only [Expr.closedAt, Bool.and_eq_true]
    exact ⟨closedAt_of_infer hf, closedAt_of_infer ha⟩
  | _, _, _, .letE hT _ hv _ hb => by
    simp only [Expr.closedAt, Bool.and_eq_true]
    exact ⟨⟨closedAt_of_infer hT, closedAt_of_infer hv⟩, Expr.closedAt_of_inst (Nat.zero_le _) (closedAt_of_infer hb)⟩

omit [IndLib V] in
/-- Every constant in a term with a type is stored (con-leche's `Infer.consts`). -/
theorem consts_of_infer : ∀ {Γ : List Expr} {e T : Expr}, Infer E Γ e T → ∀ c ∈ e.consts, (E.find? c).isSome
  | _, _, _, .bvar _ => fun _ hc => by simp [Expr.consts] at hc
  | _, _, _, .sort => fun _ hc => by simp [Expr.consts] at hc
  | _, _, _, .const hfind _ => fun _ hc => by
    simp only [Expr.consts, List.mem_singleton] at hc
    subst hc
    rw [hfind]
    rfl
  | _, _, _, .pi hA _ hB _ => fun c hc => by
    simp only [Expr.consts, List.mem_append] at hc
    exact hc.elim (consts_of_infer hA c) (consts_of_infer hB c)
  | _, _, _, .lam hA _ hb => fun c hc => by
    simp only [Expr.consts, List.mem_append] at hc
    exact hc.elim (consts_of_infer hA c) (consts_of_infer hb c)
  | _, _, _, .app hf _ ha _ => fun c hc => by
    simp only [Expr.consts, List.mem_append] at hc
    exact hc.elim (consts_of_infer hf c) (consts_of_infer ha c)
  | _, _, _, .letE hT _ hv _ hb => fun c hc => by
    simp only [Expr.consts, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact consts_of_infer hT c hc
    · exact consts_of_infer hv c hc
    · exact consts_of_infer hb c (Expr.consts_of_inst hc)

/-- What an accepted definition is, without its judgments: its type and value are in scope, and in every model the value is a member of the type. -/
theorem DefOk.member {c : Name} {ci : ConstInfo} (h : DefOk E c ci) : ∃ v, ci.kind = .defn v ∧ Expr.Scoped E ci.lparams 0 ci.type ∧ Expr.Scoped E ci.lparams 0 v ∧
    ∀ (m : BlockModel V adm E), EnvBelow adm (bound (V := V)) E → Env.Scoped E → BlocksCovered adm (bound (V := V)) E → CIBelow adm (bound (V := V)) c ci →
      ∀ (φ : Name → Nat) (ρ : Nat → V) (ls : List Level), ls.length = ci.lparams.length → adm c (ls.map (Level.eval φ)) →
        WellDenoted m.M φ ρ (ci.type.instL ci.lparams ls) ∧ IsTy (interp m.M φ ρ (ci.type.instL ci.lparams ls)) ∧
        WellDenoted m.M φ ρ (v.instL ci.lparams ls) ∧ interp m.M φ ρ (v.instL ci.lparams ls) ∈ˢ interp m.M φ ρ (ci.type.instL ci.lparams ls) := by
  obtain ⟨-, ⟨s, u, hT, hu⟩, ⟨v, T, hk, hv, hd, hpv⟩, hpT⟩ := h
  refine ⟨v, hk, ⟨closedAt_of_infer hT, consts_of_infer hT, hpT⟩, ⟨closedAt_of_infer hv, consts_of_infer hv, hpv⟩, fun m hE hs hC hci φ ρ ls hls hadm => ?_⟩
  obtain ⟨hbT, hbv, -⟩ := hci φ ls hls hadm
  replace hbv := hbv v (by simp only [ConstInfo.value?, hk, ConstKind.value?])
  rw [below_instL] at hbT hbv
  obtain ⟨hw, hm⟩ := type_value m hE hs hC hT hu hbT ρ
  obtain ⟨hwv, hmv⟩ := value_of_proof m hE hs hC hT hu hbT hbv hv hd ρ
  rw [WellDenoted_instL, WellDenoted_instL, interp_instL, interp_instL]
  exact ⟨hw, IsTy_of_mem_typeU hm, hwv, hmv⟩

omit [LevelOracle] in
/-- A model of one constant more, in which every old constant keeps its set, extends the model there was. -/
theorem extendsTo_one {c : Name} {ci : ConstInfo} (hs : Env.Scoped E) {m : BlockModel V adm E} (hh : Holds adm E m.M) (m' : BlockModel V adm (E.add c ci))
    (hag : ∀ n, (E.find? n).isSome → ∀ ls, m'.M n ls = m.M n ls) (hk : ∀ nP nM nMin nI rules, ci.kind ≠ .recursor nP nM nMin nI rules) : ExtendsTo m m' := by
  refine ⟨hag, proofsPt_of_model m'.toEnvModel, Holds.apply (d := .defn c ci) hs hh (fun n hn ls => (hag n hn ls).symm) fun n ci' hl => ?_⟩
  simp only [Decl.stores, Decl.apply, Env.add, Env.empty, List.lookup] at hl
  split at hl
  · cases hl
    rename_i hnc
    obtain rfl : n = c := beq_iff_eq.mp hnc
    exact m'.toEnvModel.modelOf (by rw [Env.find?_add, ite_eq_left rfl]) hk
  · cases hl

/-- **A definition accepted with structure eta extends the model.** -/
theorem DefOk.extend {c : Name} {ci : ConstInfo} (h : DefOk E c ci) (hs : Env.Scoped E) (hE : EnvBelow adm (bound (V := V)) E) (hC : BlocksCovered adm (bound (V := V)) E)
    (hci : CIBelow adm (bound (V := V)) c ci) (m : BlockModel V adm E) (hh : Holds adm E m.M) : Env.Scoped (E.add c ci) ∧ ∃ m' : BlockModel V adm (E.add c ci), ExtendsTo m m' := by
  obtain ⟨v, hk, hts, hvs, hx⟩ := h.member (V := V) (adm := adm)
  refine ⟨hs.add h.1 hts (fun v' hv' => ?_) (fun _ _ _ _ _ hk' => by rw [hk] at hk'; cases hk'), ?_⟩
  · simp only [ConstInfo.value?, hk, ConstKind.value?, Option.some.injEq] at hv'
    exact hv' ▸ hvs
  · obtain ⟨m', hag, -⟩ := install_value hs m h.1 hk hts hvs (hx m hE hs hC hci)
    exact ⟨m', extendsTo_one hs hh m' hag fun _ _ _ _ _ hk' => by rw [hk] at hk'; cases hk'⟩

/-- **A theorem accepted with structure eta extends the model**: its constant is stored without a value, and has the value of its proof. -/
theorem ThmOk.extend {c : Name} {ci : ConstInfo} {v : Expr} (h : ThmOk E c ci v) (hs : Env.Scoped E) (hE : EnvBelow adm (bound (V := V)) E) (hC : BlocksCovered adm (bound (V := V)) E)
    (hD : DeclBelow adm (bound (V := V)) (.thm c ci v)) (m : BlockModel V adm E) (hh : Holds adm E m.M) :
    Env.Scoped (E.add c ci) ∧ ∃ m' : BlockModel V adm (E.add c ci), ExtendsTo m m' := by
  obtain ⟨hk, hd, -⟩ := h
  obtain ⟨v', hk', hts, hvs, hx⟩ := hd.member (V := V) (adm := adm)
  obtain rfl := ConstKind.defn.inj hk'
  obtain ⟨ps, T, k⟩ := ci
  simp only at hk
  subst hk
  refine ⟨hs.add hd.1 hts (fun v' hv' => by simp [ConstInfo.value?, ConstKind.value?] at hv') (fun _ _ _ _ _ hk' => by cases hk'), ?_⟩
  obtain ⟨m', hag, -⟩ := install_assumed (c := c) hs m hd.1 hts (fun ls => defVal m.M ⟨ps, T, .defn v⟩ v ls) fun φ ρ ls hls hadm => by
    obtain ⟨h1, h2, -, h4⟩ := hx m hE hs hC (ciBelow_defn_of_thm hD) φ ρ ls hls hadm
    refine ⟨h1, h2, ?_⟩
    rw [defVal_eq hvs (fun _ _ _ => rfl) φ ρ hls]
    exact h4
  exact ⟨m', extendsTo_one hs hh m' hag fun _ _ _ _ _ hk' => by cases hk'⟩

/-! ## The list -/

/-- **Installing a list checked with structure eta preserves having a model.** -/
theorem ChecksGiven.blockModel {q : Bool} {ds : List Decl} (hc : ChecksGiven q E ds) :
    (NeedsSort ds → 0 < bound (V := V)) → Env.Scoped E → EnvBelow adm (bound (V := V)) E → DeclsBelow adm (bound (V := V)) ds →
    (∀ S, Decl.ind S ∈ ds → S.nest = none) → BlocksCovered adm (bound (V := V)) (applyAll ds E) →
    (Decl.defn "Quot.sound" soundCI ∈ ds → SoundCovered adm) →
    ∀ m : BlockModel V adm E, ProofsPt adm E m.M → Holds adm E m.M →
      Env.Scoped (applyAll ds E) ∧ ∃ m' : BlockModel V adm (applyAll ds E), ExtendsTo m m' := by
  induction hc with
  | nil => intro _ hs _ _ _ _ _ m hp hh; exact ⟨hs, m, fun _ _ _ => rfl, hp, hh⟩
  | @ok q E d ds h _ h' ih =>
    intro hb hs hE hds hpl hcov hsd m hp hh
    have hC : BlocksCovered adm (bound (V := V)) E := fun S hS => hcov S (h'.find?_context (h.find?_context hS))
    have hd := hds d List.mem_cons_self
    obtain ⟨hs₁, m₁, hag₁, hp₁, hh₁⟩ : Env.Scoped (d.apply E) ∧ ∃ m₁ : BlockModel V adm (d.apply E), ExtendsTo m m₁ := by
      cases d with
      | defn c ci => exact DefOk.extend h hs hE hC hd m hh
      | thm c ci v => exact ThmOk.extend h hs hE hC hd m hh
      | ind S =>
        have h1 := h.ind_checks
        exact ⟨Checks.scoped h1 hs, Checks.blockModel h1 hs hE (fun d' hd' => hds d' (by simp_all)) (fun S hS => hpl S (by simp_all)) m hp hh⟩
      | hole _ _ _ => exact h.elim
    obtain ⟨hs₂, m₂, hag₂, hp₂, hh₂⟩ := ih (fun h => hb (h.mono fun _ => List.mem_cons_of_mem _)) hs₁ (envBelow_apply hE hd)
      (fun d' hd' => hds d' (List.mem_cons_of_mem _ hd')) (fun S hS => hpl S (List.mem_cons_of_mem _ hS)) hcov
      (fun h => hsd (List.mem_cons_of_mem _ h)) m₁ hp₁ hh₁
    exact ⟨hs₂, m₂, fun n hn ls => (hag₂ n (isSome_find?_apply hn d) ls).trans (hag₁ n hn ls), hp₂, hh₂⟩
  | @given q E gs ds h h' ih =>
    intro hb hs hE hds hpl hcov hsd m hp hh
    rw [BoundedFragment.ChecksGiven.applyAll_append] at hcov ⊢
    have hg : DeclsBelow adm (bound (V := V)) gs := fun d hd => hds d (List.mem_append_left _ hd)
    obtain ⟨hs₁, m₁, hag₁, hp₁, hh₁⟩ := h.extend hs hE hg
      (fun S hS => hcov S (h'.find?_context (h.find?_context hS))) (fun h => hsd (List.mem_append_left _ h)) (fun h => hb (h.mono fun _ => List.mem_append_left _)) m hp hh
    obtain ⟨hs₂, m₂, hag₂, hp₂, hh₂⟩ := ih (fun h => hb (h.mono fun _ => List.mem_append_right _)) hs₁ (envBelow_given hE hg) (fun d hd => hds d (List.mem_append_right _ hd))
      (fun S hS => hpl S (List.mem_append_right _ hS)) hcov (fun h => hsd (List.mem_append_right _ h)) m₁ hp₁ hh₁
    refine ⟨hs₂, m₂, fun n hn ls => (hag₂ n ?_ ls).trans (hag₁ n hn ls), hp₂, hh₂⟩
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.1 hn
    rw [h.find?_context hci]; rfl

omit [LevelOracle] in
/-- **A list of declarations checked with structure eta, without nested inductive types and with level values covered below a bound above 0, has a model of its constants, and no closed term within the bound proves `∀ p : Prop, p`.** -/
theorem etaModel : EtaModelStatement.{u} := by
  intro _ V _ ds h adm hb hcov hpl
  obtain ⟨hsc, m, -, -, hh⟩ := h.blockModel (fun _ => hb) Env.Scoped.empty envBelow_empty hcov.below hpl hcov.blocks hcov.sound
    (BlockModel.empty (V := V) adm fun _ _ => pt) (fun _ _ hf => by simp at hf) (Holds.empty _ _)
  have hE := envBelow_applyAll_empty hcov.below
  refine ⟨⟨m, fun n ci ⟨d, hd, hm⟩ => hh n ci (h.find?_of_stores hd hm), fun hq => ?_⟩, fun φ t T hbt ht hd => ?_⟩
  · have hf : ∀ p ∈ quotStores, (applyAll ds Env.empty).find? p.1 = some p.2 := fun p hp => by
      obtain ⟨d, hd, hm⟩ := hq p hp
      exact h.find?_of_stores hd hm
    exact lift_computes m.toEnvModel hf (hE _ _ (hf ("Quot.lift", liftCI) (by simp [quotStores])))
  · have h1 := (value_of_proof m hE hsc hcov.blocks (φ := φ) (F := .pi (.sort .zero) (.bvar 0)) (.pi .sort .refl (.bvar (A := .sort .zero) rfl) .refl) .refl
      (below_pi.2 ⟨below_sort.2 hb, trivial⟩) hbt ht hd fun _ => pt).2
    exact of_mem_truthVal (app_mem_piV (B := fun x => x) h1 (mem_typeU_zero.2 (truthVal_mem_univ_zero False)))

end BoundedFragment.Eta
