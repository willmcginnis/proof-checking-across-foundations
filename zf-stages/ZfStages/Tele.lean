/-
SPDX-License-Identifier: Apache-2.0
Copied from con-leche (github.com/leanprover/con-leche), whitepaper/Fragment/Tele.lean at commit
4d3983423b57b7aa127118e1677517e5b40b959e,
Apache License 2.0, a copy in zf-stages/LICENSE-con-leche;
by way of bounded-fragment 0.1.0 (bounded-fragment/BoundedFragment/Tele.lean); part of zf-stages 0.1.0.
CHANGED: classic file in namespace ZfStages, over the stage interface; class-free lemmas are imported from the
unchanged `Fragment.Tele`; every statement is
con-leche's text (elimination takes its bound from `interp_bdd`).
-/

import ZfStages.EnvModel
import Fragment.Tele

/-!
# Telescopes: terms and values

The bridges between the **term-level** certificates the rules carry
(`TeleFit`, `Expr.piResidual`, spines `Expr.mkAppN`) and the
**value-level** forms the environment's ι law is stated in
(`TeleFitV`, `piBodyV`, `appList`, `SpineOk`; `EnvModel.lean`):

* an argument list fits a telescope exactly when its denotations do
  (`teleFitV_of_teleFit`) — the substituted body reads as the body
  under the extended environment (`teleFitV_inst`);
* the residual of a telescope walked along terms is the body walked
  along their values, with the terms substituted in (`instChain`,
  `piResidual_of_piBodyV`), so the residual's index expressions denote
  what the body's do under the values (`interp_instChain`);
* a spine over a well-denoted head with well-denoted arguments is
  well-denoted when its values form a well-formed application chain
  (`WellDenoted_mkAppN_of_spineOk`), and a fit of values to a
  well-denoted telescope the head inhabits gives such a chain
  (`spineOk_of_teleFitV`);
* walking a telescope along fitting values: the head applied to the
  prefix lies in the residual (`mem_piBodyV`), the residual is
  well-denoted (`WellDenoted_piBodyV`), and the last value meets the
  residual's first binder (`teleFitV_snoc`).

Environments built from value lists (`consList`) and the spine
projections (`Expr.getAppFn`/`getAppArgs`) are the small vocabulary
these need.  Mirrors the `TeleFit`/`TeleFitPA` transposes and the
index pin of `ConLeche/Model/Env/Laws.lean`.
-/

namespace ZfStages
open Fragment
open ZfStages.SetLib

universe u

/-! Class-free, so not copied: `List.map_eq_of_zip`, `consList`, `consList_nil`, `consList_cons`,
`consList_append`, `consList_lt`, `consList_agree_lt`, `consList_ge`, `shiftE_consList`,
`shiftE_consList'`, `instE_consList` are imported from the unchanged `Fragment.Tele`. -/

variable {V : Type u} [SetLib V] (M : Name → List Nat → V) (φ : Name → Nat)

/-! ## Spines -/

/-- The interpretation of a spine, on values. -/
theorem interp_mkAppN_appList (ρ : Nat → V) (f : Expr) (args : List Expr) :
    interp M φ ρ (Expr.mkAppN f args) = appList (interp M φ ρ f) (args.map (interp M φ ρ)) := by
  induction args generalizing f with
  | nil => rfl
  | cons a args ih => simp [ih]

/-! Class-free, so not copied: `Expr.getAppFn`, `Expr.getAppArgs`, `Expr.getAppFn_mkAppN`,
`Expr.getAppArgs_mkAppN`, `Expr.mkAppN_const_inj`, `Expr.mkAppN_inst`, `Expr.instChain_const`,
`Expr.instChain_mkAppN` are imported from the unchanged `Fragment.Tele`. -/

/-- The substitution chain reads as the body under the arguments'
values, pushed innermost first. -/
theorem interp_instChain (ρ : Nat → V) :
    ∀ (as : List Expr) (e : Expr),
      interp M φ ρ (Expr.instChain e as) = interp M φ (consList (as.map (interp M φ ρ)).reverse ρ) e
  | [], e => rfl
  | a :: as, e => by
    rw [Expr.instChain_cons, interp_instChain ρ as, interp_inst]
    have hlen : (as.map (interp M φ ρ)).reverse.length = as.length := by simp
    rw [← hlen, shiftE_consList, instE_consList]
    simp [consList_append]

/-! ## Value walks -/

/-! Class-free (upstream `omit`s the class), so not copied: `piBodyV_env` is imported from the
unchanged `Fragment.Tele`. -/

/-- When the telescope walked under the instantiated environment
leaves a body, the substituted telescope walked under the original
one leaves that body substituted. -/
theorem piBodyV_inst (a : Expr) : ∀ (vs : List V) (e : Expr) (k : Nat) (ρ : Nat → V)
    {B' : Expr} {ρ' : Nat → V},
    piBodyV (instE k (interp M φ (shiftE k 0 ρ) a) ρ) e vs = some (B', ρ') →
    ∃ ρ'', piBodyV ρ (e.inst a k) vs = some (B'.inst a (k + vs.length), ρ'')
  | [], e, k, ρ, B', ρ', h => by
    simp [piBodyV] at h
    exact ⟨ρ, by simp [piBodyV, h.1]⟩
  | v :: vs, .pi A B, k, ρ, B', ρ', h => by
    simp only [piBodyV] at h
    have h' : piBodyV (instE (k + 1) (interp M φ (shiftE (k + 1) 0 (cons v ρ)) a) (cons v ρ))
        B vs = some (B', ρ') := by
      rw [shiftE_succ_cons, ← cons_instE]; exact h
    obtain ⟨ρ'', h''⟩ := piBodyV_inst a vs B (k + 1) (cons v ρ) h'
    refine ⟨ρ'', ?_⟩
    simp only [Expr.inst_pi, piBodyV, List.length_cons, h'']
    congr 3
    omega
  | _ :: _, .bvar _, _, _, _, _, h => by simp [piBodyV] at h
  | _ :: _, .sort _, _, _, _, _, h => by simp [piBodyV] at h
  | _ :: _, .const _ _, _, _, _, _, h => by simp [piBodyV] at h
  | _ :: _, .app _ _, _, _, _, _, h => by simp [piBodyV] at h
  | _ :: _, .lam _ _, _, _, _, _, h => by simp [piBodyV] at h

/-- **The residual is the substitution chain of the body**: walking a
telescope along terms leaves the body the values leave, with the terms
substituted in. -/
theorem piResidual_of_piBodyV (ρ : Nat → V) :
    ∀ {as : List Expr} {T R B : Expr} {ρ' : Nat → V},
      Expr.piResidual T as = some R →
      piBodyV ρ T (as.map (interp M φ ρ)) = some (B, ρ') → R = Expr.instChain B as
  | [], T, R, B, _, h1, h2 => by
    rw [List.map_nil, piBodyV_nil] at h2
    simp only [Expr.piResidual_nil, Option.some.injEq] at h1
    simp only [Option.some.injEq, Prod.mk.injEq] at h2
    rw [← h1, h2.1]; rfl
  | a :: as, .pi A B₀, R, B, ρ', h1, h2 => by
    rw [Expr.piResidual_pi_cons] at h1
    simp only [List.map_cons, piBodyV] at h2
    -- transport the value walk under `cons ⟦a⟧ ρ` to a walk of the substituted body under `ρ`
    rw [← instE_zero, ← shiftE_zero_zero (ρ := ρ)] at h2
    obtain ⟨ρ'', h''⟩ := piBodyV_inst M φ a _ B₀ 0 ρ h2
    rw [List.length_map, Nat.zero_add] at h''
    rw [piResidual_of_piBodyV ρ h1 h'']
    rfl
  | _ :: _, .bvar _, _, _, _, h, _ => by simp [Expr.piResidual] at h
  | _ :: _, .sort _, _, _, _, h, _ => by simp [Expr.piResidual] at h
  | _ :: _, .const _ _, _, _, _, h, _ => by simp [Expr.piResidual] at h
  | _ :: _, .app _ _, _, _, _, h, _ => by simp [Expr.piResidual] at h
  | _ :: _, .lam _ _, _, _, _, h, _ => by simp [Expr.piResidual] at h

/-! ## Fits -/

/-- A fit to a substituted telescope with enough syntactic binders is
a fit under the instantiated environment.  (Without the binders a
substitution could create the telescope — `(x : Type) → x` at a
function type — and the value walk, which never substitutes, would
stop short.) -/
theorem teleFitV_inst (a : Expr) : ∀ (vs : List V) (e : Expr) (k : Nat) (ρ : Nat → V),
    e.hasPis vs.length = true →
    (TeleFitV M φ ρ (e.inst a k) vs ↔
      TeleFitV M φ (instE k (interp M φ (shiftE k 0 ρ) a) ρ) e vs)
  | [], _, _, _, _ => ⟨fun _ => TeleFitV_nil M φ _ _, fun _ => TeleFitV_nil M φ _ _⟩
  | v :: vs, .pi A B, k, ρ, h => by
    simp only [Expr.inst_pi, TeleFitV]
    rw [interp_inst, teleFitV_inst a vs B (k + 1) (cons v ρ) (by simpa using h),
      shiftE_succ_cons, cons_instE]
  | _ :: _, .bvar _, _, _, h => by simp [Expr.hasPis] at h
  | _ :: _, .sort _, _, _, h => by simp [Expr.hasPis] at h
  | _ :: _, .const _ _, _, _, h => by simp [Expr.hasPis] at h
  | _ :: _, .app _ _, _, _, h => by simp [Expr.hasPis] at h
  | _ :: _, .lam _ _, _, _, h => by simp [Expr.hasPis] at h

/-- **Terms fit when their values do**, on a telescope with the
spine's length of syntactic binders. -/
theorem teleFitV_of_teleFit (ρ : Nat → V) :
    ∀ {as : List Expr} {T : Expr}, T.hasPis as.length = true →
      TeleFit M φ ρ T as → TeleFitV M φ ρ T (as.map (interp M φ ρ))
  | [], _, _, _ => TeleFitV_nil M φ _ _
  | a :: as, .pi A B, hp, h => by
    obtain ⟨hmem, hfit⟩ := h
    refine ⟨hmem, ?_⟩
    have hp' : B.hasPis as.length = true := by simpa using hp
    have := teleFitV_of_teleFit ρ (Expr.hasPis_inst a B 0 _ hp') hfit
    rw [teleFitV_inst M φ a _ B 0 ρ (by simpa using hp'), shiftE_zero_zero, instE_zero] at this
    exact this
  | _ :: _, .bvar _, _, h => h.elim
  | _ :: _, .sort _, _, h => h.elim
  | _ :: _, .const _ _, _, h => h.elim
  | _ :: _, .app _ _, _, h => h.elim
  | _ :: _, .lam _ _, _, h => h.elim

/-! ## Application chains -/

/-- The invariant of a spine gives the invariant of its head and of
every argument. -/
theorem WellDenoted_mkAppN {ρ : Nat → V} :
    ∀ {f : Expr} {args : List Expr}, WellDenoted M φ ρ (Expr.mkAppN f args) →
      WellDenoted M φ ρ f ∧ ∀ a ∈ args, WellDenoted M φ ρ a
  | _, [], h => ⟨h, by simp⟩
  | f, a :: args, h => by
    rw [Expr.mkAppN_cons] at h
    obtain ⟨h1, h2⟩ := WellDenoted_mkAppN h
    rw [WellDenoted_app] at h1
    refine ⟨h1.1, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h1.2.1
    · exact h2 b hb


/-- A spine is well-denoted when its head and arguments are and their
values form a well-formed application chain. -/
theorem WellDenoted_mkAppN_of_spineOk (ρ : Nat → V) :
    ∀ {f : Expr} {args : List Expr}, WellDenoted M φ ρ f → (∀ a ∈ args, WellDenoted M φ ρ a) →
      SpineOk (interp M φ ρ f) (args.map (interp M φ ρ)) → WellDenoted M φ ρ (Expr.mkAppN f args)
  | _, [], hf, _, _ => hf
  | f, a :: args, hf, has, hok => by
    obtain ⟨happ, hrest⟩ := hok
    rw [Expr.mkAppN_cons]
    refine WellDenoted_mkAppN_of_spineOk ρ ?_ (fun b hb => has b (List.mem_cons_of_mem a hb)) hrest
    rw [WellDenoted_app]
    exact ⟨hf, has a List.mem_cons_self, happ⟩

/-- Values fitting a well-denoted telescope the head inhabits form a
well-formed application chain. -/
theorem spineOk_of_teleFitV :
    ∀ {vs : List V} {T : Expr} {ρ : Nat → V} {f : V}, WellDenoted M φ ρ T →
      f ∈ˢ interp M φ ρ T → TeleFitV M φ ρ T vs → SpineOk f vs
  | [], _, _, _, _, _, _ => by exact trivial
  | v :: vs, .pi A B, ρ, f, hT, hf, hfit => by
    obtain ⟨hmem, hfit'⟩ := hfit
    rw [WellDenoted_pi] at hT
    rw [interp_pi] at hf
    exact ⟨appliesTo_of_mem_piR hf hT.2.1 hmem,
      spineOk_of_teleFitV (hT.2.2.1 v hmem) (app_mem_piV (interp_bdd ..) hf hmem) hfit'⟩
  | _ :: _, .bvar _, _, _, _, _, h => h.elim
  | _ :: _, .sort _, _, _, _, _, h => h.elim
  | _ :: _, .const _ _, _, _, _, _, h => h.elim
  | _ :: _, .app _ _, _, _, _, _, h => h.elim
  | _ :: _, .lam _ _, _, _, _, _, h => h.elim

/-! ## Walking a telescope along values -/

/-- The head applied to a fitting prefix lies in the residual. -/
theorem mem_piBodyV :
    ∀ {vs : List V} {T B : Expr} {ρ ρ' : Nat → V} {f : V},
      f ∈ˢ interp M φ ρ T → TeleFitV M φ ρ T vs → piBodyV ρ T vs = some (B, ρ') →
      appList f vs ∈ˢ interp M φ ρ' B
  | [], T, B, ρ, ρ', f, hf, _, h => by
    simp only [piBodyV_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hf
  | v :: vs, .pi A B₀, B, ρ, ρ', f, hf, hfit, h => by
    obtain ⟨hv, hfit'⟩ := hfit
    simp only [piBodyV] at h
    rw [interp_pi] at hf
    rw [appList_cons]
    exact mem_piBodyV (app_mem_piV (interp_bdd ..) hf hv) hfit' h
  | _ :: _, .bvar _, _, _, _, _, _, h, _ => h.elim
  | _ :: _, .sort _, _, _, _, _, _, h, _ => h.elim
  | _ :: _, .const _ _, _, _, _, _, _, h, _ => h.elim
  | _ :: _, .app _ _, _, _, _, _, _, h, _ => h.elim
  | _ :: _, .lam _ _, _, _, _, _, _, h, _ => h.elim

/-- The residual of a well-denoted telescope walked along fitting values
is well-denoted. -/
theorem WellDenoted_piBodyV :
    ∀ {vs : List V} {T B : Expr} {ρ ρ' : Nat → V},
      WellDenoted M φ ρ T → TeleFitV M φ ρ T vs → piBodyV ρ T vs = some (B, ρ') → WellDenoted M φ ρ' B
  | [], T, B, ρ, ρ', hT, _, h => by
    simp only [piBodyV_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hT
  | v :: vs, .pi A B₀, B, ρ, ρ', hT, hfit, h => by
    obtain ⟨hv, hfit'⟩ := hfit
    simp only [piBodyV] at h
    rw [WellDenoted_pi] at hT
    exact WellDenoted_piBodyV (hT.2.2.1 v hv) hfit' h
  | _ :: _, .bvar _, _, _, _, _, h, _ => h.elim
  | _ :: _, .sort _, _, _, _, _, h, _ => h.elim
  | _ :: _, .const _ _, _, _, _, _, h, _ => h.elim
  | _ :: _, .app _ _, _, _, _, _, h, _ => h.elim
  | _ :: _, .lam _ _, _, _, _, _, h, _ => h.elim

/-- A fit of a prefix and one more value: the prefix leaves a binder,
whose domain the last value meets. -/
theorem teleFitV_snoc :
    ∀ {vs : List V} {v : V} {T : Expr} {ρ : Nat → V},
      TeleFitV M φ ρ T (vs ++ [v]) →
      ∃ (A : Expr) (B : Expr) (ρ' : Nat → V),
        piBodyV ρ T vs = some (.pi A B, ρ') ∧ TeleFitV M φ ρ T vs ∧
          v ∈ˢ interp M φ ρ' A
  | [], v, .pi A B, ρ, h => ⟨A, B, ρ, by simp [piBodyV], TeleFitV_nil M φ _ _, h.1⟩
  | w :: vs, v, .pi A₀ B₀, ρ, h => by
    obtain ⟨hw, h'⟩ := h
    obtain ⟨A, B, ρ', hb, hfit, hv⟩ := teleFitV_snoc h'
    exact ⟨A, B, ρ', by simpa [piBodyV] using hb, ⟨hw, hfit⟩, hv⟩
  | [], _, .bvar _, _, h => h.elim
  | [], _, .sort _, _, h => h.elim
  | [], _, .const _ _, _, h => h.elim
  | [], _, .app _ _, _, h => h.elim
  | [], _, .lam _ _, _, h => h.elim
  | _ :: _, _, .bvar _, _, h => h.elim
  | _ :: _, _, .sort _, _, h => h.elim
  | _ :: _, _, .const _ _, _, h => h.elim
  | _ :: _, _, .app _ _, _, h => h.elim
  | _ :: _, _, .lam _ _, _, h => h.elim

end ZfStages
