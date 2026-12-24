/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the link package bounded-fragment/link/ 0.10.1. New: the parts of a well-typed term, each with the values its variables have there. It imports only core packages (no Mathlib).
-/
import BoundedFragment.Sound
import BoundedFragment.BlockModel

/-!
# The parts of a term, and what is known of them

con-leche's rules type a term as a whole. To say something of a part of it, such as what is written for one projection inside a long proof, one needs to know where the part stands: which values its variables may have.
`PartAt M φ t ρ e ρ'`: to work out the value of `t` at `ρ` one works out the value of its part `e` at `ρ'`. Under a binder the variable has any value in the binder's type, and in the body of a `let` the value of the `let`.

`typed_part`: each part of a well-typed term is well typed where it stands. (con-leche's rule for `let` types the body with the value put in for the variable, so what is typed there is the part with such values put in, `putIn`.)
-/

namespace BoundedFragmentLink

open Fragment BoundedFragment BoundedFragment.SetLib BoundedFragment.UnivLib BoundedFragment.IndLib

universe u

/-- **The part `e` of the term `t`, and the values its variables have there**, when those of `t` are `ρ`. -/
inductive PartAt {V : Type u} [BoundedFragment.SetLib V] (M : Name → List Nat → V) (φ : Name → Nat) : Expr → (Nat → V) → Expr → (Nat → V) → Prop
  | whole {t ρ} : PartAt M φ t ρ t ρ
  | fn {f a ρ e ρ'} : PartAt M φ f ρ e ρ' → PartAt M φ (.app f a) ρ e ρ'
  | arg {f a ρ e ρ'} : PartAt M φ a ρ e ρ' → PartAt M φ (.app f a) ρ e ρ'
  | lamType {A b ρ e ρ'} : PartAt M φ A ρ e ρ' → PartAt M φ (.lam A b) ρ e ρ'
  | lamBody {A b ρ x e ρ'} : x ∈ˢ interp M φ ρ A → PartAt M φ b (cons x ρ) e ρ' → PartAt M φ (.lam A b) ρ e ρ'
  | piType {A b ρ e ρ'} : PartAt M φ A ρ e ρ' → PartAt M φ (.pi A b) ρ e ρ'
  | piBody {A b ρ x e ρ'} : x ∈ˢ interp M φ ρ A → PartAt M φ b (cons x ρ) e ρ' → PartAt M φ (.pi A b) ρ e ρ'
  | letType {T v b ρ e ρ'} : PartAt M φ T ρ e ρ' → PartAt M φ (.letE T v b) ρ e ρ'
  | letValue {T v b ρ e ρ'} : PartAt M φ v ρ e ρ' → PartAt M φ (.letE T v b) ρ e ρ'
  | letBody {T v b ρ e ρ'} : PartAt M φ b (cons (interp M φ ρ v) ρ) e ρ' → PartAt M φ (.letE T v b) ρ e ρ'

/-! ## Values put in for variables, one after the other -/

/-- Terms put in for variables: each pair is a variable's number and the term. -/
def putIn : List (Nat × Expr) → Expr → Expr
  | [], e => e
  | (k, a) :: σ, e => putIn σ (e.inst a k)

/-- The same under a binder. -/
def up (σ : List (Nat × Expr)) : List (Nat × Expr) := σ.map fun p => (p.1 + 1, p.2)

theorem putIn_app (f a : Expr) : ∀ σ, putIn σ (.app f a) = .app (putIn σ f) (putIn σ a)
  | [] => rfl
  | (k, x) :: σ => putIn_app (f.inst x k) (a.inst x k) σ
theorem putIn_lam (A b : Expr) : ∀ σ, putIn σ (.lam A b) = .lam (putIn σ A) (putIn (up σ) b)
  | [] => rfl
  | (k, x) :: σ => putIn_lam (A.inst x k) (b.inst x (k + 1)) σ
theorem putIn_pi (A b : Expr) : ∀ σ, putIn σ (.pi A b) = .pi (putIn σ A) (putIn (up σ) b)
  | [] => rfl
  | (k, x) :: σ => putIn_pi (A.inst x k) (b.inst x (k + 1)) σ
theorem putIn_letE (T v b : Expr) : ∀ σ, putIn σ (.letE T v b) = .letE (putIn σ T) (putIn σ v) (putIn (up σ) b)
  | [] => rfl
  | (k, x) :: σ => putIn_letE (T.inst x k) (v.inst x k) (b.inst x (k + 1)) σ
theorem putIn_const (c : Name) (ls : List Level) : ∀ σ, putIn σ (.const c ls) = .const c ls
  | [] => rfl
  | (_, _) :: σ => putIn_const c ls σ
theorem putIn_mkAppN (σ : List (Nat × Expr)) : ∀ (as : List Expr) (f : Expr), putIn σ (Expr.mkAppN f as) = Expr.mkAppN (putIn σ f) (as.map (putIn σ))
  | [], _ => rfl
  | a :: as, f => by rw [Expr.mkAppN_cons, putIn_mkAppN σ as, putIn_app]; rfl
theorem putIn_snoc (a b : Expr) : ∀ σ, (putIn σ b).inst a = putIn (σ ++ [(0, a)]) b
  | [] => rfl
  | (k, x) :: σ => putIn_snoc a (b.inst x k) σ

variable {V : Type u} [BoundedFragment.IndLib V]

/-- The values of the variables before the terms were put in. -/
noncomputable def before (M : Name → List Nat → V) (φ : Name → Nat) : List (Nat × Expr) → (Nat → V) → (Nat → V)
  | [], ρ => ρ
  | (k, a) :: σ, ρ => instE k (interp M φ (shiftE k 0 (before M φ σ ρ)) a) (before M φ σ ρ)

variable {M : Name → List Nat → V} {φ : Name → Nat}

theorem interp_putIn (ρ : Nat → V) : ∀ (σ : List (Nat × Expr)) (e : Expr), interp M φ ρ (putIn σ e) = interp M φ (before M φ σ ρ) e
  | [], _ => rfl
  | (k, a) :: σ, e => by rw [putIn, interp_putIn ρ σ, interp_inst]; rfl

theorem before_up (x : V) (ρ : Nat → V) : ∀ σ, before M φ (up σ) (cons x ρ) = cons x (before M φ σ ρ)
  | [] => rfl
  | (k, a) :: σ => by
    show instE (k + 1) (interp M φ (shiftE (k + 1) 0 (before M φ (up σ) (cons x ρ))) a) (before M φ (up σ) (cons x ρ)) = _
    rw [before_up x ρ σ, shiftE_succ_cons, ← cons_instE]
    rfl

theorem before_snoc (a : Expr) (ρ : Nat → V) : ∀ σ, before M φ (σ ++ [(0, a)]) ρ = before M φ σ (cons (interp M φ ρ a) ρ)
  | [] => by show instE 0 (interp M φ (shiftE 0 0 ρ) a) ρ = _; rw [shiftE_zero_zero, instE_zero]; rfl
  | (k, x) :: σ => by
    show instE k (interp M φ (shiftE k 0 (before M φ (σ ++ [(0, a)]) ρ)) x) (before M φ (σ ++ [(0, a)]) ρ) = _
    rw [before_snoc a ρ σ]
    rfl

/-! ## The parts of a well-typed term -/

/-- The same under `n` binders. -/
def upBy (n : Nat) (σ : List (Nat × Expr)) : List (Nat × Expr) := σ.map fun p => (p.1 + n, p.2)

/-- A variable bound by one of the last `n` binders stays as it is. -/
theorem putIn_bvar (n j : Nat) (hj : j < n) : ∀ σ : List (Nat × Expr), putIn (upBy n σ) (.bvar j) = .bvar j
  | [] => rfl
  | (k, a) :: σ => by
    show putIn (upBy n σ) ((Expr.bvar j).inst a (k + n)) = _
    rw [Expr.inst_bvar, ite_eq_left (show j < k + n by omega)]
    exact putIn_bvar n j hj σ

/-- A tower of `fun`s stays one, with as many binders. -/
theorem putIn_lams : ∀ (binders : List Expr) (b : Expr) (σ : List (Nat × Expr)), ∃ binders' : List Expr, binders'.length = binders.length ∧
    putIn σ (binders.foldr Expr.lam b) = binders'.foldr Expr.lam (putIn (upBy binders.length σ) b)
  | [], b, σ => ⟨[], rfl, by simp [upBy]⟩
  | A :: As, b, σ => by
    obtain ⟨Bs, h1, h2⟩ := putIn_lams As b (up σ)
    refine ⟨putIn σ A :: Bs, by simp [h1], ?_⟩
    rw [List.foldr_cons, putIn_lam, h2, List.foldr_cons]
    congr 3
    simp only [up, upBy, List.map_map, List.length_cons]
    exact List.map_congr_left fun p _ => by simp only [Function.comp]; rw [Nat.add_assoc, Nat.add_comm 1]

variable [LevelOracle] {adm : Name → List Nat → Prop} {env : Env}

/-- **Every part of a well-typed term is well typed where it stands**, with terms put in for the variables that a `let` binds. -/
theorem typed_part (m : EnvModel V adm env) (hE : EnvBelow adm (bound (V := V)) env) {t : Expr} {ρt : Nat → V} {e : Expr} {ρe : Nat → V} (h : PartAt m.M φ t ρt e ρe) :
    ∀ {σ : List (Nat × Expr)} {ρ : Nat → V} {Γ : List Expr} {T : Expr}, before m.M φ σ ρ = ρt → Infer env Γ (putIn σ t) T → CtxBelow adm (bound (V := V)) φ Γ →
      Below adm (bound (V := V)) φ (putIn σ t) → Sat m.M φ Γ ρ →
    ∃ (σ' : List (Nat × Expr)) (ρ' : Nat → V) (Γ' : List Expr) (T' : Expr), before m.M φ σ' ρ' = ρe ∧ Infer env Γ' (putIn σ' e) T' ∧ CtxBelow adm (bound (V := V)) φ Γ' ∧
      Below adm (bound (V := V)) φ (putIn σ' e) ∧ Sat m.M φ Γ' ρ' := by
  induction h with
  | whole => intro σ ρ Γ T h1 h2 h3 h4 h5; exact ⟨σ, ρ, Γ, T, h1, h2, h3, h4, h5⟩
  | fn _ ih =>
    intro σ ρ Γ T h1 h2 h3 h4 h5
    rw [putIn_app] at h2 h4
    cases h2 with
    | app hf => exact ih h1 hf h3 (below_app.1 h4).1 h5
  | arg _ ih =>
    intro σ ρ Γ T h1 h2 h3 h4 h5
    rw [putIn_app] at h2 h4
    cases h2 with
    | app _ _ ha => exact ih h1 ha h3 (below_app.1 h4).2 h5
  | lamType _ ih =>
    intro σ ρ Γ T h1 h2 h3 h4 h5
    rw [putIn_lam] at h2 h4
    cases h2 with
    | lam hA => exact ih h1 hA h3 (below_lam.1 h4).1 h5
  | @lamBody A b _ x _ _ hx _ ih =>
    intro σ ρ Γ T h1 h2 h3 h4 h5
    rw [putIn_lam] at h2 h4
    have hw := (WellDenoted_lam m.M φ ρ _ _).1 (infer_sound (m := m) hE h2 h3 h4 ρ h5).1
    cases h2 with
    | lam _ _ hb =>
      refine ih (σ := up σ) (ρ := cons x ρ) (by rw [before_up, h1]) hb (ctxBelow_cons.2 ⟨(below_lam.1 h4).1, h3⟩) (below_lam.1 h4).2 ((Sat_cons m.M φ).2 ⟨h5, hw.1, hw.2.1, ?_⟩)
      rw [interp_putIn, h1]; exact hx
  | piType _ ih =>
    intro σ ρ Γ T h1 h2 h3 h4 h5
    rw [putIn_pi] at h2 h4
    cases h2 with
    | pi hA => exact ih h1 hA h3 (below_pi.1 h4).1 h5
  | @piBody A b _ x _ _ hx _ ih =>
    intro σ ρ Γ T h1 h2 h3 h4 h5
    rw [putIn_pi] at h2 h4
    have hw := (WellDenoted_pi m.M φ ρ _ _).1 (infer_sound (m := m) hE h2 h3 h4 ρ h5).1
    cases h2 with
    | pi _ _ hb =>
      refine ih (σ := up σ) (ρ := cons x ρ) (by rw [before_up, h1]) hb (ctxBelow_cons.2 ⟨(below_pi.1 h4).1, h3⟩) (below_pi.1 h4).2 ((Sat_cons m.M φ).2 ⟨h5, hw.1, hw.2.1, ?_⟩)
      rw [interp_putIn, h1]; exact hx
  | letType _ ih =>
    intro σ ρ Γ T h1 h2 h3 h4 h5
    rw [putIn_letE] at h2 h4
    cases h2 with
    | letE hT => exact ih h1 hT h3 (below_letE.1 h4).1 h5
  | letValue _ ih =>
    intro σ ρ Γ T h1 h2 h3 h4 h5
    rw [putIn_letE] at h2 h4
    cases h2 with
    | letE _ _ hv => exact ih h1 hv h3 (below_letE.1 h4).2.1 h5
  | @letBody T' v b _ _ _ _ ih =>
    intro σ ρ Γ T h1 h2 h3 h4 h5
    rw [putIn_letE] at h2 h4
    cases h2 with
    | letE _ _ _ _ hb =>
      have h6 := below_inst (below_letE.1 h4).2.1 _ 0 (below_letE.1 h4).2.2
      rw [putIn_snoc] at hb h6
      refine ih (σ := up σ ++ [(0, putIn σ v)]) (ρ := ρ) ?_ hb h3 h6 h5
      rw [before_snoc, before_up, interp_putIn, h1]

end BoundedFragmentLink
