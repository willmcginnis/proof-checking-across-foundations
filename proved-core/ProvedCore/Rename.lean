/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.19.0 (2026-12-26). New: variables renamed.
-/
import Fragment.Syntax
import Fragment.Env

/-!
# Variables renamed

`ren ρ e` gives the variable `i` of `e` the name `ρ i`; under a binder `up ρ` leaves the new variable alone. Lifting is one such renaming (`ren_lift`), and renaming goes through what con-leche's rules do with terms, such as
instantiation, spines, walking a telescope along arguments. `RenameRules.lean` has the hypotheses under which a judgement can be renamed.
-/

namespace ProvedCore

open Fragment

/-- A renaming under one more binder. -/
def up (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => ρ i + 1

/-- A renaming under `k` more binders. -/
def upn (k : Nat) (ρ : Nat → Nat) (i : Nat) : Nat := if i < k then i else ρ (i - k) + k

theorem upn_zero (ρ : Nat → Nat) : upn 0 ρ = ρ := by funext i; simp [upn]

theorem up_upn (k : Nat) (ρ : Nat → Nat) : up (upn k ρ) = upn (k + 1) ρ := by
  funext i
  cases i with
  | zero => simp [up, upn]
  | succ i =>
    simp only [up, upn, Nat.add_lt_add_iff_right, Nat.add_sub_add_right]
    split <;> omega

theorem upn_one (ρ : Nat → Nat) : upn 1 ρ = up ρ := by rw [← up_upn, upn_zero]

theorem up_id : up id = id := by funext i; cases i <;> rfl

theorem up_comp (ρ σ : Nat → Nat) : up (ρ ∘ σ) = up ρ ∘ up σ := by funext i; cases i <;> rfl

/-- Every variable `i` of `e` becomes `ρ i`. -/
def ren : (Nat → Nat) → Expr → Expr
  | ρ, .bvar i => .bvar (ρ i)
  | _, .sort u => .sort u
  | _, .const c ls => .const c ls
  | ρ, .app f a => .app (ren ρ f) (ren ρ a)
  | ρ, .lam A b => .lam (ren ρ A) (ren (up ρ) b)
  | ρ, .pi A B => .pi (ren ρ A) (ren (up ρ) B)
  | ρ, .letE T v b => .letE (ren ρ T) (ren ρ v) (ren (up ρ) b)

theorem ren_id : ∀ e : Expr, ren id e = e
  | .bvar _ | .sort _ | .const _ _ => rfl
  | .app f a => by rw [ren, ren_id f, ren_id a]
  | .lam A b => by rw [ren, up_id, ren_id A, ren_id b]
  | .pi A b => by rw [ren, up_id, ren_id A, ren_id b]
  | .letE T v b => by rw [ren, up_id, ren_id T, ren_id v, ren_id b]

theorem ren_ren : ∀ (e : Expr) (ρ σ : Nat → Nat), ren ρ (ren σ e) = ren (ρ ∘ σ) e
  | .bvar _, _, _ | .sort _, _, _ | .const _ _, _, _ => rfl
  | .app f a, ρ, σ => by rw [ren, ren, ren_ren f, ren_ren a, ren]
  | .lam A b, ρ, σ => by rw [ren, ren, ren_ren A, ren_ren b, ← up_comp, ren]
  | .pi A b, ρ, σ => by rw [ren, ren, ren_ren A, ren_ren b, ← up_comp, ren]
  | .letE T v b, ρ, σ => by rw [ren, ren, ren_ren T, ren_ren v, ren_ren b, ← up_comp, ren]

/-- A lift, as a renaming. -/
theorem ren_lift (n : Nat) : ∀ (e : Expr) (k : Nat), e.liftN n k = ren (upn k (· + n)) e
  | .bvar i, k => by
    rw [Expr.liftN_bvar, ren, upn]
    split
    · rfl
    · congr 1; omega
  | .sort _, _ | .const _ _, _ => rfl
  | .app f a, k => by rw [Expr.liftN_app, ren, ren_lift n f, ren_lift n a]
  | .lam A b, k => by rw [Expr.liftN_lam, ren, ren_lift n A, ren_lift n b, up_upn]
  | .pi A b, k => by rw [Expr.liftN_pi, ren, ren_lift n A, ren_lift n b, up_upn]
  | .letE T v b, k => by rw [Expr.liftN_letE, ren, ren_lift n T, ren_lift n v, ren_lift n b, up_upn]

theorem ren_lift0 (n : Nat) (e : Expr) : e.liftN n = ren (· + n) e := by rw [ren_lift, upn_zero]

/-- Renaming under `k` binders goes through a lift by `k`. -/
theorem ren_upn_lift (ρ : Nat → Nat) (k : Nat) (a : Expr) : ren (upn k ρ) (a.liftN k) = (ren ρ a).liftN k := by
  rw [ren_lift0, ren_lift0, ren_ren, ren_ren]
  congr 1
  funext i
  simp only [Function.comp, upn]
  rw [ite_eq_right (by omega), Nat.add_sub_cancel]

theorem ren_up_lift (ρ : Nat → Nat) (a : Expr) : ren (up ρ) (a.liftN 1) = (ren ρ a).liftN 1 := by
  rw [← upn_one, ren_upn_lift]

/-- Renaming goes through an instantiation. -/
theorem ren_inst (ρ : Nat → Nat) (a : Expr) : ∀ (e : Expr) (k : Nat), ren (upn k ρ) (e.inst a k) = (ren (upn (k + 1) ρ) e).inst (ren ρ a) k
  | .bvar i, k => by
    rw [Expr.inst_bvar, ren, Expr.inst_bvar]
    by_cases h1 : i < k
    · have h3 : upn (k + 1) ρ i = i := by simp [upn]; omega
      rw [ite_eq_left h1, h3, ite_eq_left h1, ren, upn, ite_eq_left h1]
    · by_cases h2 : i = k
      · subst h2
        have h3 : upn (i + 1) ρ i = i := by simp [upn]
        rw [ite_eq_right h1, ite_eq_left rfl, h3, ite_eq_right h1, ite_eq_left rfl, ren_upn_lift]
      · have h3 : upn (k + 1) ρ i = ρ (i - 1 - k) + k + 1 := by
          rw [upn, ite_eq_right (by omega), show i - (k + 1) = i - 1 - k by omega]; omega
        rw [ite_eq_right h1, ite_eq_right h2, h3, ite_eq_right (by omega), ite_eq_right (by omega), ren, upn, ite_eq_right (by omega)]
        rfl
  | .sort _, _ | .const _ _, _ => rfl
  | .app f b, k => by rw [Expr.inst_app, ren, ren_inst ρ a f, ren_inst ρ a b, ren, Expr.inst_app]
  | .lam A b, k => by rw [Expr.inst_lam, ren, up_upn, ren_inst ρ a A, ren_inst ρ a b, ren, up_upn, Expr.inst_lam]
  | .pi A b, k => by rw [Expr.inst_pi, ren, up_upn, ren_inst ρ a A, ren_inst ρ a b, ren, up_upn, Expr.inst_pi]
  | .letE T v b, k => by
    rw [Expr.inst_letE, ren, up_upn, ren_inst ρ a T, ren_inst ρ a v, ren_inst ρ a b, ren, up_upn, Expr.inst_letE]

theorem ren_inst0 (ρ : Nat → Nat) (e a : Expr) : ren ρ (e.inst a) = (ren (up ρ) e).inst (ren ρ a) := by
  have := ren_inst ρ a e 0
  rwa [upn_zero, Nat.zero_add, upn_one] at this

/-- A term whose variables are all below `k` has nothing to rename above. -/
theorem ren_closedAt (ρ : Nat → Nat) : ∀ (e : Expr) (k : Nat), e.closedAt k = true → ren (upn k ρ) e = e
  | .bvar i, k, h => by
    simp only [Expr.closedAt, decide_eq_true_eq] at h
    rw [ren, upn, ite_eq_left h]
  | .sort _, _, _ | .const _ _, _, _ => rfl
  | .app f b, k, h => by
    simp only [Expr.closedAt, Bool.and_eq_true] at h
    rw [ren, ren_closedAt ρ f k h.1, ren_closedAt ρ b k h.2]
  | .lam A b, k, h => by
    simp only [Expr.closedAt, Bool.and_eq_true] at h
    rw [ren, up_upn, ren_closedAt ρ A k h.1, ren_closedAt ρ b (k + 1) h.2]
  | .pi A b, k, h => by
    simp only [Expr.closedAt, Bool.and_eq_true] at h
    rw [ren, up_upn, ren_closedAt ρ A k h.1, ren_closedAt ρ b (k + 1) h.2]
  | .letE T v b, k, h => by
    simp only [Expr.closedAt, Bool.and_eq_true] at h
    rw [ren, up_upn, ren_closedAt ρ T k h.1.1, ren_closedAt ρ v k h.1.2, ren_closedAt ρ b (k + 1) h.2]

theorem ren_closed (ρ : Nat → Nat) {e : Expr} (h : e.closedAt 0 = true) : ren ρ e = e := by
  have := ren_closedAt ρ e 0 h
  rwa [upn_zero] at this

theorem closedAt_instL (ps : List Name) (ls : List Level) : ∀ (e : Expr) (k : Nat), (e.instL ps ls).closedAt k = e.closedAt k
  | .bvar _, _ | .sort _, _ | .const _ _, _ => rfl
  | .app f b, k => by rw [Expr.instL_app, Expr.closedAt, closedAt_instL ps ls f, closedAt_instL ps ls b, Expr.closedAt]
  | .lam f b, k => by rw [Expr.instL_lam, Expr.closedAt, closedAt_instL ps ls f, closedAt_instL ps ls b, Expr.closedAt]
  | .pi f b, k => by rw [Expr.instL_pi, Expr.closedAt, closedAt_instL ps ls f, closedAt_instL ps ls b, Expr.closedAt]
  | .letE T f b, k => by
    rw [Expr.instL_letE, Expr.closedAt, closedAt_instL ps ls T, closedAt_instL ps ls f, closedAt_instL ps ls b, Expr.closedAt]

/-- A closed term at given levels. -/
theorem ren_instL (ρ : Nat → Nat) {e : Expr} (h : e.closedAt 0 = true) (ps : List Name) (ls : List Level) :
    ren ρ (e.instL ps ls) = e.instL ps ls := ren_closed ρ (by rw [closedAt_instL]; exact h)

theorem ren_mkAppN (ρ : Nat → Nat) : ∀ (as : List Expr) (f : Expr), ren ρ (Expr.mkAppN f as) = Expr.mkAppN (ren ρ f) (as.map (ren ρ))
  | [], _ => rfl
  | a :: as, f => by rw [Expr.mkAppN_cons, ren_mkAppN ρ as, List.map_cons, Expr.mkAppN_cons, ren]

theorem map_piResidual (ρ : Nat → Nat) : ∀ (as : List Expr) (T : Expr),
    Expr.piResidual (ren ρ T) (as.map (ren ρ)) = (Expr.piResidual T as).map (ren ρ)
  | [], T => rfl
  | a :: as, .pi A B => by
    rw [ren, List.map_cons, Expr.piResidual_pi_cons, ← ren_inst0, Expr.piResidual_pi_cons]
    exact map_piResidual ρ as _
  | _ :: _, .bvar _ | _ :: _, .sort _ | _ :: _, .const _ _ | _ :: _, .app _ _ | _ :: _, .lam _ _ | _ :: _, .letE _ _ _ => rfl

theorem ren_piResidual (ρ : Nat → Nat) (as : List Expr) (T : Expr) {R : Expr} (h : Expr.piResidual T as = some R) :
    Expr.piResidual (ren ρ T) (as.map (ren ρ)) = some (ren ρ R) := by rw [map_piResidual, h]; rfl

theorem ren_piDomains (ρ : Nat → Nat) : ∀ (as : List Expr) (T : Expr) {ds : List Expr}, Expr.piDomains T as = some ds →
    Expr.piDomains (ren ρ T) (as.map (ren ρ)) = some (ds.map (ren ρ))
  | [], T, ds, h => by
    simp only [Expr.piDomains, Option.some.injEq] at h
    subst h
    simp [Expr.piDomains]
  | a :: as, .pi A B, ds, h => by
    simp only [Expr.piDomains, Option.map_eq_some_iff] at h
    obtain ⟨es, he, rfl⟩ := h
    have := ren_piDomains ρ as _ he
    rw [ren_inst0] at this
    simp [ren, Expr.piDomains, this]
  | _ :: _, .bvar _, _, h | _ :: _, .sort _, _, h | _ :: _, .const _ _, _, h | _ :: _, .app _ _, _, h
  | _ :: _, .lam _ _, _, h | _ :: _, .letE _ _ _, _, h => by simp [Expr.piDomains] at h

/-- Whether the innermost variable (or one bound further in) occurs is not changed. -/
theorem usesVar_upn (ρ : Nat → Nat) : ∀ (e : Expr) (k i : Nat), i < k → (ren (upn k ρ) e).usesVar i = e.usesVar i
  | .bvar j, k, i, h => by
    simp only [ren, Expr.usesVar, upn]
    split
    · rfl
    · rw [decide_eq_decide]; omega
  | .sort _, _, _, _ | .const _ _, _, _, _ => rfl
  | .app f b, k, i, h => by simp only [ren, Expr.usesVar, usesVar_upn ρ f k i h, usesVar_upn ρ b k i h]
  | .lam f b, k, i, h => by simp only [ren, Expr.usesVar, up_upn, usesVar_upn ρ f k i h, usesVar_upn ρ b (k + 1) (i + 1) (by omega)]
  | .pi f b, k, i, h => by simp only [ren, Expr.usesVar, up_upn, usesVar_upn ρ f k i h, usesVar_upn ρ b (k + 1) (i + 1) (by omega)]
  | .letE T f b, k, i, h => by
    simp only [ren, Expr.usesVar, up_upn, usesVar_upn ρ T k i h, usesVar_upn ρ f k i h, usesVar_upn ρ b (k + 1) (i + 1) (by omega)]

theorem usesVar_up (ρ : Nat → Nat) (e : Expr) : (ren (up ρ) e).usesVar 0 = e.usesVar 0 := by
  rw [← upn_one]; exact usesVar_upn ρ e 1 0 (by omega)

theorem getD_map_ren (ρ : Nat → Nat) (as : List Expr) {i : Nat} (h : i < as.length) :
    (as.map (ren ρ)).getD i (.bvar 0) = ren ρ (as.getD i (.bvar 0)) := by
  simp [List.getD_eq_getElem?_getD, h]

/-- **The variables of `Γ` stand in `Δ` under the names `ρ`**: the type of `ρ i` in `Δ` is that of `i` in `Γ`, renamed. -/
def Ren (ρ : Nat → Nat) (Γ Δ : List Expr) : Prop :=
  ∀ (i : Nat) (A : Expr), Γ[i]? = some A → ∃ B, Δ[ρ i]? = some B ∧ B.liftN (ρ i + 1) = ren ρ (A.liftN (i + 1))

theorem liftN_liftN (a b : Nat) (e : Expr) : (e.liftN a).liftN b = e.liftN (a + b) := by
  rw [ren_lift0, ren_lift0, ren_lift0, ren_ren]
  congr 1; funext i; simp [Nat.add_assoc]

/-- One more variable, on both sides. -/
theorem Ren.keep {ρ : Nat → Nat} {Γ Δ : List Expr} (h : Ren ρ Γ Δ) (A : Expr) : Ren (up ρ) (A :: Γ) (ren ρ A :: Δ)
  | 0, B, hB => by
    cases (Option.some.inj hB)
    exact ⟨ren ρ A, rfl, (ren_up_lift ρ A).symm⟩
  | i + 1, B, hB => by
    obtain ⟨C, h1, h2⟩ := h i B hB
    refine ⟨C, h1, ?_⟩
    show C.liftN (ρ i + 1 + 1) = _
    rw [← liftN_liftN (ρ i + 1) 1, h2, ← ren_up_lift, liftN_liftN]

/-- One more variable in the larger context. -/
theorem Ren.drop {ρ : Nat → Nat} {Γ Δ : List Expr} (h : Ren ρ Γ Δ) (C : Expr) : Ren (fun i => ρ i + 1) Γ (C :: Δ) := by
  intro i A hA
  obtain ⟨B, h1, h2⟩ := h i A hA
  refine ⟨B, h1, ?_⟩
  show B.liftN (ρ i + 1 + 1) = _
  rw [← liftN_liftN (ρ i + 1) 1, h2, ren_lift0, ren_ren]
  rfl

/-- The empty context, in any. -/
theorem Ren.nil (ρ : Nat → Nat) (Δ : List Expr) : Ren ρ [] Δ := fun i A h => by simp at h

/-- Several more entries. -/
theorem Ren.drops {ρ : Nat → Nat} {Γ Δ : List Expr} (h : Ren ρ Γ Δ) : ∀ C : List Expr, Ren (fun i => ρ i + C.length) Γ (C ++ Δ)
  | [] => h
  | A :: C => (h.drops C).drop A

end ProvedCore
