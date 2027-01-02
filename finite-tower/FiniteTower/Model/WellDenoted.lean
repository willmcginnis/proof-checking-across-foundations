/-
SPDX-License-Identifier: Apache-2.0
Changed copy, by way of BoundedFragment/WellDenoted.lean, of con-leche's whitepaper/Fragment/WellDenoted.lean (github.com/leanprover/con-leche at 4d39834,
Apache License 2.0). Part of finite-tower 0.4.0.
-/
import FiniteTower.Model.Interp


/-!
# The semantic invariant `WellDenoted`

con-leche's invariant (its file says what it is for), with the sizes of a tower. `WellDenoted adm M φ ρ e`, by recursion on the term:

* a sort is at most the highest (new);
* a constant is used at levels that `adm` admits (new);
* an application's argument is in the function's domain (`AppliesTo`);
* the domain of a `λ` or a `∀` denotes a member of the highest sort, `typeU top` (con-leche: a type of any size), and the body is well-denoted at every value
  of the domain; the body of a `∀` denotes a type there, of any size;
* a `let` has its value well-denoted, and its body at that value.

A context is satisfied (`Sat`) when each entry is well-denoted, denotes a member of the highest sort, and holds the variable's value.
-/

namespace FiniteTower
open Fragment
open TowerLib TowerIndLib

universe u

variable {V : Type u} [TowerLib V] (adm : Name → List Nat → Prop) (M : Name → List Nat → V) (φ : Name → Nat)

/-- **The semantic invariant** (see the module docstring): a binder's
domain is a type; a Π's codomain fibres are types; an application's
argument is in the function's domain (`AppliesTo`). -/
def WellDenoted : (Nat → V) → Expr → Prop
  | _, .bvar _ => True
  | _, .sort u => u.eval φ ≤ top (V := V)
  | _, .const c ls => adm c (ls.map (Level.eval φ))
  | ρ, .app f a =>
    WellDenoted ρ f ∧ WellDenoted ρ a ∧ AppliesTo (interp M φ ρ f) (interp M φ ρ a)
  | ρ, .lam A b =>
    WellDenoted ρ A ∧ interp M φ ρ A ∈ˢ typeU (top (V := V)) ∧
      (∀ x, x ∈ˢ interp M φ ρ A → WellDenoted (cons x ρ) b)
  | ρ, .pi A B =>
    WellDenoted ρ A ∧ interp M φ ρ A ∈ˢ typeU (top (V := V)) ∧
      (∀ x, x ∈ˢ interp M φ ρ A → WellDenoted (cons x ρ) B) ∧
      (∀ x, x ∈ˢ interp M φ ρ A → IsTy (interp M φ (cons x ρ) B))
  | ρ, .letE _ v b =>
    WellDenoted ρ v ∧ WellDenoted (cons (interp M φ ρ v) ρ) b

@[simp] theorem WellDenoted_bvar (ρ : Nat → V) (i : Nat) : WellDenoted adm M φ ρ (.bvar i) := trivial
@[simp] theorem WellDenoted_sort (ρ : Nat → V) (u : Level) :
    WellDenoted adm M φ ρ (.sort u) ↔ u.eval φ ≤ top (V := V) := Iff.rfl
@[simp] theorem WellDenoted_const (ρ : Nat → V) (c : Name) (ls : List Level) :
    WellDenoted adm M φ ρ (.const c ls) ↔ adm c (ls.map (Level.eval φ)) := Iff.rfl

theorem WellDenoted_app (ρ : Nat → V) (f a : Expr) :
    WellDenoted adm M φ ρ (.app f a) ↔
      (WellDenoted adm M φ ρ f ∧ WellDenoted adm M φ ρ a ∧
        AppliesTo (interp M φ ρ f) (interp M φ ρ a)) := by
  rw [WellDenoted]

theorem WellDenoted_lam (ρ : Nat → V) (A : Expr) (b : Expr) :
    WellDenoted adm M φ ρ (.lam A b) ↔
      (WellDenoted adm M φ ρ A ∧ interp M φ ρ A ∈ˢ typeU (top (V := V)) ∧
        (∀ x, x ∈ˢ interp M φ ρ A → WellDenoted adm M φ (cons x ρ) b)) := by
  rw [WellDenoted]

theorem WellDenoted_pi (ρ : Nat → V) (A : Expr) (B : Expr) :
    WellDenoted adm M φ ρ (.pi A B) ↔
      (WellDenoted adm M φ ρ A ∧ interp M φ ρ A ∈ˢ typeU (top (V := V)) ∧
        (∀ x, x ∈ˢ interp M φ ρ A → WellDenoted adm M φ (cons x ρ) B) ∧
        (∀ x, x ∈ˢ interp M φ ρ A → IsTy (interp M φ (cons x ρ) B))) := by
  rw [WellDenoted]

theorem WellDenoted_letE (ρ : Nat → V) (T v b : Expr) :
    WellDenoted adm M φ ρ (.letE T v b) ↔
      (WellDenoted adm M φ ρ v ∧ WellDenoted adm M φ (cons (interp M φ ρ v) ρ) b) := by
  rw [WellDenoted]

theorem WellDenoted_liftN (n : Nat) :
    ∀ (e : Expr) (k : Nat) (ρ : Nat → V),
      WellDenoted adm M φ ρ (e.liftN n k) ↔ WellDenoted adm M φ (shiftE n k ρ) e := by
  intro e
  induction e with
  | bvar i => intro k ρ; simp
  | sort u => intro k ρ; simp
  | const c ls => intro k ρ; simp
  | app f a ihf iha =>
    intro k ρ
    rw [Expr.liftN_app, WellDenoted_app, WellDenoted_app, ihf, iha, interp_liftN, interp_liftN]
  | lam A b ihA ihb =>
    intro k ρ
    rw [Expr.liftN_lam, WellDenoted_lam, WellDenoted_lam, ihA, interp_liftN]
    refine and_congr Iff.rfl (and_congr Iff.rfl
      (forall_congr' fun x => imp_congr Iff.rfl ?_))
    rw [ihb, cons_shiftE]
  | pi A B ihA ihB =>
    intro k ρ
    rw [Expr.liftN_pi, WellDenoted_pi, WellDenoted_pi, ihA, interp_liftN]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr
      (forall_congr' fun x => imp_congr Iff.rfl ?_)
      (forall_congr' fun x => imp_congr Iff.rfl ?_)))
    · rw [ihB, cons_shiftE]
    · rw [interp_liftN, cons_shiftE]
  | letE T v b _ ihv ihb =>
    intro k ρ
    rw [Expr.liftN_letE, WellDenoted_letE, WellDenoted_letE, ihv, ihb, interp_liftN, cons_shiftE]

/-- The invariant through instantiation, given the substituted term's. -/
theorem WellDenoted_inst :
    ∀ (e a : Expr) (k : Nat) (ρ : Nat → V),
      WellDenoted adm M φ (shiftE k 0 ρ) a →
      (WellDenoted adm M φ ρ (e.inst a k) ↔
        WellDenoted adm M φ (instE k (interp M φ (shiftE k 0 ρ) a) ρ) e) := by
  intro e
  induction e with
  | bvar i =>
    intro a k ρ ha
    simp only [Expr.inst_bvar, WellDenoted_bvar, iff_true]
    by_cases h : i < k
    · rw [ite_eq_left h]; exact trivial
    · rw [ite_eq_right h]
      by_cases h2 : i = k
      · rw [ite_eq_left h2]; exact (WellDenoted_liftN adm M φ k a 0 ρ).mpr ha
      · rw [ite_eq_right h2]; exact trivial
  | sort u => intro a k ρ _; simp
  | const c ls => intro a k ρ _; simp
  | app f b ihf ihb =>
    intro a k ρ ha
    rw [Expr.inst_app, WellDenoted_app, WellDenoted_app, ihf a k ρ ha, ihb a k ρ ha, interp_inst, interp_inst]
  | lam A b ihA ihb =>
    intro a k ρ ha
    rw [Expr.inst_lam, WellDenoted_lam, WellDenoted_lam, ihA a k ρ ha, interp_inst]
    have ha' : ∀ x, WellDenoted adm M φ (shiftE (k + 1) 0 (cons x ρ)) a := by
      intro x; rwa [shiftE_succ_cons]
    refine and_congr Iff.rfl (and_congr Iff.rfl
      (forall_congr' fun x => imp_congr Iff.rfl ?_))
    rw [ihb a (k + 1) (cons x ρ) (ha' x), shiftE_succ_cons, cons_instE]
  | pi A B ihA ihB =>
    intro a k ρ ha
    rw [Expr.inst_pi, WellDenoted_pi, WellDenoted_pi, ihA a k ρ ha, interp_inst]
    have ha' : ∀ x, WellDenoted adm M φ (shiftE (k + 1) 0 (cons x ρ)) a := by
      intro x; rwa [shiftE_succ_cons]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr
      (forall_congr' fun x => imp_congr Iff.rfl ?_)
      (forall_congr' fun x => imp_congr Iff.rfl ?_)))
    · rw [ihB a (k + 1) (cons x ρ) (ha' x), shiftE_succ_cons, cons_instE]
    · rw [interp_inst, shiftE_succ_cons, cons_instE]
  | letE T v b _ ihv ihb =>
    intro a k ρ ha
    have ha' : ∀ x, WellDenoted adm M φ (shiftE (k + 1) 0 (cons x ρ)) a := by
      intro x; rwa [shiftE_succ_cons]
    rw [Expr.inst_letE, WellDenoted_letE, WellDenoted_letE, ihv a k ρ ha, interp_inst,
      ihb a (k + 1) _ (ha' _), shiftE_succ_cons, cons_instE]

theorem WellDenoted_inst0 {e a : Expr} {ρ : Nat → V} (ha : WellDenoted adm M φ ρ a) :
    WellDenoted adm M φ ρ (e.inst a) ↔ WellDenoted adm M φ (cons (interp M φ ρ a) ρ) e := by
  have h := WellDenoted_inst adm M φ e a 0 ρ (by rwa [shiftE_zero_zero])
  rwa [shiftE_zero_zero, instE_zero] at h

/-- The invariant through level instantiation. -/
theorem WellDenoted_instL (ps : List Name) (ls : List Level) :
    ∀ (e : Expr) (ρ : Nat → V),
      WellDenoted adm M φ ρ (e.instL ps ls) ↔ WellDenoted adm M (Level.substVal φ ps ls) ρ e := by
  intro e
  induction e with
  | bvar i => intro ρ; simp
  | sort u => intro ρ; simp [Level.eval_subst]
  | const c us => intro ρ; simp [List.map_map, Function.comp_def, Level.eval_subst]
  | app f a ihf iha =>
    intro ρ
    rw [Expr.instL_app, WellDenoted_app, WellDenoted_app, ihf, iha, interp_instL, interp_instL]
  | lam A b ihA ihb =>
    intro ρ
    rw [Expr.instL_lam, WellDenoted_lam, WellDenoted_lam, ihA, interp_instL]
    exact and_congr Iff.rfl (and_congr Iff.rfl
      (forall_congr' fun x => imp_congr Iff.rfl (ihb _)))
  | pi A B ihA ihB =>
    intro ρ
    rw [Expr.instL_pi, WellDenoted_pi, WellDenoted_pi, ihA, interp_instL]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr
      (forall_congr' fun x => imp_congr Iff.rfl (ihB _))
      (forall_congr' fun x => imp_congr Iff.rfl ?_)))
    rw [interp_instL]
  | letE T v b _ ihv ihb =>
    intro ρ
    rw [Expr.instL_letE, WellDenoted_letE, WellDenoted_letE, ihv, ihb, interp_instL]

/-! ### Establishing the application clause -/

/-- **The application clause, from the function's type**: a function in a
Π's interpretation and an argument in the Π's domain make a
well-denoted application, the Π's own clauses supplying that the
domain is a type. -/
theorem WellDenoted_app_of {ρ : Nat → V} {f a A B : Expr}
    (hf : WellDenoted adm M φ ρ f) (ha : WellDenoted adm M φ ρ a)
    (hpi : WellDenoted adm M φ ρ (.pi A B))
    (hmemf : interp M φ ρ f ∈ˢ interp M φ ρ (.pi A B))
    (hmema : interp M φ ρ a ∈ˢ interp M φ ρ A) :
    WellDenoted adm M φ ρ (.app f a) := by
  rw [WellDenoted_app]
  rw [interp_pi] at hmemf
  rw [WellDenoted_pi] at hpi
  exact ⟨hf, ha, appliesTo_of_mem_piR hmemf (IsTy_of_mem_typeU hpi.2.1) hmema⟩

/-! ## Contexts -/

/-- **Satisfaction of a context**: every entry is a well-denoted type
under the environment beyond it, and the variable's value is a member
of it.  The semantic `Γ ⊢`. -/
def Sat : List Expr → (Nat → V) → Prop
  | [], _ => True
  | A :: Γ, ρ =>
    Sat Γ (fun i => ρ (i + 1)) ∧ WellDenoted adm M φ (fun i => ρ (i + 1)) A ∧
      interp M φ (fun i => ρ (i + 1)) A ∈ˢ typeU (top (V := V)) ∧ ρ 0 ∈ˢ interp M φ (fun i => ρ (i + 1)) A

@[simp] theorem Sat_nil (ρ : Nat → V) : Sat adm M φ [] ρ := trivial

theorem Sat_cons {Γ : List Expr} {A : Expr} {ρ : Nat → V} {x : V} :
    Sat adm M φ (A :: Γ) (cons x ρ) ↔
      Sat adm M φ Γ ρ ∧ WellDenoted adm M φ ρ A ∧ interp M φ ρ A ∈ˢ typeU (top (V := V)) ∧ x ∈ˢ interp M φ ρ A := Iff.rfl

theorem Sat_get : ∀ {Γ : List Expr} {ρ : Nat → V} {i : Nat} {A : Expr},
    Sat adm M φ Γ ρ → Γ[i]? = some A →
    WellDenoted adm M φ (shiftE (i + 1) 0 ρ) A ∧ interp M φ (shiftE (i + 1) 0 ρ) A ∈ˢ typeU (top (V := V)) ∧
      ρ i ∈ˢ interp M φ (shiftE (i + 1) 0 ρ) A
  | [], _, _, _, _, h => by simp at h
  | B :: Γ, ρ, 0, A, hs, h => by
    simp at h
    subst h
    rw [shiftE_zero]
    exact ⟨hs.2.1, hs.2.2.1, hs.2.2.2⟩
  | B :: Γ, ρ, i + 1, A, hs, h => by
    simp at h
    have := Sat_get (ρ := fun j => ρ (j + 1)) hs.1 h
    rw [shiftE_zero] at this ⊢
    simpa [Nat.add_assoc, Nat.add_comm 1] using this

end FiniteTower
