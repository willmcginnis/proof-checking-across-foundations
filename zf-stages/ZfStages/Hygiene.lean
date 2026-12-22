/-
SPDX-License-Identifier: Apache-2.0
Copied from con-leche (github.com/leanprover/con-leche), whitepaper/Fragment/Hygiene.lean at commit
4d3983423b57b7aa127118e1677517e5b40b959e,
Apache License 2.0, a copy in zf-stages/LICENSE-con-leche;
by way of bounded-fragment 0.1.0 (bounded-fragment/BoundedFragment/Hygiene.lean); part of zf-stages 0.1.0.
CHANGED: classic file in namespace ZfStages, over the stage interface; the class-free lemmas are imported from
the unchanged `Fragment.Hygiene`; new: `interp_const_body`.
-/

import ZfStages.WellDenoted
import Fragment.Scope
import Fragment.Hygiene

/-!
# Hygiene: what a term is read through

The congruence lemmas for the four syntactic *scope* predicates of
`Scope.lean`, saying that the interpretation (`interp`) and the invariant
(`WellDenoted`) read a term only through

* the variables below its scope — `Expr.closedAt k`: every bound
  variable is below `k`, so two environments agreeing below `k` give
  the same reading;
* the constants it mentions — `Expr.consts`: two models agreeing on
  those constants (at every level instantiation) give the same
  reading;
* the level parameters it uses — `Expr.lparamsIn ps`: every
  parameter in a sort or a constant's instantiation is one of `ps`, so
  two valuations agreeing on `ps` give the same reading;
* the variables it uses — `Expr.usesVar i`, finer than the depth:
  two environments agreeing at every variable the term uses give the
  same reading.

The predicates are closed under lifting, instantiation, level
instantiation and spine formation (the closure lemmas), which is what
the environment section needs to move them from a stored declaration
to its uses.

Mirrors the scoping side of `ConLeche/Semantics/*` on the fragment's
syntax.
-/

namespace ZfStages
open Fragment
open ZfStages.SetLib

universe u

/-! Class-free, so not copied (imported from the unchanged `Fragment.Hygiene`):
`Level.paramsIn_zero`, `Level.paramsIn_succ`, `Level.paramsIn_max`, `Level.paramsIn_imax`,
`Level.paramsIn_param`, `Level.eval_congr`, `Expr.closedAt_bvar`, `Expr.closedAt_sort`,
`Expr.closedAt_const`, `Expr.closedAt_app`, `Expr.closedAt_lam`, `Expr.closedAt_pi`,
`Expr.closedAt_letE`, `Expr.consts_bvar`, `Expr.consts_sort`, `Expr.consts_const`,
`Expr.consts_app`, `Expr.consts_lam`, `Expr.consts_pi`, `Expr.consts_letE`, `Expr.lparamsIn_bvar`,
`Expr.lparamsIn_sort`, `Expr.lparamsIn_const`, `Expr.lparamsIn_app`, `Expr.lparamsIn_lam`,
`Expr.lparamsIn_pi`, `Expr.lparamsIn_letE`, `Expr.usesVar_bvar`, `Expr.usesVar_sort`,
`Expr.usesVar_const`, `Expr.usesVar_app`, `Expr.usesVar_lam`, `Expr.usesVar_pi`,
`Expr.usesVar_letE`, `Expr.closedAt_mono`, `Expr.closedAt_liftN`, `Expr.closedAt_instL`,
`Expr.consts_liftN`, `Expr.consts_instL`, `Expr.consts_inst`, `Expr.consts_of_inst`,
`Expr.closedAt_of_inst`, `Expr.lparamsIn_liftN`, `Expr.usesVar_liftN`, `Expr.closedAt_mkAppN`,
`Expr.consts_mkAppN`, `Expr.lparamsIn_mkAppN`, `Expr.usesVar_mkAppN`. -/

/-! ## The congruence lemmas

The interpretation and the invariant read a term only through the
four scopes. -/

variable {V : Type u}

/-! Class-free, so not copied: `cons_congr_lt`, `cons_congr_succ` (imported from the unchanged
`Fragment.Hygiene`). -/

variable [SetLib V] {M M' : Name → List Nat → V} {φ φ' : Name → Nat}

/-- **Variables.**  The interpretation of a term closed below `k` reads
the environment below `k` only. -/
theorem interp_closedAt {k : Nat} {e : Expr} (he : e.closedAt k = true) {ρ ρ' : Nat → V}
    (h : ∀ i, i < k → ρ i = ρ' i) : interp M φ ρ e = interp M φ ρ' e := by
  induction e generalizing k ρ ρ' with
  | bvar i =>
    simp only [Expr.closedAt_bvar, decide_eq_true_eq] at he
    exact h i he
  | sort u => rfl
  | const c ls => rfl
  | app f a ihf iha =>
    simp only [Expr.closedAt_app, Bool.and_eq_true] at he
    simp only [interp_app, ihf he.1 h, iha he.2 h]
  | lam A b ihA ihb =>
    simp only [Expr.closedAt_lam, Bool.and_eq_true] at he
    simp only [interp_lam, ihA he.1 h]
    congr 1
    funext x
    exact ihb he.2 (cons_congr_lt h x)
  | pi A B ihA ihB =>
    simp only [Expr.closedAt_pi, Bool.and_eq_true] at he
    simp only [interp_pi, ihA he.1 h]
    congr 1
    funext x
    exact ihB he.2 (cons_congr_lt h x)
  | letE T v b _ ihv ihb =>
    simp only [Expr.closedAt_letE, Bool.and_eq_true] at he
    simp only [interp_letE, ihv he.1.2 h]
    exact ihb he.2 (cons_congr_lt h _)

/-- **Variables.**  The invariant of a term closed below `k` reads the
environment below `k` only. -/
theorem WellDenoted_closedAt {k : Nat} {e : Expr} (he : e.closedAt k = true) {ρ ρ' : Nat → V}
    (h : ∀ i, i < k → ρ i = ρ' i) : WellDenoted M φ ρ e ↔ WellDenoted M φ ρ' e := by
  induction e generalizing k ρ ρ' with
  | bvar i => simp
  | sort u => simp
  | const c ls => simp
  | app f a ihf iha =>
    simp only [Expr.closedAt_app, Bool.and_eq_true] at he
    rw [WellDenoted_app, WellDenoted_app, ihf he.1 h, iha he.2 h,
      interp_closedAt he.1 h, interp_closedAt he.2 h]
  | lam A b ihA ihb =>
    simp only [Expr.closedAt_lam, Bool.and_eq_true] at he
    rw [WellDenoted_lam, WellDenoted_lam, ihA he.1 h, interp_closedAt he.1 h]
    exact and_congr Iff.rfl (and_congr Iff.rfl
      (forall_congr' fun x => imp_congr Iff.rfl (ihb he.2 (cons_congr_lt h x))))
  | pi A B ihA ihB =>
    simp only [Expr.closedAt_pi, Bool.and_eq_true] at he
    rw [WellDenoted_pi, WellDenoted_pi, ihA he.1 h, interp_closedAt he.1 h]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr
      (forall_congr' fun x => imp_congr Iff.rfl ?_)
      (forall_congr' fun x => imp_congr Iff.rfl ?_)))
    · exact ihB he.2 (cons_congr_lt h x)
    · rw [interp_closedAt he.2 (cons_congr_lt h x)]
  | letE T v b _ ihv ihb =>
    simp only [Expr.closedAt_letE, Bool.and_eq_true] at he
    rw [WellDenoted_letE, WellDenoted_letE, ihv he.1.2 h, interp_closedAt he.1.2 h,
      ihb he.2 (cons_congr_lt h _)]

/-- **Used variables.**  The interpretation reads the environment at
the variables the term uses only. -/
theorem interp_usesVar {e : Expr} {ρ ρ' : Nat → V} (h : ∀ i, e.usesVar i = true → ρ i = ρ' i) :
    interp M φ ρ e = interp M φ ρ' e := by
  induction e generalizing ρ ρ' with
  | bvar i => exact h i (by simp)
  | sort u => rfl
  | const c ls => rfl
  | app f a ihf iha =>
    simp only [Expr.usesVar_app, Bool.or_eq_true, or_imp, forall_and] at h
    simp only [interp_app, ihf h.1, iha h.2]
  | lam A b ihA ihb =>
    simp only [Expr.usesVar_lam, Bool.or_eq_true, or_imp, forall_and] at h
    simp only [interp_lam, ihA h.1]
    congr 1
    funext x
    exact ihb (cons_congr_succ h.2 x)
  | pi A B ihA ihB =>
    simp only [Expr.usesVar_pi, Bool.or_eq_true, or_imp, forall_and] at h
    simp only [interp_pi, ihA h.1]
    congr 1
    funext x
    exact ihB (cons_congr_succ h.2 x)
  | letE T v b _ ihv ihb =>
    simp only [Expr.usesVar_letE, Bool.or_eq_true, or_imp, forall_and] at h
    simp only [interp_letE, ihv h.1.2]
    exact ihb (cons_congr_succ h.2 _)

/-- **Used variables.**  The invariant reads the environment at the
variables the term uses only. -/
theorem WellDenoted_usesVar {e : Expr} {ρ ρ' : Nat → V}
    (h : ∀ i, e.usesVar i = true → ρ i = ρ' i) :
    WellDenoted M φ ρ e ↔ WellDenoted M φ ρ' e := by
  induction e generalizing ρ ρ' with
  | bvar i => simp
  | sort u => simp
  | const c ls => simp
  | app f a ihf iha =>
    simp only [Expr.usesVar_app, Bool.or_eq_true, or_imp, forall_and] at h
    rw [WellDenoted_app, WellDenoted_app, ihf h.1, iha h.2,
      interp_usesVar h.1, interp_usesVar h.2]
  | lam A b ihA ihb =>
    simp only [Expr.usesVar_lam, Bool.or_eq_true, or_imp, forall_and] at h
    rw [WellDenoted_lam, WellDenoted_lam, ihA h.1, interp_usesVar h.1]
    exact and_congr Iff.rfl (and_congr Iff.rfl
      (forall_congr' fun x => imp_congr Iff.rfl (ihb (cons_congr_succ h.2 x))))
  | pi A B ihA ihB =>
    simp only [Expr.usesVar_pi, Bool.or_eq_true, or_imp, forall_and] at h
    rw [WellDenoted_pi, WellDenoted_pi, ihA h.1, interp_usesVar h.1]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr
      (forall_congr' fun x => imp_congr Iff.rfl ?_)
      (forall_congr' fun x => imp_congr Iff.rfl ?_)))
    · exact ihB (cons_congr_succ h.2 x)
    · rw [interp_usesVar (cons_congr_succ h.2 x)]
  | letE T v b _ ihv ihb =>
    simp only [Expr.usesVar_letE, Bool.or_eq_true, or_imp, forall_and] at h
    rw [WellDenoted_letE, WellDenoted_letE, ihv h.1.2, interp_usesVar h.1.2,
      ihb (cons_congr_succ h.2 _)]

/-- **Constants.**  The interpretation reads the model at the
constants the term mentions only. -/
theorem interp_consts {e : Expr} (h : ∀ c ∈ e.consts, ∀ ls, M c ls = M' c ls) {ρ : Nat → V} :
    interp M φ ρ e = interp M' φ ρ e := by
  induction e generalizing ρ with
  | bvar i => rfl
  | sort u => rfl
  | const c ls =>
    simp only [Expr.consts_const, List.mem_singleton, forall_eq] at h
    exact h _
  | app f a ihf iha =>
    simp only [Expr.consts_app, List.mem_append, or_imp, forall_and] at h
    simp only [interp_app, ihf h.1, iha h.2]
  | lam A b ihA ihb =>
    simp only [Expr.consts_lam, List.mem_append, or_imp, forall_and] at h
    simp only [interp_lam, ihA h.1]
    congr 1
    funext x
    exact ihb h.2
  | pi A B ihA ihB =>
    simp only [Expr.consts_pi, List.mem_append, or_imp, forall_and] at h
    simp only [interp_pi, ihA h.1]
    congr 1
    funext x
    exact ihB h.2
  | letE T v b _ ihv ihb =>
    simp only [Expr.consts_letE, List.mem_append, or_imp, forall_and] at h
    simp only [interp_letE, ihv h.1.2]
    exact ihb h.2

/-- **Constants.**  The invariant reads the model at the constants the
term mentions only. -/
theorem WellDenoted_consts {e : Expr} (h : ∀ c ∈ e.consts, ∀ ls, M c ls = M' c ls)
    {ρ : Nat → V} : WellDenoted M φ ρ e ↔ WellDenoted M' φ ρ e := by
  induction e generalizing ρ with
  | bvar i => simp
  | sort u => simp
  | const c ls => simp
  | app f a ihf iha =>
    simp only [Expr.consts_app, List.mem_append, or_imp, forall_and] at h
    rw [WellDenoted_app, WellDenoted_app, ihf h.1, iha h.2,
      interp_consts h.1, interp_consts h.2]
  | lam A b ihA ihb =>
    simp only [Expr.consts_lam, List.mem_append, or_imp, forall_and] at h
    rw [WellDenoted_lam, WellDenoted_lam, ihA h.1, interp_consts h.1]
    exact and_congr Iff.rfl (and_congr Iff.rfl
      (forall_congr' fun x => imp_congr Iff.rfl (ihb h.2)))
  | pi A B ihA ihB =>
    simp only [Expr.consts_pi, List.mem_append, or_imp, forall_and] at h
    rw [WellDenoted_pi, WellDenoted_pi, ihA h.1, interp_consts h.1]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr
      (forall_congr' fun x => imp_congr Iff.rfl ?_)
      (forall_congr' fun x => imp_congr Iff.rfl ?_)))
    · exact ihB h.2
    · rw [interp_consts h.2]
  | letE T v b _ ihv ihb =>
    simp only [Expr.consts_letE, List.mem_append, or_imp, forall_and] at h
    rw [WellDenoted_letE, WellDenoted_letE, ihv h.1.2, interp_consts h.1.2, ihb h.2]

/-- **Level parameters.**  The interpretation reads the valuation at
the parameters the term uses only. -/
theorem interp_lparams {ps : List Name} {e : Expr} (he : e.lparamsIn ps = true)
    (h : ∀ n ∈ ps, φ n = φ' n) {ρ : Nat → V} : interp M φ ρ e = interp M φ' ρ e := by
  induction e generalizing ρ with
  | bvar i => rfl
  | sort u =>
    rw [Expr.lparamsIn_sort] at he
    simp only [interp_sort, Level.eval_congr h he]
  | const c ls =>
    simp only [Expr.lparamsIn_const, List.all_eq_true] at he
    simp only [interp_const]
    congr 1
    exact List.map_congr_left fun l hl => Level.eval_congr h (he l hl)
  | app f a ihf iha =>
    simp only [Expr.lparamsIn_app, Bool.and_eq_true] at he
    simp only [interp_app, ihf he.1, iha he.2]
  | lam A b ihA ihb =>
    simp only [Expr.lparamsIn_lam, Bool.and_eq_true] at he
    simp only [interp_lam, ihA he.1]
    congr 1
    funext x
    exact ihb he.2
  | pi A B ihA ihB =>
    simp only [Expr.lparamsIn_pi, Bool.and_eq_true] at he
    simp only [interp_pi, ihA he.1]
    congr 1
    funext x
    exact ihB he.2
  | letE T v b _ ihv ihb =>
    simp only [Expr.lparamsIn_letE, Bool.and_eq_true] at he
    simp only [interp_letE, ihv he.1.2]
    exact ihb he.2

/-- **Level parameters.**  The invariant reads the valuation at the
parameters the term uses only. -/
theorem WellDenoted_lparams {ps : List Name} {e : Expr} (he : e.lparamsIn ps = true)
    (h : ∀ n ∈ ps, φ n = φ' n) {ρ : Nat → V} :
    WellDenoted M φ ρ e ↔ WellDenoted M φ' ρ e := by
  induction e generalizing ρ with
  | bvar i => simp
  | sort u => simp
  | const c ls => simp
  | app f a ihf iha =>
    simp only [Expr.lparamsIn_app, Bool.and_eq_true] at he
    rw [WellDenoted_app, WellDenoted_app, ihf he.1, iha he.2,
      interp_lparams he.1 h, interp_lparams he.2 h]
  | lam A b ihA ihb =>
    simp only [Expr.lparamsIn_lam, Bool.and_eq_true] at he
    rw [WellDenoted_lam, WellDenoted_lam, ihA he.1, interp_lparams he.1 h]
    exact and_congr Iff.rfl (and_congr Iff.rfl
      (forall_congr' fun x => imp_congr Iff.rfl (ihb he.2)))
  | pi A B ihA ihB =>
    simp only [Expr.lparamsIn_pi, Bool.and_eq_true] at he
    rw [WellDenoted_pi, WellDenoted_pi, ihA he.1, interp_lparams he.1 h]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr
      (forall_congr' fun x => imp_congr Iff.rfl ?_)
      (forall_congr' fun x => imp_congr Iff.rfl ?_)))
    · exact ihB he.2
    · rw [interp_lparams he.2 h]
  | letE T v b _ ihv ihb =>
    simp only [Expr.lparamsIn_letE, Bool.and_eq_true] at he
    rw [WellDenoted_letE, WellDenoted_letE, ihv he.1.2, interp_lparams he.1.2 h, ihb he.2]

/-! ## A body that does not use its variable (new) -/

/-- A body that does not mention the bound variable denotes the same at every value of it. -/
theorem interp_const_body {b : Expr} {ρ : Nat → V} (h : b.usesVar 0 = false) (x y : V) :
    interp M φ (cons x ρ) b = interp M φ (cons y ρ) b := by
  apply interp_usesVar
  intro i hi
  cases i with
  | zero => rw [h] at hi; exact absurd hi Bool.false_ne_true
  | succ i => rfl

end ZfStages
