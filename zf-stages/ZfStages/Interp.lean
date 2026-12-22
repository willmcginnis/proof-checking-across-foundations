/-
SPDX-License-Identifier: Apache-2.0
Copied from con-leche (github.com/leanprover/con-leche), whitepaper/Fragment/Interp.lean at commit
4d3983423b57b7aa127118e1677517e5b40b959e,
Apache License 2.0, a copy in zf-stages/LICENSE-con-leche;
by way of bounded-fragment 0.1.0 (bounded-fragment/BoundedFragment/Interp.lean); part of zf-stages 0.1.0.
CHANGED: classic file in namespace ZfStages, over the stage interface (`Stages.lean`); the class-free section
`Env` (`cons`, `shiftE`, `instE` and their lemmas) is imported from the unchanged `Fragment.Interp`; the
definition of `interp` and every copied statement are unchanged; new: `interp_stage`, `interp_bdd` (the values of a
body over a domain lie in one stage, for every term).
-/

import ZfStages.Lib
import Fragment.Env
import Fragment.Interp
import Fragment.Hygiene

/-!
# The interpretation

`interp M φ ρ e` maps a term to a set: **total** (every term, well-typed
or not), **term-directed** (structural recursion on the term; no
derivation, no environment lookup, no `Option`), and **value-driven**:
at a binder the regime is read off the values (`piV`/`lamV`,
`Lib.lean`).  The parameters:

* `M : Name → List Nat → V`, the model's assignment of a set to every
  constant at every list of concrete levels (what the environment
  invariant `EnvModel.lean` constrains);
* `φ : Name → Nat`, the valuation of the level parameters;
* `ρ : Nat → V`, the values of the bound variables.

| term | value |
|---|---|
| `bvar i` | `ρ i` |
| `sort u` | `typeU (eval φ u)` |
| `const c ls` | `M c (ls.map (eval φ))` |
| `app f a` | `app ⟦f⟧ ⟦a⟧` |
| `lam A b` | `lamV ⟦A⟧ (fun x => ⟦b⟧ (x :: ρ))` |
| `pi A B` | `piV ⟦A⟧ (fun x => ⟦B⟧ (x :: ρ))` |
| `letE T v b` | `⟦b⟧ (⟦v⟧ :: ρ)` |

A `let` reads its body at the value's value; its type is not read,
as no type is read anywhere (the counterpart of con-leche's `Denotes`
`let` rule: `Denotes ρ v Y → Denotes (Y :: ρ) b X → Denotes ρ (let x :
T := v; b) X`, `interp_letE_of`).  The checker's ζ step substitutes
the value (`Red.zeta`), which the β-substitution lemma makes an
identity on every environment (`interp_zeta`), the point included.

`app` is uniform — `app pt a = pt` is the proposition regime's β and
`app_graph` the graph regime's — so the whole regime dispatch lives in
the two binder cases, and there it is a property of the values: a
function space is propositional when every fibre is a truth value, an
abstraction is the point when every body value is.  Over an empty
domain both are read as propositional (task #344).

A sort denotes its **universe of types** `typeU` (`Lib.lean`): the
truth values at `0`, above it the members of `univ n` that are types
— truth values, or the sets that are not the point and do not contain
it.  Con-leche's `ConLeche/Semantics/Interp.lean` reads a sort the
same way (its `univ` is `tyU`, `ConLeche/SetTheory/Derive/Univ.lean`),
and reads its binders by the same value-driven `piV`/`lamV`; where it
reads a constant through its basis valuation `bval`, the fragment
reads the model's assignment `M` directly, and its terms have no
equality, projection or proof-term constructors.
-/

namespace ZfStages
open Fragment
open ZfStages.SetLib

universe u

/-! ## Variable environments

Class-free, so not copied: `cons`, `cons_zero`, `cons_succ`, `shiftE`, `instE`, `shiftE_zero`,
`shiftE_zero_zero`, `instE_zero`, `cons_shiftE`, `cons_instE`, `shiftE_succ_cons` are imported from
the unchanged `Fragment.Interp`. -/

/-! ## The interpretation -/

variable {V : Type u} [SetLib V]

/-- **The interpretation**: total, term-directed, reading no type. -/
noncomputable def interp (M : Name → List Nat → V) (φ : Name → Nat) : (Nat → V) → Expr → V
  | ρ, .bvar i => ρ i
  | _, .sort u => typeU (u.eval φ)
  | _, .const c ls => M c (ls.map (Level.eval φ))
  | ρ, .app f a => app (interp M φ ρ f) (interp M φ ρ a)
  | ρ, .lam A b => lamV (interp M φ ρ A) fun x => interp M φ (cons x ρ) b
  | ρ, .pi A B => piV (interp M φ ρ A) fun x => interp M φ (cons x ρ) B
  | ρ, .letE _ v b => interp M φ (cons (interp M φ ρ v) ρ) b

variable (M : Name → List Nat → V) (φ : Name → Nat)

@[simp] theorem interp_bvar (ρ : Nat → V) (i : Nat) : interp M φ ρ (.bvar i) = ρ i := rfl
@[simp] theorem interp_sort (ρ : Nat → V) (u : Level) :
    interp M φ ρ (.sort u) = typeU (u.eval φ) := rfl
@[simp] theorem interp_const (ρ : Nat → V) (c : Name) (ls : List Level) :
    interp M φ ρ (.const c ls) = M c (ls.map (Level.eval φ)) := rfl
@[simp] theorem interp_app (ρ : Nat → V) (f a : Expr) :
    interp M φ ρ (.app f a) = app (interp M φ ρ f) (interp M φ ρ a) := rfl
@[simp] theorem interp_lam (ρ : Nat → V) (A : Expr) (b : Expr) :
    interp M φ ρ (.lam A b) =
      lamV (interp M φ ρ A) fun x => interp M φ (cons x ρ) b := rfl
@[simp] theorem interp_pi (ρ : Nat → V) (A : Expr) (B : Expr) :
    interp M φ ρ (.pi A B) =
      piV (interp M φ ρ A) fun x => interp M φ (cons x ρ) B := rfl
@[simp] theorem interp_letE (ρ : Nat → V) (T v b : Expr) :
    interp M φ ρ (.letE T v b) = interp M φ (cons (interp M φ ρ v) ρ) b := rfl

/-- **The `let` clause, in `Denotes`' shape**: a `let` whose value
denotes `Y` and whose body denotes `X` at `Y` pushed denotes `X`.  The
type is not read. -/
theorem interp_letE_of {ρ : Nat → V} {T v b : Expr} {Y X : V}
    (hv : interp M φ ρ v = Y) (hb : interp M φ (cons Y ρ) b = X) :
    interp M φ ρ (.letE T v b) = X := by
  rw [interp_letE, hv, hb]

/-! ## The substitution lemmas -/

/-- Lifting is an environment shift. -/
theorem interp_liftN (n : Nat) :
    ∀ (e : Expr) (k : Nat) (ρ : Nat → V),
      interp M φ ρ (e.liftN n k) = interp M φ (shiftE n k ρ) e := by
  intro e
  induction e with
  | bvar i =>
    intro k ρ
    simp only [Expr.liftN_bvar, interp_bvar, shiftE]
    split <;> rfl
  | sort u => intro k ρ; rfl
  | const c ls => intro k ρ; rfl
  | app f a ihf iha => intro k ρ; simp [ihf, iha]
  | lam A b ihA ihb =>
    intro k ρ
    simp only [Expr.liftN_lam, interp_lam, ihA]
    congr 1
    funext x
    rw [ihb, cons_shiftE]
  | pi A B ihA ihB =>
    intro k ρ
    simp only [Expr.liftN_pi, interp_pi, ihA]
    congr 1
    funext x
    rw [ihB, cons_shiftE]
  | letE T v b _ ihv ihb =>
    intro k ρ
    simp only [Expr.liftN_letE, interp_letE, ihv]
    rw [ihb, cons_shiftE]

/-- Instantiation is an environment update. -/
theorem interp_inst :
    ∀ (e a : Expr) (k : Nat) (ρ : Nat → V),
      interp M φ ρ (e.inst a k) =
        interp M φ (instE k (interp M φ (shiftE k 0 ρ) a) ρ) e := by
  intro e
  induction e with
  | bvar i =>
    intro a k ρ
    simp only [Expr.inst_bvar, interp_bvar, instE]
    by_cases h : i < k
    · simp [h]
    · by_cases h2 : i = k
      · simp only [ite_eq_right h, ite_eq_left h2]
        rw [interp_liftN]
      · simp [h, h2]
  | sort u => intro a k ρ; rfl
  | const c ls => intro a k ρ; rfl
  | app f b ihf ihb => intro a k ρ; simp [ihf, ihb]
  | lam A b ihA ihb =>
    intro a k ρ
    simp only [Expr.inst_lam, interp_lam, ihA]
    congr 1
    funext x
    rw [ihb, shiftE_succ_cons, cons_instE]
  | pi A B ihA ihB =>
    intro a k ρ
    simp only [Expr.inst_pi, interp_pi, ihA]
    congr 1
    funext x
    rw [ihB, shiftE_succ_cons, cons_instE]
  | letE T v b _ ihv ihb =>
    intro a k ρ
    simp only [Expr.inst_letE, interp_letE, ihv]
    rw [ihb, shiftE_succ_cons, cons_instE]

/-- **The β-substitution lemma**: substituting for the innermost
variable is consing its value. -/
theorem interp_inst0 (e a : Expr) (ρ : Nat → V) :
    interp M φ ρ (e.inst a) = interp M φ (cons (interp M φ ρ a) ρ) e := by
  rw [interp_inst, shiftE_zero_zero, instE_zero]

/-- **ζ is an identity**: a `let` denotes what its body with the value
substituted denotes — at every environment, the point included (as β
is at a lambda that is a graph; ζ has no lambda that could be the point). -/
theorem interp_zeta (T v b : Expr) (ρ : Nat → V) :
    interp M φ ρ (.letE T v b) = interp M φ ρ (b.inst v) := by
  rw [interp_letE, interp_inst0]

/-- Level instantiation is a change of valuation. -/
theorem interp_instL (ps : List Name) (ls : List Level) :
    ∀ (e : Expr) (ρ : Nat → V),
      interp M φ ρ (e.instL ps ls) = interp M (Level.substVal φ ps ls) ρ e := by
  intro e
  induction e with
  | bvar i => intro ρ; rfl
  | sort u => intro ρ; simp [Level.eval_subst]
  | const c us =>
    intro ρ
    simp only [Expr.instL_const, interp_const, List.map_map]
    congr 1
    apply List.map_congr_left
    intro l _
    exact Level.eval_subst φ ps ls l
  | app f a ihf iha => intro ρ; simp [ihf, iha]
  | lam A b ihA ihb =>
    intro ρ
    simp only [Expr.instL_lam, interp_lam, ihA]
    congr 1
    funext x
    exact ihb _
  | pi A B ihA ihB =>
    intro ρ
    simp only [Expr.instL_pi, interp_pi, ihA]
    congr 1
    funext x
    exact ihB _
  | letE T v b _ ihv ihb =>
    intro ρ
    simp only [Expr.instL_letE, interp_letE, ihv]
    exact ihb _

/-- The interpretation of a spine. -/
theorem interp_mkAppN (ρ : Nat → V) :
    ∀ (f : Expr) (args : List Expr),
      interp M φ ρ (Expr.mkAppN f args) =
        args.foldl (fun v a => app v (interp M φ ρ a)) (interp M φ ρ f)
  | _, [] => rfl
  | f, a :: args => by
    rw [Expr.mkAppN_cons, interp_mkAppN ρ (.app f a) args]
    rfl

/-! ## Every term is bounded (new)

A stage is closed under application, and one stage up it holds the function space and the graph over a member with
values in the stage. So, by induction on the term alone and with no typing, a term's value lies in a stage that
depends only on a stage holding the values of its loose variables. In particular the values of the body of any
binder over any set lie in one stage: the premise `Bdd` of the function-space laws holds at every binder of every
term, and no claim of the proof has to carry it. -/

/-- Every term is closed at some depth. -/
theorem exists_closedAt : ∀ e : Expr, ∃ N, e.closedAt N = true
  | .bvar i => ⟨i + 1, by simp⟩
  | .sort _ => ⟨0, rfl⟩
  | .const _ _ => ⟨0, rfl⟩
  | .app f a => by
    obtain ⟨m, hm⟩ := exists_closedAt f
    obtain ⟨n, hn⟩ := exists_closedAt a
    exact ⟨max m n, by
      simp [Expr.closedAt_mono (Nat.le_max_left m n) hm, Expr.closedAt_mono (Nat.le_max_right m n) hn]⟩
  | .lam A b => by
    obtain ⟨m, hm⟩ := exists_closedAt A
    obtain ⟨n, hn⟩ := exists_closedAt b
    exact ⟨max m n, by
      simp [Expr.closedAt_mono (Nat.le_max_left m n) hm,
        Expr.closedAt_mono (Nat.le_succ_of_le (Nat.le_max_right m n)) hn]⟩
  | .pi A B => by
    obtain ⟨m, hm⟩ := exists_closedAt A
    obtain ⟨n, hn⟩ := exists_closedAt B
    exact ⟨max m n, by
      simp [Expr.closedAt_mono (Nat.le_max_left m n) hm,
        Expr.closedAt_mono (Nat.le_succ_of_le (Nat.le_max_right m n)) hn]⟩
  | .letE T v b => by
    obtain ⟨l, hl⟩ := exists_closedAt T
    obtain ⟨m, hm⟩ := exists_closedAt v
    obtain ⟨n, hn⟩ := exists_closedAt b
    exact ⟨max l (max m n), by
      simp [Expr.closedAt_mono (Nat.le_max_left l (max m n)) hl,
        Expr.closedAt_mono (Nat.le_trans (Nat.le_max_left m n) (Nat.le_max_right l _)) hm,
        Expr.closedAt_mono (Nat.le_succ_of_le
          (Nat.le_trans (Nat.le_max_right m n) (Nat.le_max_right l _))) hn]⟩

/-- An environment's first `N` values lie in one stage. -/
theorem exists_stage_env (ρ : Nat → V) : ∀ N : Nat, ∃ k, ∀ i, i < N → ρ i ∈ˢ univ k
  | 0 => ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | N + 1 => by
    obtain ⟨k, hk⟩ := exists_stage_env ρ N
    obtain ⟨l, hl⟩ := exists_univ (ρ N)
    refine ⟨max k l, fun i hi => ?_⟩
    by_cases h : i = N
    · subst h; exact univ_mono (Nat.le_max_right _ _) hl
    · exact univ_mono (Nat.le_max_left _ _) (hk i (by omega))

/-- **A term's value lies in a stage that depends only on a stage holding its loose variables' values.** -/
theorem interp_stage : ∀ (e : Expr) (N : Nat), e.closedAt N = true → ∀ k : Nat,
    ∃ n, ∀ ρ : Nat → V, (∀ i, i < N → ρ i ∈ˢ univ k) → interp M φ ρ e ∈ˢ univ n
  | .bvar i, N, h, k => ⟨k, fun ρ hρ => hρ i (by simpa using h)⟩
  | .sort u, _, _, _ => ⟨Level.eval φ u + 1, fun _ _ => typeU_mem_univ_succ _⟩
  | .const c ls, _, _, _ => by
    obtain ⟨n, hn⟩ := exists_univ (M c (ls.map (Level.eval φ)))
    exact ⟨n, fun _ _ => hn⟩
  | .app f a, N, h, k => by
    simp only [Expr.closedAt_app, Bool.and_eq_true] at h
    obtain ⟨n, hn⟩ := interp_stage f N h.1 k
    exact ⟨n + 1, fun ρ hρ => app_mem_univ (Nat.succ_ne_zero n) (univ_mono (Nat.le_succ n) (hn ρ hρ))⟩
  | .lam A b, N, h, k => by
    simp only [Expr.closedAt_lam, Bool.and_eq_true] at h
    obtain ⟨a, ha⟩ := interp_stage A N h.1 k
    obtain ⟨n, hn⟩ := interp_stage b (N + 1) h.2 (max k (a + 1))
    exact ⟨max a n + 1, fun ρ hρ => lamV_mem_univ (univ_mono (Nat.le_max_left _ _) (ha ρ hρ))
      fun x hx => univ_mono (Nat.le_max_right _ _) (hn _ (stage_cons hρ (ha ρ hρ) hx))⟩
  | .pi A B, N, h, k => by
    simp only [Expr.closedAt_pi, Bool.and_eq_true] at h
    obtain ⟨a, ha⟩ := interp_stage A N h.1 k
    obtain ⟨n, hn⟩ := interp_stage B (N + 1) h.2 (max k (a + 1))
    exact ⟨max a n + 1, fun ρ hρ => piV_mem_univ_succ (univ_mono (Nat.le_max_left _ _) (ha ρ hρ))
      fun x hx => univ_mono (Nat.le_max_right _ _) (hn _ (stage_cons hρ (ha ρ hρ) hx))⟩
  | .letE T v b, N, h, k => by
    simp only [Expr.closedAt_letE, Bool.and_eq_true] at h
    obtain ⟨a, ha⟩ := interp_stage v N h.1.2 k
    obtain ⟨n, hn⟩ := interp_stage b (N + 1) h.2 (max k a)
    refine ⟨n, fun ρ hρ => hn _ fun i hi => ?_⟩
    cases i with
    | zero => exact univ_mono (Nat.le_max_right _ _) (ha ρ hρ)
    | succ i => exact univ_mono (Nat.le_max_left _ _) (hρ i (by omega))
where
  /-- A member of a member of `univ a` in front of an environment bounded by `univ k`. -/
  stage_cons {N k a : Nat} {ρ : Nat → V} {A x : V} (hρ : ∀ i, i < N → ρ i ∈ˢ univ k)
      (hA : A ∈ˢ univ a) (hx : x ∈ˢ A) : ∀ i, i < N + 1 → cons x ρ i ∈ˢ univ (max k (a + 1)) := by
    intro i hi
    cases i with
    | zero => exact univ_mono (Nat.le_max_right _ _) (mem_univ_succ_of_mem hA hx)
    | succ i => exact univ_mono (Nat.le_max_left _ _) (hρ i (by omega))

/-- **The body of a binder is bounded**, over any set `A` and at every environment, for every term `b`. -/
theorem interp_bdd (ρ : Nat → V) (A : V) (b : Expr) : Bdd A fun x => interp M φ (cons x ρ) b := by
  obtain ⟨N, hN⟩ := exists_closedAt b
  obtain ⟨k, hk⟩ := exists_stage_env ρ N
  obtain ⟨a, ha⟩ := exists_univ A
  obtain ⟨n, hn⟩ := interp_stage M φ b N hN (max k (a + 1))
  refine ⟨n, fun x hx => hn _ fun i hi => ?_⟩
  cases i with
  | zero => exact univ_mono (Nat.le_max_right _ _) (mem_univ_succ_of_mem ha hx)
  | succ i => exact univ_mono (Nat.le_max_left _ _) (hk i (by omega))

end ZfStages
