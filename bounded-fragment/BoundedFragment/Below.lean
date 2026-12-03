/- SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment. New (not a copy): the level invariant of
the bounded soundness proof, and the lemmas the proof needs about it. -/
import Fragment.Modular

/-!
# The level invariant (V-free)

`Below adm N φ e`: every sort of `e` evaluates below `N` at `φ`, and every constant of `e` occurs at a
valuation `adm` admits. `BelowTy` is the class of inferred types: it also allows the sort `N` itself, at
the end of a `Π` spine. The judgments (`Red`, `Infer`, …) are the unchanged `Fragment` ones.

This file proves, with no set-theory class in sight: the closure of the classes under lifting,
substitution and level instantiation; that reduction keeps them and inference produces `BelowTy` types
(given an environment whose stored syntax is `Below` at every admissible use); the inversions of `Red` and
`Infer` on sorts and `Π`s; and the two "kill" lemmas the soundness proof uses (a term that is `BelowTy`
but not `Below` has no `Π` type, and is not a proposition).
-/

namespace BoundedFragment
open Fragment

/-! ## The definitions -/

/-- The subject class: sorts evaluate below `N`, constants occur at admissible valuations. -/
def Below (adm : Name → List Nat → Prop) (N : Nat) (φ : Name → Nat) : Expr → Prop
  | .bvar _ => True
  | .sort u => Level.eval φ u < N
  | .const c ls => adm c (ls.map (Level.eval φ))
  | .app f a => Below adm N φ f ∧ Below adm N φ a
  | .lam A b => Below adm N φ A ∧ Below adm N φ b
  | .pi A B => Below adm N φ A ∧ Below adm N φ B
  | .letE T v b => Below adm N φ T ∧ Below adm N φ v ∧ Below adm N φ b

/-- The inferred-type class: a sort may reach `N`; a `Π` has a `Below` domain and a `BelowTy` body;
any other term is `Below`. (The design's wildcard case written out, one clause per constructor.) -/
def BelowTy (adm : Name → List Nat → Prop) (N : Nat) (φ : Name → Nat) : Expr → Prop
  | .bvar i => Below adm N φ (.bvar i)
  | .sort u => Level.eval φ u ≤ N
  | .const c ls => Below adm N φ (.const c ls)
  | .app f a => Below adm N φ (.app f a)
  | .lam A b => Below adm N φ (.lam A b)
  | .pi A B => Below adm N φ A ∧ BelowTy adm N φ B
  | .letE T v b => Below adm N φ (.letE T v b)

/-- Every context entry is `Below`. -/
def CtxBelow (adm : Name → List Nat → Prop) (N : Nat) (φ : Name → Nat) (Γ : List Expr) : Prop :=
  ∀ A ∈ Γ, Below adm N φ A

/-- One stored constant: at every admissible use, its type, its value and its recursor rules'
right-hand sides are `Below`. -/
def CIBelow (adm : Name → List Nat → Prop) (N : Nat) (c : Name) (ci : ConstInfo) : Prop :=
  ∀ (φ : Name → Nat) (ls : List Level), ls.length = ci.lparams.length →
    adm c (ls.map (Level.eval φ)) →
      Below adm N φ (ci.type.instL ci.lparams ls) ∧
      (∀ v, ci.value? = some v → Below adm N φ (v.instL ci.lparams ls)) ∧
      (∀ nP nM nm nI rules, ci.kind = .recursor nP nM nm nI rules →
         ∀ rl ∈ rules, Below adm N φ (rl.rhs.instL ci.lparams ls))

/-- One declaration: what it stores is `CIBelow`; a theorem's proof is `Below` at every admissible
use; an inductive block admits its constructors wherever it admits its family (block-uniform). -/
def DeclBelow (adm : Name → List Nat → Prop) (N : Nat) : Decl → Prop
  | .defn c ci => CIBelow adm N c ci
  | .thm c ci v => CIBelow adm N c ci ∧ ∀ (φ : Name → Nat) (ls : List Level),
      ls.length = ci.lparams.length → adm c (ls.map (Level.eval φ)) →
        Below adm N φ (v.instL ci.lparams ls)
  | .ind S => (∀ p ∈ (Decl.ind S).stores, CIBelow adm N p.1 p.2) ∧
      ∀ vs, adm S.name vs → ∀ c ∈ S.ctors, adm c.name vs
  | .hole _ _ _ => False

/-- Every declaration of a list is `DeclBelow`. -/
def DeclsBelow (adm : Name → List Nat → Prop) (N : Nat) (ds : List Decl) : Prop :=
  ∀ d ∈ ds, DeclBelow adm N d

/-- Every constant the environment finds is `CIBelow`. -/
def EnvBelow (adm : Name → List Nat → Prop) (N : Nat) (env : Env) : Prop :=
  ∀ c ci, env.find? c = some ci → CIBelow adm N c ci

/-! ## Unfolding lemmas -/

section Syntax

variable {adm : Name → List Nat → Prop} {N : Nat} {φ : Name → Nat}

/-- `Below` of a variable. -/
@[simp] theorem below_bvar {i : Nat} : Below adm N φ (.bvar i) ↔ True := Iff.rfl
/-- `Below` of a sort. -/
@[simp] theorem below_sort {u : Level} : Below adm N φ (.sort u) ↔ Level.eval φ u < N := Iff.rfl
/-- `Below` of a constant. -/
@[simp] theorem below_const {c : Name} {ls : List Level} :
    Below adm N φ (.const c ls) ↔ adm c (ls.map (Level.eval φ)) := Iff.rfl
/-- `Below` of an application. -/
@[simp] theorem below_app {f a : Expr} :
    Below adm N φ (.app f a) ↔ Below adm N φ f ∧ Below adm N φ a := Iff.rfl
/-- `Below` of a lambda. -/
@[simp] theorem below_lam {A b : Expr} :
    Below adm N φ (.lam A b) ↔ Below adm N φ A ∧ Below adm N φ b := Iff.rfl
/-- `Below` of a `Π`. -/
@[simp] theorem below_pi {A B : Expr} :
    Below adm N φ (.pi A B) ↔ Below adm N φ A ∧ Below adm N φ B := Iff.rfl
/-- `Below` of a `let`. -/
@[simp] theorem below_letE {T v b : Expr} :
    Below adm N φ (.letE T v b) ↔ Below adm N φ T ∧ Below adm N φ v ∧ Below adm N φ b := Iff.rfl

/-- `BelowTy` of a variable is `Below`. -/
@[simp] theorem belowTy_bvar {i : Nat} : BelowTy adm N φ (.bvar i) ↔ Below adm N φ (.bvar i) := Iff.rfl
/-- `BelowTy` of a sort: its level is at most `N`. -/
@[simp] theorem belowTy_sort {u : Level} : BelowTy adm N φ (.sort u) ↔ Level.eval φ u ≤ N := Iff.rfl
/-- `BelowTy` of a constant is `Below`. -/
@[simp] theorem belowTy_const {c : Name} {ls : List Level} :
    BelowTy adm N φ (.const c ls) ↔ Below adm N φ (.const c ls) := Iff.rfl
/-- `BelowTy` of an application is `Below`. -/
@[simp] theorem belowTy_app {f a : Expr} :
    BelowTy adm N φ (.app f a) ↔ Below adm N φ (.app f a) := Iff.rfl
/-- `BelowTy` of a lambda is `Below`. -/
@[simp] theorem belowTy_lam {A b : Expr} :
    BelowTy adm N φ (.lam A b) ↔ Below adm N φ (.lam A b) := Iff.rfl
/-- `BelowTy` of a `Π`: a `Below` domain and a `BelowTy` body. -/
@[simp] theorem belowTy_pi {A B : Expr} :
    BelowTy adm N φ (.pi A B) ↔ Below adm N φ A ∧ BelowTy adm N φ B := Iff.rfl
/-- `BelowTy` of a `let` is `Below`. -/
@[simp] theorem belowTy_letE {T v b : Expr} :
    BelowTy adm N φ (.letE T v b) ↔ Below adm N φ (.letE T v b) := Iff.rfl

/-- `CtxBelow` of the empty context. -/
@[simp] theorem ctxBelow_nil : CtxBelow adm N φ [] := by simp [CtxBelow]

/-- `CtxBelow` of an extended context. -/
@[simp] theorem ctxBelow_cons {A : Expr} {Γ : List Expr} :
    CtxBelow adm N φ (A :: Γ) ↔ Below adm N φ A ∧ CtxBelow adm N φ Γ := by
  simp [CtxBelow]

/-- A context entry of a `CtxBelow` context is `Below`. -/
theorem below_of_ctxBelow {Γ : List Expr} {i : Nat} {A : Expr} (hΓ : CtxBelow adm N φ Γ)
    (h : Γ[i]? = some A) : Below adm N φ A :=
  hΓ A (List.mem_of_getElem? h)

/-! ## Small facts at the valuation (item 7) -/

/-- From `BelowTy` of a sort, its level is at most `N`. -/
theorem eval_le_of_belowTy_sort {u : Level} (h : BelowTy adm N φ (.sort u)) : Level.eval φ u ≤ N :=
  belowTy_sort.1 h

/-- From `Below` of a sort, its level is below `N`. -/
theorem eval_lt_of_below_sort {u : Level} (h : Below adm N φ (.sort u)) : Level.eval φ u < N :=
  below_sort.1 h

/-- From `Below` of a constant, its valuation is admissible. -/
theorem adm_of_below_const {c : Name} {ls : List Level} (h : Below adm N φ (.const c ls)) :
    adm c (ls.map (Level.eval φ)) :=
  below_const.1 h

/-! ## `Below` and `BelowTy` -/

/-- A `Below` term is `BelowTy`. -/
theorem belowTy_of_below : ∀ {e : Expr}, Below adm N φ e → BelowTy adm N φ e
  | .bvar _, h => h
  | .sort _, h => belowTy_sort.2 (Nat.le_of_lt (below_sort.1 h))
  | .const _ _, h => h
  | .app _ _, h => h
  | .lam _ _, h => h
  | .pi _ _, h => belowTy_pi.2 ⟨(below_pi.1 h).1, belowTy_of_below (below_pi.1 h).2⟩
  | .letE _ _ _, h => h

/-- A term that is neither a sort nor a `Π` is `BelowTy` exactly when it is `Below`. -/
theorem belowTy_iff_below {e : Expr} (hs : ∀ u, e ≠ .sort u) (hp : ∀ A B, e ≠ .pi A B) :
    BelowTy adm N φ e ↔ Below adm N φ e := by
  cases e with
  | sort u => exact absurd rfl (hs u)
  | pi A B => exact absurd rfl (hp A B)
  | bvar _ => exact Iff.rfl
  | const _ _ => exact Iff.rfl
  | app _ _ => exact Iff.rfl
  | lam _ _ => exact Iff.rfl
  | letE _ _ _ => exact Iff.rfl

/-- A term that is `BelowTy` but not `Below` is a sort or a `Π`. -/
theorem sort_or_pi_of_belowTy_not_below : ∀ {e : Expr}, BelowTy adm N φ e → ¬ Below adm N φ e →
    (∃ u, e = .sort u) ∨ (∃ A B, e = .pi A B)
  | .sort u, _, _ => .inl ⟨u, rfl⟩
  | .pi A B, _, _ => .inr ⟨A, B, rfl⟩
  | .bvar _, h, hn => (hn h).elim
  | .const _ _, h, hn => (hn h).elim
  | .app _ _, h, hn => (hn h).elim
  | .lam _ _, h, hn => (hn h).elim
  | .letE _ _ _, h, hn => (hn h).elim

/-! ## Lifting and substitution (item 2) -/

/-- Lifting changes no `Below`. -/
theorem below_liftN (n : Nat) : ∀ (e : Expr) (k : Nat),
    Below adm N φ (e.liftN n k) ↔ Below adm N φ e
  | .bvar _, _ => by simp
  | .sort _, _ => by simp
  | .const _ _, _ => by simp
  | .app f a, k => by simp [below_liftN n f k, below_liftN n a k]
  | .lam A b, k => by simp [below_liftN n A k, below_liftN n b (k + 1)]
  | .pi A B, k => by simp [below_liftN n A k, below_liftN n B (k + 1)]
  | .letE T v b, k => by simp [below_liftN n T k, below_liftN n v k, below_liftN n b (k + 1)]

/-- Lifting changes no `BelowTy`. -/
theorem belowTy_liftN (n : Nat) : ∀ (e : Expr) (k : Nat),
    BelowTy adm N φ (e.liftN n k) ↔ BelowTy adm N φ e
  | .bvar _, _ => by simp
  | .sort _, _ => by simp
  | .const _ _, _ => by simp
  | .app f a, k => by simp [below_liftN n f k, below_liftN n a k]
  | .lam A b, k => by simp [below_liftN n A k, below_liftN n b (k + 1)]
  | .pi A B, k => by simp [below_liftN n A k, belowTy_liftN n B (k + 1)]
  | .letE T v b, k => by simp [below_liftN n T k, below_liftN n v k, below_liftN n b (k + 1)]

/-- Substituting a `Below` term into a `Below` term gives a `Below` term. -/
theorem below_inst {a : Expr} (ha : Below adm N φ a) :
    ∀ (e : Expr) (k : Nat), Below adm N φ e → Below adm N φ (e.inst a k)
  | .bvar i, k, _ => by
    simp only [Expr.inst_bvar]
    split
    · simp
    · split
      · exact (below_liftN k a 0).2 ha
      · simp
  | .sort _, _, h => h
  | .const _ _, _, h => h
  | .app f b, k, h => by
    rw [Expr.inst_app, below_app]
    exact ⟨below_inst ha f k (below_app.1 h).1, below_inst ha b k (below_app.1 h).2⟩
  | .lam A b, k, h => by
    rw [Expr.inst_lam, below_lam]
    exact ⟨below_inst ha A k (below_lam.1 h).1, below_inst ha b (k + 1) (below_lam.1 h).2⟩
  | .pi A B, k, h => by
    rw [Expr.inst_pi, below_pi]
    exact ⟨below_inst ha A k (below_pi.1 h).1, below_inst ha B (k + 1) (below_pi.1 h).2⟩
  | .letE T v b, k, h => by
    rw [Expr.inst_letE, below_letE]
    exact ⟨below_inst ha T k (below_letE.1 h).1, below_inst ha v k (below_letE.1 h).2.1,
      below_inst ha b (k + 1) (below_letE.1 h).2.2⟩

/-- Substituting a `Below` term into a `BelowTy` term gives a `BelowTy` term. -/
theorem belowTy_inst {a : Expr} (ha : Below adm N φ a) :
    ∀ (e : Expr) (k : Nat), BelowTy adm N φ e → BelowTy adm N φ (e.inst a k)
  | .bvar i, k, _ => by
    simp only [Expr.inst_bvar]
    split
    · simp
    · split
      · exact belowTy_of_below ((below_liftN k a 0).2 ha)
      · simp
  | .sort _, _, h => h
  | .pi A B, k, h => by
    rw [Expr.inst_pi, belowTy_pi]
    exact ⟨below_inst ha A k (belowTy_pi.1 h).1, belowTy_inst ha B (k + 1) (belowTy_pi.1 h).2⟩
  | .const c ls, k, h => belowTy_of_below (below_inst ha (.const c ls) k h)
  | .app f b, k, h => belowTy_of_below (below_inst ha (.app f b) k h)
  | .lam A b, k, h => belowTy_of_below (below_inst ha (.lam A b) k h)
  | .letE T v b, k, h => belowTy_of_below (below_inst ha (.letE T v b) k h)

/-- The substitution chain of `Below` arguments into a `Below` term is `Below`. -/
theorem below_instChain : ∀ (e : Expr) (as : List Expr), Below adm N φ e →
    (∀ a ∈ as, Below adm N φ a) → Below adm N φ (Expr.instChain e as)
  | _, [], h, _ => h
  | e, a :: as, h, has => by
    rw [Expr.instChain_cons]
    exact below_instChain _ as (below_inst (has a (by simp)) e _ h)
      (fun x hx => has x (by simp [hx]))

/-! ## Level instantiation -/

/-- `Below` after instantiating the level parameters is `Below` at the composed valuation. -/
theorem below_instL (ps : List Name) (ls : List Level) : ∀ (e : Expr),
    Below adm N φ (e.instL ps ls) ↔ Below adm N (Level.substVal φ ps ls) e
  | .bvar _ => by simp
  | .sort u => by simp [Level.eval_subst]
  | .const c us => by simp [List.map_map, Function.comp_def, Level.eval_subst]
  | .app f a => by simp [below_instL ps ls f, below_instL ps ls a]
  | .lam A b => by simp [below_instL ps ls A, below_instL ps ls b]
  | .pi A B => by simp [below_instL ps ls A, below_instL ps ls B]
  | .letE T v b => by simp [below_instL ps ls T, below_instL ps ls v, below_instL ps ls b]

/-- `BelowTy` after instantiating the level parameters is `BelowTy` at the composed valuation. -/
theorem belowTy_instL (ps : List Name) (ls : List Level) : ∀ (e : Expr),
    BelowTy adm N φ (e.instL ps ls) ↔ BelowTy adm N (Level.substVal φ ps ls) e
  | .bvar _ => by simp
  | .sort u => by simp [Level.eval_subst]
  | .const c us => by simp [List.map_map, Function.comp_def, Level.eval_subst]
  | .app f a => by simp [below_instL ps ls f, below_instL ps ls a]
  | .lam A b => by simp [below_instL ps ls A, below_instL ps ls b]
  | .pi A B => by simp [below_instL ps ls A, belowTy_instL ps ls B]
  | .letE T v b => by simp [below_instL ps ls T, below_instL ps ls v, below_instL ps ls b]

/-! ## Spines and telescopes -/

/-- An application spine is `Below` exactly when its head and its arguments are. -/
theorem below_mkAppN : ∀ (f : Expr) (args : List Expr),
    Below adm N φ (Expr.mkAppN f args) ↔ Below adm N φ f ∧ ∀ a ∈ args, Below adm N φ a
  | f, [] => by simp
  | f, a :: as => by
    rw [Expr.mkAppN_cons, below_mkAppN (.app f a) as, below_app]
    simp [and_assoc]

/-- An application spine is its head or an application. -/
theorem mkAppN_shape : ∀ (args : List Expr) (f : Expr),
    Expr.mkAppN f args = f ∨ ∃ g a, Expr.mkAppN f args = .app g a
  | [], f => .inl rfl
  | a :: as, f => by
    rw [Expr.mkAppN_cons]
    rcases mkAppN_shape as (.app f a) with h | ⟨g, b, h⟩
    · exact .inr ⟨f, a, h⟩
    · exact .inr ⟨g, b, h⟩

/-- A constant-headed spine is not a sort. -/
theorem mkAppN_const_ne_sort (c : Name) (us : List Level) (args : List Expr) (u : Level) :
    Expr.mkAppN (.const c us) args ≠ .sort u := by
  rcases mkAppN_shape args (.const c us) with h | ⟨g, a, h⟩ <;> rw [h] <;> intro h' <;> cases h'

/-- A constant-headed spine is not a `Π`. -/
theorem mkAppN_const_ne_pi (c : Name) (us : List Level) (args : List Expr) (A B : Expr) :
    Expr.mkAppN (.const c us) args ≠ .pi A B := by
  rcases mkAppN_shape args (.const c us) with h | ⟨g, a, h⟩ <;> rw [h] <;> intro h' <;> cases h'

/-- The domains a `BelowTy` telescope meets along `Below` arguments are `Below`. -/
theorem below_piDomains : ∀ (T : Expr) (as ds : List Expr), BelowTy adm N φ T →
    (∀ a ∈ as, Below adm N φ a) → Expr.piDomains T as = some ds → ∀ d ∈ ds, Below adm N φ d
  | _, [], ds, _, _, h => by
    simp [Expr.piDomains] at h
    subst h
    simp
  | .pi A B, a :: as, ds, hT, has, h => by
    simp only [Expr.piDomains, Option.map_eq_some_iff] at h
    obtain ⟨ds', hds', rfl⟩ := h
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact (belowTy_pi.1 hT).1
    · exact below_piDomains _ as ds' (belowTy_inst (has a (by simp)) B 0 (belowTy_pi.1 hT).2)
        (fun x hx => has x (by simp [hx])) hds' d hd
  | .bvar _, _ :: _, _, _, _, h => by simp [Expr.piDomains] at h
  | .sort _, _ :: _, _, _, _, h => by simp [Expr.piDomains] at h
  | .const _ _, _ :: _, _, _, _, h => by simp [Expr.piDomains] at h
  | .app _ _, _ :: _, _, _, _, h => by simp [Expr.piDomains] at h
  | .lam _ _, _ :: _, _, _, _, h => by simp [Expr.piDomains] at h
  | .letE _ _ _, _ :: _, _, _, _, h => by simp [Expr.piDomains] at h

/-- The residual of a `BelowTy` telescope along `Below` arguments is `BelowTy`. -/
theorem belowTy_piResidual : ∀ (T : Expr) (as : List Expr) (R : Expr), BelowTy adm N φ T →
    (∀ a ∈ as, Below adm N φ a) → Expr.piResidual T as = some R → BelowTy adm N φ R
  | _, [], R, hT, _, h => by
    simp only [Expr.piResidual_nil, Option.some.injEq] at h
    subst h
    exact hT
  | .pi A B, a :: as, R, hT, has, h => by
    rw [Expr.piResidual_pi_cons] at h
    exact belowTy_piResidual _ as R (belowTy_inst (has a (by simp)) B 0 (belowTy_pi.1 hT).2)
      (fun x hx => has x (by simp [hx])) h
  | .bvar _, _ :: _, _, _, _, h => by simp [Expr.piResidual] at h
  | .sort _, _ :: _, _, _, _, h => by simp [Expr.piResidual] at h
  | .const _ _, _ :: _, _, _, _, h => by simp [Expr.piResidual] at h
  | .app _ _, _ :: _, _, _, _, h => by simp [Expr.piResidual] at h
  | .lam _ _, _ :: _, _, _, _, h => by simp [Expr.piResidual] at h
  | .letE _ _ _, _ :: _, _, _, _, h => by simp [Expr.piResidual] at h

/-- The residual of a `Below` telescope along `Below` arguments is `Below`. -/
theorem below_piResidual : ∀ (T : Expr) (as : List Expr) (R : Expr), Below adm N φ T →
    (∀ a ∈ as, Below adm N φ a) → Expr.piResidual T as = some R → Below adm N φ R
  | _, [], R, hT, _, h => by
    simp only [Expr.piResidual_nil, Option.some.injEq] at h
    subst h
    exact hT
  | .pi A B, a :: as, R, hT, has, h => by
    rw [Expr.piResidual_pi_cons] at h
    exact below_piResidual _ as R (below_inst (has a (by simp)) B 0 (below_pi.1 hT).2)
      (fun x hx => has x (by simp [hx])) h
  | .bvar _, _ :: _, _, _, _, h => by simp [Expr.piResidual] at h
  | .sort _, _ :: _, _, _, _, h => by simp [Expr.piResidual] at h
  | .const _ _, _ :: _, _, _, _, h => by simp [Expr.piResidual] at h
  | .app _ _, _ :: _, _, _, _, h => by simp [Expr.piResidual] at h
  | .lam _ _, _ :: _, _, _, _, h => by simp [Expr.piResidual] at h
  | .letE _ _ _, _ :: _, _, _, _, h => by simp [Expr.piResidual] at h

/-! ## List facts in the forms the ι rules use -/

/-- An entry of `l.getD i d` satisfies what every member of `l` and `d` satisfy. -/
theorem getD_of_forall {P : Expr → Prop} {l : List Expr} {d : Expr} (hl : ∀ a ∈ l, P a) (hd : P d)
    (i : Nat) : P (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[i]? with
  | none => simpa using hd
  | some a => simpa using hl a (List.mem_of_getElem? h)

/-- What holds of every member of `l` holds of every member of `l.take n`. -/
theorem forall_mem_take {P : Expr → Prop} {l : List Expr} (hl : ∀ a ∈ l, P a) (n : Nat) :
    ∀ a ∈ l.take n, P a :=
  fun a ha => hl a (List.mem_of_mem_take ha)

/-- What holds of every member of `l` holds of every member of `l.drop n`. -/
theorem forall_mem_drop {P : Expr → Prop} {l : List Expr} (hl : ∀ a ∈ l, P a) (n : Nat) :
    ∀ a ∈ l.drop n, P a :=
  fun a ha => hl a (List.mem_of_mem_drop ha)

/-- What holds of every member of two lists holds of every member of their concatenation. -/
theorem forall_mem_append {P : Expr → Prop} {l₁ l₂ : List Expr} (h₁ : ∀ a ∈ l₁, P a)
    (h₂ : ∀ a ∈ l₂, P a) : ∀ a ∈ l₁ ++ l₂, P a :=
  fun a ha => (List.mem_append.1 ha).elim (h₁ a) (h₂ a)

/-- The left entries of a zip with `l₁` satisfy what every member of `l₁` satisfies. -/
theorem forall_mem_zip_left {P : Expr → Prop} {l₁ l₂ : List Expr} (h : ∀ a ∈ l₁, P a) :
    ∀ p ∈ l₁.zip l₂, P p.1
  | (a, _), hp => h a (List.of_mem_zip hp).1

/-- The right entries of a zip with `l₂` satisfy what every member of `l₂` satisfies. -/
theorem forall_mem_zip_right {P : Expr → Prop} {l₁ l₂ : List Expr} (h : ∀ a ∈ l₂, P a) :
    ∀ p ∈ l₁.zip l₂, P p.2
  | (_, b), hp => h b (List.of_mem_zip hp).2

/-! ## The environment (item 3) -/

/-- At an admissible use of a found constant, its instantiated type is `Below`. -/
theorem type_below_of_find {env : Env} (hE : EnvBelow adm N env) {c : Name} {ci : ConstInfo}
    {ls : List Level} (hfind : env.find? c = some ci) (hls : ls.length = ci.lparams.length)
    (hadm : adm c (ls.map (Level.eval φ))) : Below adm N φ (ci.type.instL ci.lparams ls) :=
  (hE c ci hfind φ ls hls hadm).1

/-- At an admissible use of a found definition, its instantiated value is `Below`. -/
theorem value_below_of_find {env : Env} (hE : EnvBelow adm N env) {c : Name} {ci : ConstInfo}
    {ls : List Level} {v : Expr} (hfind : env.find? c = some ci) (hv : ci.value? = some v)
    (hls : ls.length = ci.lparams.length) (hadm : adm c (ls.map (Level.eval φ))) :
    Below adm N φ (v.instL ci.lparams ls) :=
  (hE c ci hfind φ ls hls hadm).2.1 v hv

/-- At an admissible use of a found recursor, each rule's instantiated right-hand side is `Below`. -/
theorem rule_below_of_find {env : Env} (hE : EnvBelow adm N env) {c : Name} {ci : ConstInfo}
    {ls : List Level} {nP nM nm nI : Nat} {rules : List RecRule} {rl : RecRule}
    (hfind : env.find? c = some ci) (hkind : ci.kind = .recursor nP nM nm nI rules) (hrl : rl ∈ rules)
    (hls : ls.length = ci.lparams.length) (hadm : adm c (ls.map (Level.eval φ))) :
    Below adm N φ (rl.rhs.instL ci.lparams ls) :=
  (hE c ci hfind φ ls hls hadm).2.2 nP nM nm nI rules hkind rl hrl

/-- The empty environment is `EnvBelow`. -/
theorem envBelow_empty : EnvBelow adm N Env.empty := by
  intro c ci h
  simp at h

/-- What a `DeclBelow` declaration stores is `CIBelow`. -/
theorem stores_below_of_declBelow {d : Decl} (h : DeclBelow adm N d) :
    ∀ p ∈ d.stores, CIBelow adm N p.1 p.2 := by
  cases d with
  | defn c ci =>
    intro p hp
    simp [Decl.stores, Decl.apply, Env.add, Env.empty] at hp
    subst hp
    exact h
  | thm c ci v =>
    intro p hp
    simp [Decl.stores, Decl.apply, Env.add, Env.empty] at hp
    subst hp
    simp only [DeclBelow] at h
    exact h.1
  | ind S =>
    simp only [DeclBelow] at h
    exact h.1
  | hole c ps T =>
    simp only [DeclBelow] at h

/-- Storing a `DeclBelow` declaration keeps the environment `EnvBelow`. -/
theorem envBelow_apply {E : Env} {d : Decl} (hE : EnvBelow adm N E) (hd : DeclBelow adm N d) :
    EnvBelow adm N (d.apply E) := by
  intro c ci h
  rw [Decl.apply_eq] at h
  change (d.stores ++ E.consts).lookup c = some ci at h
  cases hl : d.stores.lookup c with
  | some e =>
    rw [lookup_append_of_some hl] at h
    cases h
    exact stores_below_of_declBelow hd _ (key_of_lookup hl)
  | none =>
    rw [lookup_append_of_none hl] at h
    exact hE c ci h

/-- Storing `DeclsBelow` declarations keeps the environment `EnvBelow`. -/
theorem envBelow_applyAll : ∀ {ds : List Decl} {E : Env}, EnvBelow adm N E → DeclsBelow adm N ds →
    EnvBelow adm N (Fragment.applyAll ds E)
  | [], _, hE, _ => hE
  | d :: ds, _, hE, hds =>
    envBelow_applyAll (ds := ds) (envBelow_apply hE (hds d (by simp))) (fun d' h => hds d' (by simp [h]))

/-- The environment of `DeclsBelow` declarations is `EnvBelow`. -/
theorem envBelow_applyAll_empty {ds : List Decl} (hds : DeclsBelow adm N ds) :
    EnvBelow adm N (Fragment.applyAll ds Env.empty) :=
  envBelow_applyAll envBelow_empty hds

/-- The ι reduct of a `Below` recursor spine whose reduced major's arguments are `Below` is `Below`. -/
theorem iota_reduct_below {env : Env} (hE : EnvBelow adm N env) {c : Name} {us : List Level}
    {ci : ConstInfo} {nP nM nm nI : Nat} {rules : List RecRule} {rl : RecRule}
    {args margs : List Expr} (hfind : env.find? c = some ci)
    (hkind : ci.kind = .recursor nP nM nm nI rules) (hus : us.length = ci.lparams.length)
    (hrl : rl ∈ rules) (hb : Below adm N φ (Expr.mkAppN (.const c us) args))
    (hm : ∀ a ∈ margs, Below adm N φ a) (n m : Nat) :
    Below adm N φ (Expr.mkAppN (rl.rhs.instL ci.lparams us) (args.take n ++ margs.drop m)) := by
  have hb' := (below_mkAppN _ _).1 hb
  refine (below_mkAppN _ _).2 ⟨?_, forall_mem_append (forall_mem_take hb'.2 n) (forall_mem_drop hm m)⟩
  exact rule_below_of_find hE hfind hkind hrl hus (below_const.1 hb'.1)

/-- The K-ι reduct of a `Below` recursor spine is `Below`. -/
theorem iotaK_reduct_below {env : Env} (hE : EnvBelow adm N env) {c : Name} {us : List Level}
    {ci : ConstInfo} {nP nM nm nI : Nat} {rules : List RecRule} {rl : RecRule}
    {args : List Expr} (hfind : env.find? c = some ci)
    (hkind : ci.kind = .recursor nP nM nm nI rules) (hus : us.length = ci.lparams.length)
    (hrl : rl ∈ rules) (hb : Below adm N φ (Expr.mkAppN (.const c us) args)) (n : Nat) :
    Below adm N φ (Expr.mkAppN (rl.rhs.instL ci.lparams us) (args.take n)) := by
  have hb' := (below_mkAppN _ _).1 hb
  exact (below_mkAppN _ _).2
    ⟨rule_below_of_find hE hfind hkind hrl hus (below_const.1 hb'.1), forall_mem_take hb'.2 n⟩

/-- The arguments of a reduced major that is `Below` are `Below`. -/
theorem margs_below_of_major {major : Expr} {cj : Name} {usj : List Level} {margs : List Expr}
    (hmeq : major = Expr.mkAppN (.const cj usj) margs) (h : Below adm N φ major) :
    ∀ a ∈ margs, Below adm N φ a := by
  subst hmeq
  exact ((below_mkAppN _ _).1 h).2

/-- `imaxNat` of two numbers at most `n` is at most `n`. -/
theorem imaxNat_le {a b n : Nat} (ha : a ≤ n) (hb : b ≤ n) : Level.imaxNat a b ≤ n := by
  unfold Level.imaxNat
  split
  · exact Nat.zero_le _
  · exact Nat.max_le.2 ⟨ha, hb⟩

end Syntax

/-! ## Inversions, preservation and the kill lemmas (items 4 to 6) -/

section Judgments

variable [LevelOracle] {env : Env} {adm : Name → List Nat → Prop} {N : Nat} {φ : Name → Nat}

/-- A reduction from a sort stays at that sort (general form). -/
theorem red_sort_inv_aux : ∀ {Γ : List Expr} {e e' : Expr}, Red env Γ e e' →
    ∀ u, e = .sort u → e' = .sort u
  | _, _, _, .refl => fun _ h => h
  | _, _, _, .trans h₁ h₂ => fun u h => red_sort_inv_aux h₂ u (red_sort_inv_aux h₁ u h)
  | _, _, _, .appFn _ => fun _ h => by cases h
  | _, _, _, .beta => fun _ h => by cases h
  | _, _, _, .zeta => fun _ h => by cases h
  | _, _, _, .delta .. => fun _ h => by cases h
  | _, _, _, .iota .. => fun u h => (mkAppN_const_ne_sort _ _ _ u h).elim
  | _, _, _, .iotaProp .. => fun u h => (mkAppN_const_ne_sort _ _ _ u h).elim
  | _, _, _, .iotaNested .. => fun u h => (mkAppN_const_ne_sort _ _ _ u h).elim
  | _, _, _, .iotaSlot .. => fun u h => (mkAppN_const_ne_sort _ _ _ u h).elim
  | _, _, _, .iotaNestedSlot .. => fun u h => (mkAppN_const_ne_sort _ _ _ u h).elim
  | _, _, _, .iotaStrict .. => fun u h => (mkAppN_const_ne_sort _ _ _ u h).elim
  | _, _, _, .iotaNestedStrict .. => fun u h => (mkAppN_const_ne_sort _ _ _ u h).elim
  | _, _, _, .iotaK .. => fun u h => (mkAppN_const_ne_sort _ _ _ u h).elim

/-- A sort does not reduce: `Red env Γ (.sort u) e → e = .sort u`. -/
theorem red_sort_inv {Γ : List Expr} {u : Level} {e : Expr} (h : Red env Γ (.sort u) e) :
    e = .sort u :=
  red_sort_inv_aux h u rfl

/-- A reduction from a `Π` stays at that `Π` (general form). -/
theorem red_pi_inv_aux : ∀ {Γ : List Expr} {e e' : Expr}, Red env Γ e e' →
    ∀ A B, e = .pi A B → e' = .pi A B
  | _, _, _, .refl => fun _ _ h => h
  | _, _, _, .trans h₁ h₂ => fun A B h => red_pi_inv_aux h₂ A B (red_pi_inv_aux h₁ A B h)
  | _, _, _, .appFn _ => fun _ _ h => by cases h
  | _, _, _, .beta => fun _ _ h => by cases h
  | _, _, _, .zeta => fun _ _ h => by cases h
  | _, _, _, .delta .. => fun _ _ h => by cases h
  | _, _, _, .iota .. => fun A B h => (mkAppN_const_ne_pi _ _ _ A B h).elim
  | _, _, _, .iotaProp .. => fun A B h => (mkAppN_const_ne_pi _ _ _ A B h).elim
  | _, _, _, .iotaNested .. => fun A B h => (mkAppN_const_ne_pi _ _ _ A B h).elim
  | _, _, _, .iotaSlot .. => fun A B h => (mkAppN_const_ne_pi _ _ _ A B h).elim
  | _, _, _, .iotaNestedSlot .. => fun A B h => (mkAppN_const_ne_pi _ _ _ A B h).elim
  | _, _, _, .iotaStrict .. => fun A B h => (mkAppN_const_ne_pi _ _ _ A B h).elim
  | _, _, _, .iotaNestedStrict .. => fun A B h => (mkAppN_const_ne_pi _ _ _ A B h).elim
  | _, _, _, .iotaK .. => fun A B h => (mkAppN_const_ne_pi _ _ _ A B h).elim

/-- A `Π` does not reduce: `Red env Γ (.pi A B) e → e = .pi A B`. -/
theorem red_pi_inv {Γ : List Expr} {A B e : Expr} (h : Red env Γ (.pi A B) e) : e = .pi A B :=
  red_pi_inv_aux h A B rfl

/-- The type inferred for a sort is the next sort. -/
theorem infer_sort_inv {Γ : List Expr} {u : Level} {T : Expr} (h : Infer env Γ (.sort u) T) :
    T = .sort (.succ u) := by
  cases h
  rfl

/-- The full inversion of `Infer.pi`. -/
theorem infer_pi_inv {Γ : List Expr} {A B T : Expr} (h : Infer env Γ (.pi A B) T) :
    ∃ s t u v, T = .sort (.imax u v) ∧ Infer env Γ A s ∧ Red env Γ s (.sort u) ∧
      Infer env (A :: Γ) B t ∧ Red env (A :: Γ) t (.sort v) := by
  cases h with
  | pi hA hu hB hv => exact ⟨_, _, _, _, rfl, hA, hu, hB, hv⟩

/-- Reduction keeps `Below`. -/
theorem red_below (hE : EnvBelow adm N env) : ∀ {Γ : List Expr} {e e' : Expr},
    Red env Γ e e' → Below adm N φ e → Below adm N φ e'
  | _, _, _, .refl => id
  | _, _, _, .trans h₁ h₂ => fun h => red_below hE h₂ (red_below hE h₁ h)
  | _, _, _, .appFn h => fun hb =>
    below_app.2 ⟨red_below hE h (below_app.1 hb).1, (below_app.1 hb).2⟩
  | _, _, _, .beta => fun hb =>
    below_inst (below_app.1 hb).2 _ 0 (below_lam.1 (below_app.1 hb).1).2
  | _, _, _, .zeta => fun hb =>
    below_inst (below_letE.1 hb).2.1 _ 0 (below_letE.1 hb).2.2
  | _, _, _, .delta hfind hv hls => fun hb => value_below_of_find hE hfind hv hls (below_const.1 hb)
  | _, _, _, .iota hfind hkind hus _ _ hmaj hmeq hrl .. => fun hb =>
    iota_reduct_below hE hfind hkind hus hrl hb (margs_below_of_major hmeq (red_below hE hmaj
      (getD_of_forall (P := Below adm N φ) ((below_mkAppN _ _).1 hb).2 (below_bvar.2 trivial) _))) _ _
  | _, _, _, .iotaProp hfind hkind hus _ _ hmaj hmeq hrl .. => fun hb =>
    iota_reduct_below hE hfind hkind hus hrl hb (margs_below_of_major hmeq (red_below hE hmaj
      (getD_of_forall (P := Below adm N φ) ((below_mkAppN _ _).1 hb).2 (below_bvar.2 trivial) _))) _ _
  | _, _, _, .iotaNested hfind hkind hus _ _ hmaj hmeq hrl .. => fun hb =>
    iota_reduct_below hE hfind hkind hus hrl hb (margs_below_of_major hmeq (red_below hE hmaj
      (getD_of_forall (P := Below adm N φ) ((below_mkAppN _ _).1 hb).2 (below_bvar.2 trivial) _))) _ _
  | _, _, _, .iotaSlot hfind hkind hus _ _ hmaj hmeq hrl .. => fun hb =>
    iota_reduct_below hE hfind hkind hus hrl hb (margs_below_of_major hmeq (red_below hE hmaj
      (getD_of_forall (P := Below adm N φ) ((below_mkAppN _ _).1 hb).2 (below_bvar.2 trivial) _))) _ _
  | _, _, _, .iotaNestedSlot hfind hkind hus _ _ hmaj hmeq hrl .. => fun hb =>
    iota_reduct_below hE hfind hkind hus hrl hb (margs_below_of_major hmeq (red_below hE hmaj
      (getD_of_forall (P := Below adm N φ) ((below_mkAppN _ _).1 hb).2 (below_bvar.2 trivial) _))) _ _
  | _, _, _, .iotaStrict hfind hkind hus _ _ hmaj hmeq hrl .. => fun hb =>
    iota_reduct_below hE hfind hkind hus hrl hb (margs_below_of_major hmeq (red_below hE hmaj
      (getD_of_forall (P := Below adm N φ) ((below_mkAppN _ _).1 hb).2 (below_bvar.2 trivial) _))) _ _
  | _, _, _, .iotaNestedStrict hfind hkind hus _ _ hmaj hmeq hrl .. => fun hb =>
    iota_reduct_below hE hfind hkind hus hrl hb (margs_below_of_major hmeq (red_below hE hmaj
      (getD_of_forall (P := Below adm N φ) ((below_mkAppN _ _).1 hb).2 (below_bvar.2 trivial) _))) _ _
  | _, _, _, .iotaK hfind hkind hus _ _ hrl .. => fun hb =>
    iotaK_reduct_below hE hfind hkind hus hrl hb _

/-- Reduction keeps `BelowTy`: a sort or a `Π` does not reduce, anything else is `Below`. -/
theorem red_belowTy (hE : EnvBelow adm N env) {Γ : List Expr} {e e' : Expr} (h : Red env Γ e e')
    (hb : BelowTy adm N φ e) : BelowTy adm N φ e' := by
  cases e with
  | sort u => rw [red_sort_inv h]; exact hb
  | pi A B => rw [red_pi_inv h]; exact hb
  | bvar _ => exact belowTy_of_below (red_below hE h hb)
  | const _ _ => exact belowTy_of_below (red_below hE h hb)
  | app _ _ => exact belowTy_of_below (red_below hE h hb)
  | lam _ _ => exact belowTy_of_below (red_below hE h hb)
  | letE _ _ _ => exact belowTy_of_below (red_below hE h hb)


/-- Inference from a `Below` subject in a `CtxBelow` context gives a `BelowTy` type.
-/
theorem infer_belowTy (hE : EnvBelow adm N env) : ∀ {Γ : List Expr} {e T : Expr},
    Infer env Γ e T → CtxBelow adm N φ Γ → Below adm N φ e → BelowTy adm N φ T
  | _, _, _, .bvar h => fun hΓ _ =>
    belowTy_of_below ((below_liftN _ _ 0).2 (below_of_ctxBelow hΓ h))
  | _, _, _, .sort => fun _ hb => by
    rw [belowTy_sort, Level.eval_succ]
    exact below_sort.1 hb
  | _, _, _, .const hfind hls => fun _ hb =>
    belowTy_of_below (type_below_of_find hE hfind hls (below_const.1 hb))
  | _, _, _, .pi hA hu hB hv => fun hΓ hb => by
    have hs := infer_belowTy hE hA hΓ (below_pi.1 hb).1
    have hu' := belowTy_sort.1 (red_belowTy hE hu hs)
    have ht := infer_belowTy hE hB (ctxBelow_cons.2 ⟨(below_pi.1 hb).1, hΓ⟩) (below_pi.1 hb).2
    have hv' := belowTy_sort.1 (red_belowTy hE hv ht)
    rw [belowTy_sort, Level.eval_imax]
    exact imaxNat_le hu' hv'
  | _, _, _, .lam _ _ hb => fun hΓ h =>
    belowTy_pi.2 ⟨(below_lam.1 h).1,
      infer_belowTy hE hb (ctxBelow_cons.2 ⟨(below_lam.1 h).1, hΓ⟩) (below_lam.1 h).2⟩
  | _, _, _, .app hf hr _ _ => fun hΓ hb =>
    belowTy_inst (below_app.1 hb).2 _ 0
      (belowTy_pi.1 (red_belowTy hE hr (infer_belowTy hE hf hΓ (below_app.1 hb).1))).2
  | _, _, _, .letE _ _ _ _ hb => fun hΓ h =>
    infer_belowTy hE hb hΓ (below_inst (below_letE.1 h).2.1 _ 0 (below_letE.1 h).2.2)

/-! ## The kill lemmas (item 6) -/

/-- A term that is `BelowTy` but not `Below` has a sort for its type. -/
theorem infer_sort_of_not_below {Γ : List Expr} {b tb : Expr} (hT : BelowTy adm N φ b)
    (hn : ¬ Below adm N φ b) (hI : Infer env Γ b tb) : ∃ w, tb = .sort w := by
  rcases sort_or_pi_of_belowTy_not_below hT hn with ⟨u, rfl⟩ | ⟨A, B, rfl⟩
  · exact ⟨_, infer_sort_inv hI⟩
  · obtain ⟨_, _, _, _, h, -⟩ := infer_pi_inv hI
    exact ⟨_, h⟩

/-- (a) A term that is `BelowTy` but not `Below` has no type that reduces to a `Π`
(used for the η rules). -/
theorem not_pi_of_not_below {Γ : List Expr} {b tb A B : Expr} (hT : BelowTy adm N φ b)
    (hn : ¬ Below adm N φ b) (hI : Infer env Γ b tb) (hR : Red env Γ tb (.pi A B)) : False := by
  obtain ⟨w, rfl⟩ := infer_sort_of_not_below hT hn hI
  have h := red_sort_inv hR
  cases h

/-- A sort whose value is not zero at `φ` is not the oracle's zero. -/
theorem oracle_eq_zero_false_of_eval_ne {u : Level} (h : Level.eval φ u ≠ 0) :
    LevelOracle.eq u .zero = false := by
  cases hq : LevelOracle.eq u .zero with
  | false => rfl
  | true => exact (h ((LevelOracle.eq_iff u .zero).1 hq φ)).elim

/-- The sort of the type of a term that is `BelowTy` but not `Below` is not zero at `φ`
(induction along the `Π` spine). -/
theorem eval_ne_zero_of_not_below : ∀ (T : Expr) {Γ : List Expr} {t : Expr} {u : Level},
    BelowTy adm N φ T → ¬ Below adm N φ T → Infer env Γ T t → Red env Γ t (.sort u) →
      Level.eval φ u ≠ 0
  | .sort w, _, _, _, _, _, hI, hR => by
    rw [infer_sort_inv hI] at hR
    have h := red_sort_inv hR
    cases h
    simp
  | .pi A B, _, _, _, hT, hn, hI, hR => by
    obtain ⟨_, _, _, v, rfl, -, -, hB, hv⟩ := infer_pi_inv hI
    have h := red_sort_inv hR
    cases h
    have hnB : ¬ Below adm N φ B := fun hB' => hn (below_pi.2 ⟨(belowTy_pi.1 hT).1, hB'⟩)
    have hne := eval_ne_zero_of_not_below B (belowTy_pi.1 hT).2 hnB hB hv
    simp [Level.imaxNat_eq_zero_iff, hne]
  | .bvar _, _, _, _, hT, hn, _, _ => (hn hT).elim
  | .const _ _, _, _, _, hT, hn, _, _ => (hn hT).elim
  | .app _ _, _, _, _, hT, hn, _, _ => (hn hT).elim
  | .lam _ _, _, _, _, hT, hn, _, _ => (hn hT).elim
  | .letE _ _ _, _, _, _, hT, hn, _, _ => (hn hT).elim

/-- (b) "Not a proposition": a term that is `BelowTy` but not `Below` has a type whose sort the oracle
does not call zero. -/
theorem not_prop_of_not_below {Γ : List Expr} {T t : Expr} {u : Level} (hT : BelowTy adm N φ T)
    (hn : ¬ Below adm N φ T) (hI : Infer env Γ T t) (hR : Red env Γ t (.sort u)) :
    LevelOracle.eq u .zero = false :=
  oracle_eq_zero_false_of_eval_ne (eval_ne_zero_of_not_below T hT hn hI hR)

/-- `proofIrrel`'s first premise on a term that is `BelowTy` but not `Below`: its type's type reduces
to a sort the oracle does not call zero. -/
theorem proofIrrel_first_of_not_below {Γ : List Expr} {a ta tta : Expr} {u : Level}
    (hn : ¬ Below adm N φ a) (hT : BelowTy adm N φ a) (hI : Infer env Γ a ta)
    (hI₂ : Infer env Γ ta tta) (hR : Red env Γ tta (.sort u)) : LevelOracle.eq u .zero = false := by
  obtain ⟨w, rfl⟩ := infer_sort_of_not_below hT hn hI
  rw [infer_sort_inv hI₂] at hR
  have h := red_sort_inv hR
  cases h
  exact oracle_eq_zero_false_of_eval_ne (φ := φ) (by simp)

end Judgments

end BoundedFragment
