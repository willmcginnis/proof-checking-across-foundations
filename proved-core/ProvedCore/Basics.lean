/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.1.0 (2026-11-29). Adapted from the small checker's
`checker/Checker/Core.lean` at commit a87db5ac1 (the monad, spines).
-/
import Fragment.Rules

/-!
# The monad, the judgements at every oracle, spines

**The monad** is the small checker's: a run has a work budget (the ticked
term walks spend one tick per node, those along a telescope in
`InductSpec` one per Π binder; each call of `infer`, `whnfCore` and
`defEq` and each δ step, `unfold?`, spends one; the pure walks, such as
`specOfE`, `okC`, `sizeLe` and the annotation consumption, spend none) and
every recursion carries a depth bound, so a run always ends; running out
of either is a decline. A failure is `reject` (a definite violation),
`decline` (no claim) or `limit` (a bound ran out, also a decline).

**Proved by construction.** Inference, reduction and equality each return, with a
successful answer, a derivation of the fragment's judgement for it (`Rules.lean`):
`Der` for `Infer`, `DerRed` for `Red`, `DerEq` for `DefEq`, each at
*every* level oracle. No function consults an oracle: level comparisons
use our own procedure, proved sound (`LevelSound.lean`), and the
fragment's rules use oracle verdicts only as premises `… = true`, which a
sound `true` gives at every oracle. A failure carries nothing: the
theorems are about acceptance only.
-/

namespace ProvedCore

open Fragment

inductive Fail where
  | reject (msg : String)
  | decline (msg : String)
  | limit (msg : String)
  deriving Inhabited

def Fail.msg : Fail → String
  | .reject m => m
  | .decline m => m
  | .limit m => m

/-- The core's monad: failures, and the remaining work budget, which a
caught failure does not give back. -/
abbrev CM := ExceptT Fail (StateM Nat)

def reject {α : Type} (msg : String) : CM α := throw (.reject msg)
def decline {α : Type} (msg : String) : CM α := throw (.decline msg)
def outOfDepth {α : Type} : CM α := throw (.limit "depth: a term or a derivation is deeper than the checker's bound")

def tick : CM Unit := do
  let n ← get
  if n == 0 then throw (.limit "budget: the work budget for this declaration ran out")
  set (n - 1)

/-- Run `x`, returning its failure instead of raising it. -/
def attempt {α : Type} (x : CM α) : CM (Except Fail α) :=
  tryCatch (Except.ok <$> x) (fun e => pure (.error e))

/-- Run with a budget. -/
def runCM {α : Type} (budget : Nat) (x : CM α) : Except Fail α := (Id.run (x.run.run budget)).1

/-- Run with a budget, returning also the budget it leaves (a block's
check runs its parts on one budget, as 0.3.2's one `runCM`). -/
def runCMLeft {α : Type} (budget : Nat) (x : CM α) : Except Fail α × Nat := Id.run (x.run.run budget)

/-! ## The judgements, at every level oracle -/

/-- `Infer env Γ e T` at every level oracle. -/
abbrev Der (env : Env) (Γ : List Expr) (e T : Expr) : Prop :=
  ∀ o : LevelOracle, @Infer o env Γ e T

/-- `Red env Γ e e'` at every level oracle. -/
abbrev DerRed (env : Env) (Γ : List Expr) (e e' : Expr) : Prop :=
  ∀ o : LevelOracle, @Red o env Γ e e'

/-- `DefEq env Γ a b` at every level oracle. -/
abbrev DerEq (env : Env) (Γ : List Expr) (a b : Expr) : Prop :=
  ∀ o : LevelOracle, @DefEq o env Γ a b

/-- A relation between two lists, element by element. -/
inductive Forall2 {α : Type} (rel : α → α → Prop) : List α → List α → Prop
  | nil : Forall2 rel [] []
  | cons {a b : α} {as bs : List α} : rel a b → Forall2 rel as bs → Forall2 rel (a :: as) (b :: bs)

/-- Pairwise `DefEq` of two argument lists, at every level oracle. -/
abbrev DerArgs (env : Env) (Γ : List Expr) (as bs : List Expr) : Prop :=
  ∀ o : LevelOracle, Forall2 (@DefEq o env Γ) as bs

/-- `DefEqLams.inner`'s typed premise: the two terms' inferred types,
definitionally equal. -/
abbrev Typed (env : Env) (Γ : List Expr) (a b : Expr) : Prop :=
  ∀ o : LevelOracle, ∃ t₁ t₂, @Infer o env Γ a t₁ ∧ @Infer o env Γ b t₂ ∧ @DefEq o env Γ t₁ t₂

/-- What a λ-telescope comparison yields: a `DefEqLams` derivation, or a
`DefEq` with the typed premise, which an outer level turns into
`DefEqLams.inner`. -/
abbrev LamOk (env : Env) (Γ : List Expr) (a b : Expr) : Prop :=
  ∀ o : LevelOracle, @DefEqLams o env Γ a b ∨
    (@DefEq o env Γ a b ∧ ∃ t₁ t₂, @Infer o env Γ a t₁ ∧ @Infer o env Γ b t₂ ∧ @DefEq o env Γ t₁ t₂)

theorem LamOk.defEq {env : Env} {Γ : List Expr} {a b : Expr} (h : LamOk env Γ a b) :
    DerEq env Γ a b := fun o =>
  match h o with
  | .inl hl => .lams hl
  | .inr hr => hr.1

/-- An outer λ level: the domains, and the bodies' result. -/
theorem LamOk.outer {env : Env} {Γ : List Expr} {A₁ b₁ A₂ b₂ : Expr}
    (hA : DerEq env Γ A₁ A₂) (hb : LamOk env (A₂ :: Γ) b₁ b₂) :
    LamOk env Γ (.lam A₁ b₁) (.lam A₂ b₂) := fun o =>
  match hb o with
  | .inl hl => .inl (.outer (hA o) hl)
  | .inr ⟨hd, _, _, h₁, h₂, ht⟩ => .inl (.inner (hA o) hd h₁ h₂ ht)

/-- The answer of a comparison: `yes` with its derivation, a decisive
`no`, or `unk` (a rule left out might apply). -/
inductive R (P : Prop) where
  | yes (h : P)
  | no
  | unk (why : String)

def R.map {P Q : Prop} (f : P → Q) : R P → R Q
  | .yes h => .yes (f h)
  | .no => .no
  | .unk w => .unk w

/-! ## Spines -/

def spineAux : Expr → List Expr → Expr × List Expr
  | .app f a, acc => spineAux f (a :: acc)
  | e, acc => (e, acc)

/-- `e` as its head and its arguments, outermost first: `e = Expr.mkAppN h args`. -/
def spine (e : Expr) : Expr × List Expr := spineAux e []

def headOf (e : Expr) : Expr := (spine e).1

theorem mkAppN_spineAux : ∀ (e : Expr) (acc : List Expr),
    Expr.mkAppN (spineAux e acc).1 (spineAux e acc).2 = Expr.mkAppN e acc
  | .app f a, acc => mkAppN_spineAux f (a :: acc)
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .lam _ _, _ => rfl
  | .pi _ _, _ => rfl
  | .letE _ _ _, _ => rfl

theorem mkAppN_spine (e : Expr) : Expr.mkAppN (spine e).1 (spine e).2 = e :=
  mkAppN_spineAux e []

theorem eq_of_spine {e h : Expr} {as : List Expr} (hs : spine e = (h, as)) : e = Expr.mkAppN h as := by
  have := mkAppN_spine e
  rw [hs] at this
  exact this.symm

theorem headOf_eq {e h : Expr} (hh : headOf e = h) : e = Expr.mkAppN h (spine e).2 := by
  have := mkAppN_spine e
  unfold headOf at hh
  rw [hh] at this
  exact this.symm

/-! ## Reduction and congruence along a spine -/

theorem red_mkAppN [LevelOracle] {env : Env} {Γ : List Expr} :
    ∀ {f f' : Expr} (as : List Expr), Red env Γ f f' → Red env Γ (Expr.mkAppN f as) (Expr.mkAppN f' as)
  | _, _, [], h => h
  | f, f', a :: as, h => by
    show Red env Γ (Expr.mkAppN (.app f a) as) (Expr.mkAppN (.app f' a) as)
    exact red_mkAppN as (.appFn h)

theorem defEq_mkAppN [LevelOracle] {env : Env} {Γ : List Expr} :
    ∀ {f g : Expr} {as bs : List Expr}, DefEq env Γ f g → Forall2 (DefEq env Γ) as bs →
      DefEq env Γ (Expr.mkAppN f as) (Expr.mkAppN g bs)
  | _, _, [], [], h, .nil => h
  | f, g, a :: as, b :: bs, h, .cons ha hs => by
    show DefEq env Γ (Expr.mkAppN (.app f a) as) (Expr.mkAppN (.app g b) bs)
    exact defEq_mkAppN (.app h ha) hs

/-- Reduce the left side, then continue (`DefEq.redL`). -/
theorem DerEq.redL {env : Env} {Γ : List Expr} {a a' b : Expr} (ha : DerRed env Γ a a')
    (h : DerEq env Γ a' b) : DerEq env Γ a b := fun o => .redL (ha o) (h o)

/-- Reduce the right side, then continue (`DefEq.redL` through `DefEq.symm`). -/
theorem DerEq.redR {env : Env} {Γ : List Expr} {a b b' : Expr} (hb : DerRed env Γ b b')
    (h : DerEq env Γ a b') : DerEq env Γ a b := fun o => .symm (.redL (hb o) (.symm (h o)))

theorem DerRed.trans {env : Env} {Γ : List Expr} {a b c : Expr} (h₁ : DerRed env Γ a b)
    (h₂ : DerRed env Γ b c) : DerRed env Γ a c := fun o => .trans (h₁ o) (h₂ o)

theorem DerRed.refl {env : Env} {Γ : List Expr} {a : Expr} : DerRed env Γ a a := fun _ => .refl

end ProvedCore
