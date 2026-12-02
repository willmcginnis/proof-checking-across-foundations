/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.1.0 (2026-11-29). Adapted from the small checker's
`checker/Checker/Core.lean` at commit a87db5ac1 (the budgeted term operations).
-/
import Fragment.Scope
import ProvedCore.Basics

/-!
# Term operations, budgeted, each returning its equation

The small checker re-implements the fragment's `Expr.liftN`, `Expr.inst`,
`Expr.instL` (`Syntax.lean`), `Expr.lparamsIn` (`Scope.lean`) and
syntactic equality in its monad, with a tick per node and a depth bound.
Here each copy returns, with its result, the equation saying it is the
fragment's function (`{x // x = e.liftN n k}`), or for a test the fact
it decides. The derivations are then about the fragment's own terms.
Two shortcuts of the small checker need a lemma each: a lift by zero is
the term itself (`liftN_zero`), and an instantiation of no level
parameters is the term itself (`instL_nil`).
-/

namespace ProvedCore

open Fragment

/-- The bound on the depth of every walk over a term. -/
def termDepth : Nat := 3000

theorem liftN_zero : ∀ (e : Expr) (k : Nat), Expr.liftN 0 e k = e
  | .bvar i, k => by simp
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app f a, k => by rw [Expr.liftN_app, liftN_zero f k, liftN_zero a k]
  | .lam A b, k => by rw [Expr.liftN_lam, liftN_zero A k, liftN_zero b (k + 1)]
  | .pi A B, k => by rw [Expr.liftN_pi, liftN_zero A k, liftN_zero B (k + 1)]
  | .letE T v b, k => by rw [Expr.liftN_letE, liftN_zero T k, liftN_zero v k, liftN_zero b (k + 1)]

theorem subst_nil (ls : List Level) : ∀ l : Level, Level.subst [] ls l = l
  | .zero => rfl
  | .succ l => congrArg Level.succ (subst_nil ls l)
  | .max a b => by
    show Level.max (Level.subst [] ls a) (Level.subst [] ls b) = _
    rw [subst_nil ls a, subst_nil ls b]
  | .imax a b => by
    show Level.imax (Level.subst [] ls a) (Level.subst [] ls b) = _
    rw [subst_nil ls a, subst_nil ls b]
  | .param _ => rfl

theorem instL_nil (ls : List Level) : ∀ e : Expr, Expr.instL [] ls e = e
  | .bvar _ => rfl
  | .sort u => by rw [Expr.instL_sort, subst_nil ls u]
  | .const c us => by
    rw [Expr.instL_const]
    have : Level.subst [] ls = id := funext (subst_nil ls)
    rw [this, List.map_id]
  | .app f a => by rw [Expr.instL_app, instL_nil ls f, instL_nil ls a]
  | .lam A b => by rw [Expr.instL_lam, instL_nil ls A, instL_nil ls b]
  | .pi A B => by rw [Expr.instL_pi, instL_nil ls A, instL_nil ls B]
  | .letE T v b => by rw [Expr.instL_letE, instL_nil ls T, instL_nil ls v, instL_nil ls b]

/-- `Expr.liftN n e k`. -/
def liftGo (n : Nat) : Nat → (e : Expr) → (k : Nat) → CM {x : Expr // x = e.liftN n k}
  | 0, _, _ => outOfDepth
  | _ + 1, .bvar i, k => do
    tick
    pure ⟨.bvar (if i < k then i else i + n), rfl⟩
  | _ + 1, .sort u, _ => do
    tick
    pure ⟨.sort u, rfl⟩
  | _ + 1, .const c ls, _ => do
    tick
    pure ⟨.const c ls, rfl⟩
  | d + 1, .app f a, k => do
    tick
    let ⟨f', hf⟩ ← liftGo n d f k
    let ⟨a', ha⟩ ← liftGo n d a k
    pure ⟨.app f' a', by subst hf; subst ha; rfl⟩
  | d + 1, .lam A b, k => do
    tick
    let ⟨A', hA⟩ ← liftGo n d A k
    let ⟨b', hb⟩ ← liftGo n d b (k + 1)
    pure ⟨.lam A' b', by subst hA; subst hb; rfl⟩
  | d + 1, .pi A B, k => do
    tick
    let ⟨A', hA⟩ ← liftGo n d A k
    let ⟨B', hB⟩ ← liftGo n d B (k + 1)
    pure ⟨.pi A' B', by subst hA; subst hB; rfl⟩
  | d + 1, .letE T v b, k => do
    tick
    let ⟨T', hT⟩ ← liftGo n d T k
    let ⟨v', hv⟩ ← liftGo n d v k
    let ⟨b', hb⟩ ← liftGo n d b (k + 1)
    pure ⟨.letE T' v' b', by subst hT; subst hv; subst hb; rfl⟩

/-- `Expr.liftN n e k`; a lift by zero is the term itself. -/
def liftN (n : Nat) (e : Expr) (k : Nat := 0) : CM {x : Expr // x = e.liftN n k} :=
  if h : n = 0 then pure ⟨e, by subst h; exact (liftN_zero e k).symm⟩ else liftGo n termDepth e k

/-- `Expr.inst e a k`. -/
def instGo (a : Expr) : Nat → (e : Expr) → (k : Nat) → CM {x : Expr // x = e.inst a k}
  | 0, _, _ => outOfDepth
  | _ + 1, .bvar i, k => do
    tick
    if h1 : i < k then pure ⟨.bvar i, by simp [h1]⟩
    else if h2 : i = k then do
      let ⟨x, hx⟩ ← liftN k a
      pure ⟨x, by simp [h2, hx]⟩
    else pure ⟨.bvar (i - 1), by simp [h1, h2]⟩
  | _ + 1, .sort u, _ => do
    tick
    pure ⟨.sort u, rfl⟩
  | _ + 1, .const c ls, _ => do
    tick
    pure ⟨.const c ls, rfl⟩
  | d + 1, .app f b, k => do
    tick
    let ⟨f', hf⟩ ← instGo a d f k
    let ⟨b', hb⟩ ← instGo a d b k
    pure ⟨.app f' b', by subst hf; subst hb; rfl⟩
  | d + 1, .lam A b, k => do
    tick
    let ⟨A', hA⟩ ← instGo a d A k
    let ⟨b', hb⟩ ← instGo a d b (k + 1)
    pure ⟨.lam A' b', by subst hA; subst hb; rfl⟩
  | d + 1, .pi A B, k => do
    tick
    let ⟨A', hA⟩ ← instGo a d A k
    let ⟨B', hB⟩ ← instGo a d B (k + 1)
    pure ⟨.pi A' B', by subst hA; subst hB; rfl⟩
  | d + 1, .letE T v b, k => do
    tick
    let ⟨T', hT⟩ ← instGo a d T k
    let ⟨v', hv⟩ ← instGo a d v k
    let ⟨b', hb⟩ ← instGo a d b (k + 1)
    pure ⟨.letE T' v' b', by subst hT; subst hv; subst hb; rfl⟩

/-- `Expr.inst e a`: `e[x := a]` for the innermost binder. -/
def inst (e a : Expr) : CM {x : Expr // x = e.inst a} := instGo a termDepth e 0

/-- `Expr.instL ps ls e`. -/
def instLGo (ps : List Name) (ls : List Level) : Nat → (e : Expr) → CM {x : Expr // x = e.instL ps ls}
  | 0, _ => outOfDepth
  | _ + 1, .bvar i => do
    tick
    pure ⟨.bvar i, rfl⟩
  | _ + 1, .sort u => do
    tick
    pure ⟨.sort (u.subst ps ls), rfl⟩
  | _ + 1, .const c us => do
    tick
    pure ⟨.const c (us.map (Level.subst ps ls)), rfl⟩
  | d + 1, .app f a => do
    tick
    let ⟨f', hf⟩ ← instLGo ps ls d f
    let ⟨a', ha⟩ ← instLGo ps ls d a
    pure ⟨.app f' a', by subst hf; subst ha; rfl⟩
  | d + 1, .lam A b => do
    tick
    let ⟨A', hA⟩ ← instLGo ps ls d A
    let ⟨b', hb⟩ ← instLGo ps ls d b
    pure ⟨.lam A' b', by subst hA; subst hb; rfl⟩
  | d + 1, .pi A B => do
    tick
    let ⟨A', hA⟩ ← instLGo ps ls d A
    let ⟨B', hB⟩ ← instLGo ps ls d B
    pure ⟨.pi A' B', by subst hA; subst hB; rfl⟩
  | d + 1, .letE T v b => do
    tick
    let ⟨T', hT⟩ ← instLGo ps ls d T
    let ⟨v', hv⟩ ← instLGo ps ls d v
    let ⟨b', hb⟩ ← instLGo ps ls d b
    pure ⟨.letE T' v' b', by subst hT; subst hv; subst hb; rfl⟩

/-- `Expr.instL ps ls e`; with no parameters it is the term itself. -/
def instL (ps : List Name) (ls : List Level) (e : Expr) : CM {x : Expr // x = e.instL ps ls} :=
  if h : ps = [] then pure ⟨e, by subst h; exact (instL_nil ls e).symm⟩ else instLGo ps ls termDepth e

/-- Syntactic equality, levels compared as trees: `true` only when `a = b`. -/
def synEqGo : Nat → (a b : Expr) → CM {r : Bool // r = true → a = b}
  | 0, _, _ => outOfDepth
  | _ + 1, .bvar i, .bvar j => do
    tick
    pure ⟨decide (i = j), fun h => by simp only [decide_eq_true_eq] at h; subst h; rfl⟩
  | _ + 1, .sort u, .sort v => do
    tick
    pure ⟨decide (u = v), fun h => by simp only [decide_eq_true_eq] at h; subst h; rfl⟩
  | _ + 1, .const c ls, .const c' ls' => do
    tick
    pure ⟨decide (c = c') && decide (ls = ls'), fun h => by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1; subst h2; rfl⟩
  | d + 1, .app f x, .app g y => do
    tick
    let ⟨r1, h1⟩ ← synEqGo d f g
    if hr1 : r1 = true then
      let ⟨r2, h2⟩ ← synEqGo d x y
      pure ⟨r2, fun h => by rw [h1 hr1, h2 h]⟩
    else pure ⟨false, fun h => absurd h Bool.false_ne_true⟩
  | d + 1, .lam A x, .lam B y => do
    tick
    let ⟨r1, h1⟩ ← synEqGo d A B
    if hr1 : r1 = true then
      let ⟨r2, h2⟩ ← synEqGo d x y
      pure ⟨r2, fun h => by rw [h1 hr1, h2 h]⟩
    else pure ⟨false, fun h => absurd h Bool.false_ne_true⟩
  | d + 1, .pi A x, .pi B y => do
    tick
    let ⟨r1, h1⟩ ← synEqGo d A B
    if hr1 : r1 = true then
      let ⟨r2, h2⟩ ← synEqGo d x y
      pure ⟨r2, fun h => by rw [h1 hr1, h2 h]⟩
    else pure ⟨false, fun h => absurd h Bool.false_ne_true⟩
  | d + 1, .letE T v x, .letE T' v' y => do
    tick
    let ⟨r1, h1⟩ ← synEqGo d T T'
    if hr1 : r1 = true then
      let ⟨r2, h2⟩ ← synEqGo d v v'
      if hr2 : r2 = true then
        let ⟨r3, h3⟩ ← synEqGo d x y
        pure ⟨r3, fun h => by rw [h1 hr1, h2 hr2, h3 h]⟩
      else pure ⟨false, fun h => absurd h Bool.false_ne_true⟩
    else pure ⟨false, fun h => absurd h Bool.false_ne_true⟩
  | _ + 1, _, _ => do
    tick
    pure ⟨false, fun h => absurd h Bool.false_ne_true⟩

def synEq (a b : Expr) : CM {r : Bool // r = true → a = b} := synEqGo termDepth a b

/-- `Expr.lparamsIn ps e`: `true` only when it holds. -/
def lparamsInGo (ps : List Name) : Nat → (e : Expr) → CM {r : Bool // r = true → e.lparamsIn ps = true}
  | 0, _ => outOfDepth
  | _ + 1, .bvar _ => do
    tick
    pure ⟨true, fun _ => rfl⟩
  | _ + 1, .sort u => do
    tick
    pure ⟨u.paramsIn ps, fun h => h⟩
  | _ + 1, .const _ ls => do
    tick
    pure ⟨ls.all (·.paramsIn ps), fun h => h⟩
  | d + 1, .app f a => do
    tick
    let ⟨r1, h1⟩ ← lparamsInGo ps d f
    if hr1 : r1 = true then
      let ⟨r2, h2⟩ ← lparamsInGo ps d a
      pure ⟨r2, fun h => by simp only [Expr.lparamsIn, h1 hr1, h2 h, Bool.and_self]⟩
    else pure ⟨false, fun h => absurd h Bool.false_ne_true⟩
  | d + 1, .lam A b => do
    tick
    let ⟨r1, h1⟩ ← lparamsInGo ps d A
    if hr1 : r1 = true then
      let ⟨r2, h2⟩ ← lparamsInGo ps d b
      pure ⟨r2, fun h => by simp only [Expr.lparamsIn, h1 hr1, h2 h, Bool.and_self]⟩
    else pure ⟨false, fun h => absurd h Bool.false_ne_true⟩
  | d + 1, .pi A B => do
    tick
    let ⟨r1, h1⟩ ← lparamsInGo ps d A
    if hr1 : r1 = true then
      let ⟨r2, h2⟩ ← lparamsInGo ps d B
      pure ⟨r2, fun h => by simp only [Expr.lparamsIn, h1 hr1, h2 h, Bool.and_self]⟩
    else pure ⟨false, fun h => absurd h Bool.false_ne_true⟩
  | d + 1, .letE T v b => do
    tick
    let ⟨r1, h1⟩ ← lparamsInGo ps d T
    if hr1 : r1 = true then
      let ⟨r2, h2⟩ ← lparamsInGo ps d v
      if hr2 : r2 = true then
        let ⟨r3, h3⟩ ← lparamsInGo ps d b
        pure ⟨r3, fun h => by simp only [Expr.lparamsIn, h1 hr1, h2 hr2, h3 h, Bool.and_self]⟩
      else pure ⟨false, fun h => absurd h Bool.false_ne_true⟩
    else pure ⟨false, fun h => absurd h Bool.false_ne_true⟩

def lparamsIn (ps : List Name) (e : Expr) : CM {r : Bool // r = true → e.lparamsIn ps = true} :=
  lparamsInGo ps termDepth e

/-- `Expr.piResidual T as` (`Syntax.lean`): what is left of a syntactic
Π-telescope once each argument has met its binder and been substituted
in; `none` when the telescope is too short. No tick of its own (0.3.2's
`piResidual`, `Core.lean` 318-321, ticks only in `inst`; the tick per
binder this had until proved-core 0.3.2 made ι cost 0.3.2 more). -/
def piResidual : (T : Expr) → (as : List Expr) → CM {r : Option Expr // r = Expr.piResidual T as}
  | T, [] => pure ⟨some T, by cases T <;> rfl⟩
  | .pi _ B, a :: as => do
    let ⟨B', hB⟩ ← inst B a
    let ⟨r, hr⟩ ← piResidual B' as
    pure ⟨r, by subst hB; subst hr; rfl⟩
  | .bvar _, _ :: _ => pure ⟨none, rfl⟩
  | .sort _, _ :: _ => pure ⟨none, rfl⟩
  | .const _ _, _ :: _ => pure ⟨none, rfl⟩
  | .app _ _, _ :: _ => pure ⟨none, rfl⟩
  | .lam _ _, _ :: _ => pure ⟨none, rfl⟩
  | .letE _ _ _, _ :: _ => pure ⟨none, rfl⟩

/-- `Expr.piDomains T as` (`Syntax.lean`): the binder domains the
arguments meet along a syntactic Π-telescope, each instantiated with the
arguments before it; `none` when the telescope is too short. No tick of
its own, as 0.3.2's `piDomains` (until proved-core 0.3.2, one per binder). -/
def piDomains : (T : Expr) → (as : List Expr) → CM {r : Option (List Expr) // r = Expr.piDomains T as}
  | T, [] => pure ⟨some [], by cases T <;> rfl⟩
  | .pi A B, a :: as => do
    let ⟨B', hB⟩ ← inst B a
    let ⟨r, hr⟩ ← piDomains B' as
    pure ⟨r.map (A :: ·), by subst hB; subst hr; rfl⟩
  | .bvar _, _ :: _ => pure ⟨none, rfl⟩
  | .sort _, _ :: _ => pure ⟨none, rfl⟩
  | .const _ _, _ :: _ => pure ⟨none, rfl⟩
  | .app _ _, _ :: _ => pure ⟨none, rfl⟩
  | .lam _ _, _ :: _ => pure ⟨none, rfl⟩
  | .letE _ _ _, _ :: _ => pure ⟨none, rfl⟩

/-- A test that must pass, with its fact. -/
def need (b : Bool) (msg : String) : CM (PLift (b = true)) :=
  if h : b = true then pure ⟨h⟩ else reject msg

end ProvedCore
