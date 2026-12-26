/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.9.0 (2026-12-23): arithmetic (`Numbers/`) on the core's terms, budget and reduction.
-/
import ProvedCore.Reduce

/-!
# Arithmetic for the core

`Numbers/Eval.lean` computes with numerals and returns con-leche's derivation of what it finds, for any type of terms and
any monad with a work budget. Here are the core's: its terms (`Tm`), its budget (`MemoSt.left`, and `num_tick_eq`: the
core's own `tick` is a charge of one by it), and its head reduction, in two halves, since an operation has to be met after
β, ζ and ι and before its definition is unfolded.

* `numRed`: `Nat.ble a b` or `Nat.beq a b` at two numbers, reduced to `Bool.true` or `Bool.false`. `whnfCore` asks it,
  after its table and before the ordinary rules.
* `numCmp`: two terms compared as numbers. `defEqRaw` asks it, after both sides are reduced and are not the same term,
  and before a definition is unfolded.

**Only where the facts hold.** Both read `PEnv.num`, which holds an operation only with a proof of what its theorem asks of the environment (`NumEnv.check`: selected facts about the
stored constants, for a definition its level parameters and its body, compared with recorded ones). An operation that fails is no operation here: its applications go the ordinary
way.

**What may not be lost.** Arithmetic is tried, on at most `numCap` ticks, and when it runs out of them or of depth the
ordinary rules follow, as before 0.9.0. Such an attempt is counted (`MemoSt.lost`), and `whnfCore` and `whnf` keep no reduct
that was worked out around one: no table holds a reduct that is what it is because ticks or depth ran out. Two more bounds are not of
that kind: a term that takes more than `numNodes` nodes or `numFuel` head reductions to read, or a number that would be too large, is *not
read as a number*, now or at any other time; the ordinary reduct is then the answer and is kept.
-/

namespace ProvedCore

open Fragment hiding Infer Red DefEq DefEqLams DefEqIn
open Sw

variable [Switch]

/-- The core's work budget, as `Numbers/Eval.lean` charges it. -/
def numBudget {E : Env} : Numbers.Budget (MemoSt E) Fail where
  left := MemoSt.left
  spend s k := { s with left := s.left - k }
  spent := .limit "budget: the work budget for this declaration ran out"
  left_spend _ _ := rfl

/-- The core's own `tick` is a charge of one by it. -/
theorem num_tick_eq {E : Env} : (tick : CM E Unit) = numBudget.charge 1 := by
  funext s
  match s with
  | { left := 0, .. } => rfl
  | { left := _ + 1, .. } => rfl

/-- Has a list at most three places? One look, however long it is. -/
def atMostThree {α : Type} : List α → Bool
  | _ :: _ :: _ :: _ :: _ => false
  | _ => true

/-- The core's terms. A constant's levels are handed out as con-leche's (`lvs`), which makes a list: so `const?` looks at
constants of at most three levels, more than any constant arithmetic asks about has. -/
instance : Numbers.TermLike Tm where
  toExpr := Tm.toExpr
  const? | .const c ls => if atMostThree ls then some ⟨(c, lvs ls), rfl⟩ else none
         | _ => none
  app? | .app f a => some ⟨(f, a), rfl⟩ | _ => none
  mkConst c ls := ⟨.const c (ls.map fun l => (Lev.ofLevel l).1), by
    rw [Tm.toExpr_const]
    congr 1
    induction ls with
    | nil => rfl
    | cons l ls ih => exact congr (congrArg List.cons (Lev.ofLevel l).2) ih⟩
  mkApp f a := ⟨.app f a, rfl⟩

/-- Head reduction as arithmetic asks for it: `core` is `whnfCore` at the depth of the caller. -/
def numStep (env : PEnv) (Γ : Ctx) (core : (t : Tm) → CM env.env {t' : Tm // TRed env.env Γ t t'}) :
    Numbers.Step env.env (fun _ => Γ.toExprs) Tm (MemoSt env.env) Fail where
  core := core
  unfold t := do pure ((← unfold? env t).map fun ⟨b, hb⟩ => ⟨b, hb Γ⟩)
  budget := numBudget
  tick := tick
  tick_eq := num_tick_eq

/-- The ticks one attempt at arithmetic may spend (fewer after one that gave up, `capped`). When they run out the ordinary rules follow.
-/
def numCap : Nat := 1000000

/-- The steps of head reduction one attempt may take on the way to a number (a number itself is read in one walk). -/
def numFuel : Nat := 64

/-- `Nat.ble a b` or `Nat.beq a b` at two numbers, reduced. `none`: it is not, or was not found to be. -/
def numRed (env : PEnv) (Γ : Ctx) (core : (t : Tm) → CM env.env {t' : Tm // TRed env.env Γ t t'}) (e : Tm) :
    CM env.env (Option {e' : Tm // TRed env.env Γ e e'}) := do
  if !Numbers.boolHead env.num e then return none
  match ← capped numCap (Numbers.boolRed env.num (numStep env Γ core) numFuel e) with
  | some (some ⟨r, h⟩) =>
    let ⟨s, hs⟩ ← share r
    pure (some ⟨s, by rw [hs]; exact h⟩)
  | _ => pure none

/-- Two terms, head-reduced by `core`, compared as numbers: `yes` for one number, with its derivation; `no` for two
different ones of Lean's own `Nat`, whose constructors never meet; `unk` when they are not both found to be numbers, or (0.9.2) when
the file's `Nat.zero` and `Nat.succ` are not known to be Lean's: then the ordinary comparison decides. -/
def numCmp (env : PEnv) (Γ : Ctx) (core : (t : Tm) → CM env.env {t' : Tm // TRed env.env Γ t t'}) (a b : Tm) :
    CM env.env (R (TEq env.env Γ a b)) := do
  if !Numbers.worthCmp env.num a b then return .unk ""
  match ← capped numCap (Numbers.evalCmp env.num (numStep env Γ core) numFuel a b true) with
  | some (.eq h) => pure (.yes h)
  | some .ne => if env.num.cases.isSome then pure .no else pure (.unk "")
  | _ => pure (.unk "")

end ProvedCore
