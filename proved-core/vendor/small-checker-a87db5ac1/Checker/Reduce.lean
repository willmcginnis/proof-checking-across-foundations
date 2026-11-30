/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the small checker: the trusted core.
-/
import Checker.Core

/-!
# Head reduction: β, ζ and δ

Every reduction here is a chain of the fragment's `Red` steps
(`Rules.lean`): `Red.beta` and `Red.zeta` at the head, `Red.delta` at
the head, each under `Red.appFn` for the arguments around it, chained by
`Red.trans` (`Red.refl` when nothing fires). ι is not implemented
yet: a recursor applied to a constructor stays as it is, and the
places that compare or inspect a reduced term report such a stuck head
(`stuck?`) so that their failure becomes a decline, not a reject.

There are no `let`-bound variables in a context: the fragment's
contexts hold types only, and `let` is reduced by substituting its value
(`Red.zeta`, `Infer.letE`).
-/

namespace Checker.Reduce

open Fragment
open Checker.Core

/-- The bound on the number of steps of one reduction. -/
def stepBound : Nat := 4096

/-- β and ζ at the head, repeated: `Red.beta` (`(fun A => b) a ↦ b.inst a`)
and `Red.zeta` (`letE T v b ↦ b.inst v`), each under `Red.appFn`, chained
by `Red.trans`. -/
def whnfCoreGo : Nat → Expr → CM Expr
  | 0, _ => outOfDepth
  | n + 1, e => do
    tick
    match spine e with
    | (.lam _ b, a :: rest) => whnfCoreGo n (Expr.mkAppN (← inst b a) rest)
    | (.letE _ v b, args) => whnfCoreGo n (Expr.mkAppN (← inst b v) args)
    | _ => pure e

def whnfCore (e : Expr) : CM Expr := whnfCoreGo stepBound e

/-- The definition at the head of `e`, if δ applies there: its name, its
levels and its position (`Red.delta`: a stored constant with a value,
used at as many levels as it has parameters). -/
def deltaHead? (env : CEnv) (e : Expr) : Option (Name × List Level × Nat) :=
  match headOf e with
  | .const c ls =>
    match env.find? c with
    | some ⟨⟨lps, _, .defn _⟩, _, o⟩ => if ls.length == lps.length then some (c, ls, o) else none
    | _ => none
  | _ => none

/-- One δ step at the head, under `Red.appFn`: `c.{ls} args ↦ v.instL lps ls args`
(`Red.delta`). `none` when the head is not a definition. -/
def unfold? (env : CEnv) (e : Expr) : CM (Option Expr) := do
  match spine e with
  | (.const c ls, args) =>
    match env.find? c with
    | some ⟨⟨lps, _, .defn v⟩, _, _⟩ =>
      if ls.length == lps.length then
        tick
        pure (some (Expr.mkAppN (← instL lps ls v) args))
      else pure none
    | _ => pure none
  | _ => pure none

/-- Full head reduction: β, ζ, then δ at the head, repeated. -/
def whnfGo (env : CEnv) : Nat → Expr → CM Expr
  | 0, _ => outOfDepth
  | n + 1, e => do
    let e ← whnfCore e
    match ← unfold? env e with
    | some e' => whnfGo env n e'
    | none => pure e

def whnf (env : CEnv) (e : Expr) : CM Expr := whnfGo env stepBound e

/-- Why a head-normal term might still reduce by a rule this step leaves
out: a recursor applied to all its arguments (ι, not yet implemented), or a
definition whose own check was declined (its δ is withheld), or a
definition used at the wrong number of levels (no δ rule applies; the
term is ill-formed, and its use is judged where it is typed). `none`
when the head is rigid. -/
def stuck? (env : CEnv) (e : Expr) : Option String :=
  match spine e with
  | (.const c ls, args) =>
    match env.find? c with
    | some ⟨_, .blockRec arity, _⟩ =>
      if args.length ≥ arity then some s!"needs ι (step 6): {c} applied to all its arguments" else none
    | some ⟨_, .declined, _⟩ => some s!"depends on a declined definition: {c}"
    | some ⟨⟨lps, _, .defn _⟩, _, _⟩ =>
      if ls.length != lps.length then some s!"wrong number of levels: {c}" else none
    | _ => none
  | _ => none

end Checker.Reduce
