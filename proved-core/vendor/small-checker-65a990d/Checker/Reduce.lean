/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the small checker: the trusted core.
-/
import Checker.Core

/-!
# δ at the head, and what a stuck head is waiting for

`Red.delta` (`Rules.lean`) at the head of a spine, under `Red.appFn`
for the arguments around it. β, ζ and ι are in `Typing.lean`: ι's
certificates infer types and compare terms, so the reduction that fires
it lives in the same mutual block as `Infer` and `DefEq`.

There are no `let`-bound variables in a context: the fragment's
contexts hold types only, and `let` is reduced by substituting its value
(`Red.zeta`, `Infer.letE`).
-/

namespace Checker.Reduce

open Fragment
open Checker.Core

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

/-- Why a head-normal term might still reduce by a rule this checker
leaves out, or by one whose certificate it could not show: a recursor
applied to its whole telescope that ι did not fire on (its major is not
a constructor application, or a certificate the fragment's ι asks for
was not shown; Lean's kernel would still reduce some of these, by
structure η on the major or by K), a recursor of a block whose check was
declined, a definition whose own check was declined (its δ is
withheld), or a definition used at the wrong number of levels (no δ rule
applies; the term is ill-formed, and its use is judged where it is
typed). `none` when the head is rigid. -/
def stuck? (env : CEnv) (e : Expr) : Option String :=
  match spine e with
  | (.const c ls, args) =>
    match env.find? c with
    | some ⟨⟨_, _, .recursor nP nMot nMin nI _⟩, _, _⟩ =>
      if args.length ≥ nP + nMot + nMin + nI + 1 then
        some s!"ι did not fire: {c} applied to its whole telescope (its major is not a constructor application, or a certificate of the fragment's ι was not shown; structure η or K might still reduce it)"
      else none
    | some ⟨_, .assumedRec arity, _⟩ =>
      if args.length ≥ arity then some s!"depends on a declined inductive block: {c} applied to all its arguments" else none
    | some ⟨_, .declined, _⟩ => some s!"depends on a declined definition: {c}"
    | some ⟨⟨lps, _, .defn _⟩, _, _⟩ =>
      if ls.length != lps.length then some s!"wrong number of levels: {c}" else none
    | _ => none
  | _ => none

end Checker.Reduce
