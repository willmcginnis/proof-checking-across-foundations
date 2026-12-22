/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import Lean
import ProvedCore.EndToEnd

/-!
# Comparing an old statement (of `bounded-fragment/link/`) with the one without acceptance

From the old statement the two binders `budget : Nat` and `h` (whose type mentions `ProvedCore.run`) are
removed; nothing after them may use them. The rest must be equal to the new statement, binder names (hygiene marks
apart) and binder kinds included. `checkPairs` does it for a list of pairs, then runs the controls: each new statement
with every numeral 3 made 2, each statement compared with itself, and a wrong pair must be reported as different.
-/

namespace KernelAcceptanceLinkTests.Compare

open Lean

/-- The statement without its binders `budget : Nat` and `h : … ProvedCore.run …`; `none` when they are not
there, next to each other, or something after them uses them. -/
def withoutAcceptance : Expr → Option Expr
  | .forallE n d b bi =>
    if n == `budget then
      match b with
      | .forallE m hd b2 _ =>
        if m == `h && d.isConstOf ``Nat && hd.getUsedConstants.contains ``ProvedCore.run
            && !b2.hasLooseBVar 0 && !b2.hasLooseBVar 1 then some (b2.lowerLooseBVars 2 2) else none
      | _ => none
    else (withoutAcceptance b).map fun b' => .forallE n d b' bi
  | _ => none

/-- `e` with the hygiene marks taken off its binder names: an arrow or an unnamed instance gets a name that holds the
module it was written in, which no copy in another file can share. Nothing else is changed. -/
def plainNames : Expr → Expr
  | .forallE n d b bi => .forallE n.eraseMacroScopes (plainNames d) (plainNames b) bi
  | .lam n d b bi => .lam n.eraseMacroScopes (plainNames d) (plainNames b) bi
  | .letE n t v b nd => .letE n.eraseMacroScopes (plainNames t) (plainNames v) (plainNames b) nd
  | .app f a => .app (plainNames f) (plainNames a)
  | .mdata m e => .mdata m (plainNames e)
  | .proj s i e => .proj s i (plainNames e)
  | e => e

/-- The statement `old` without acceptance is `new`: names of binders (hygiene marks apart) and their
kinds included. -/
def sameButAcceptance (old new : Expr) : Bool :=
  match withoutAcceptance old with
  | some t => Expr.equal (plainNames t) (plainNames new)
  | none => false

/-- Checks the pairs (old, new) and the controls; `with3` is how many of the new statements name a numeral 3. -/
def checkPairs (pairs : List (Name × Name)) (with3 : Nat) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let info (n : Name) : Elab.Command.CommandElabM ConstantInfo := match env.find? n with
    | some c => pure c | none => throwError "SAME-STATEMENT FAIL {n} missing"
  for (o, n) in pairs do
    let co ← info o; let cn ← info n
    unless co.levelParams == cn.levelParams && sameButAcceptance co.type cn.type do
      throwError "SAME-STATEMENT FAIL {o} against {n}"
    IO.println s!"SAME-STATEMENT ok {o} without budget and h is {n}"
  -- controls
  let mut refused : Nat := 0
  for (o, n) in pairs do
    let co ← info o; let cn ← info n
    let other := cn.type.replace fun e => if e == mkRawNatLit 3 then some (mkRawNatLit 2) else none
    if other == cn.type then IO.println s!"SAME-STATEMENT-NOTE {n} names no 3"
    else if sameButAcceptance co.type other then throwError "SAME-STATEMENT-CONTROL FAIL {n} with 2 for 3 passed"
    else refused := refused + 1
    if sameButAcceptance co.type co.type || sameButAcceptance cn.type cn.type then
      throwError "SAME-STATEMENT-CONTROL FAIL {o}: a statement passed against itself"
  let (p, _) :: (_, q) :: _ := pairs | throwError "SAME-STATEMENT-CONTROL FAIL fewer than two pairs"
  let a ← info p; let b ← info q
  if sameButAcceptance a.type b.type then throwError "SAME-STATEMENT-CONTROL FAIL a wrong pair passed"
  unless refused == with3 do throwError "SAME-STATEMENT-CONTROL FAIL {refused} statements with a 3, expected {with3}"
  let selfs := 2 * pairs.length
  IO.println s!"SAME-STATEMENT-CONTROL ok: {refused} statements with 2 for 3, {selfs} self-pairs, a wrong pair: all different"

end KernelAcceptanceLinkTests.Compare
