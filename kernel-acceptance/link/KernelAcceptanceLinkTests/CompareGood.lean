/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import BoundedFragmentLink.EveryFile
import KernelAcceptanceLinkTests.Closure

/-!
# Two checks of the four theorems `…_good`

`checkGood n decls`: the statement of `n` is `Good 3 ZFSet.{3} decls` and nothing else: no hypothesis, no level parameter, that
list. Controls: the bound 2, and another list, are each reported as different.

`offerAltered`: for the must-fail files `MustFail/Good….lean`. It writes the subject's list out again, as it is or with one
declaration replaced, and offers the subject's theorem straight to Lean's kernel (`addDecl`, no elaborator in between) as a
proof of the same statement about that list.
-/

namespace KernelAcceptanceLinkTests

open Lean BoundedFragmentLink

/-- The statement the four theorems have, about any list: what `checkGood` compares with. -/
abbrev GoodAt3 (decls : List Checker.Translate.FDecl) : Prop := Good 3 ZFSet.{3} decls

/-- The body of `GoodAt3` about the list `d`, written out. -/
def goodAt3 (d : Name) : CoreM Expr := do
  let .lam _ _ b _ := (← getConstInfoDefn ``GoodAt3).value | throwError "GOOD-STATEMENT FAIL GoodAt3 is not a function"
  return b.instantiate1 (.const d [])

/-- Fails unless the statement of `n` is `Good 3 ZFSet.{3} d`, with nothing before it. -/
def checkGood (n d other : Name) : CoreM Unit := do
  let ci ← getConstInfo n
  let same (e : Expr) : Bool := Expr.equal ci.type e
  let e ← goodAt3 d
  unless ci.levelParams.isEmpty && e.isAppOf ``Good && same e do throwError "GOOD-STATEMENT FAIL {n}"
  let two := e.replace fun x => if x == mkRawNatLit 3 then some (mkRawNatLit 2) else none
  if two == e || same two then throwError "GOOD-STATEMENT-CONTROL FAIL {n}: 2 for 3 passed"
  if same (← goodAt3 other) then throwError "GOOD-STATEMENT-CONTROL FAIL {n}: another list passed"
  IO.println s!"GOOD-STATEMENT ok {n} is Good 3 ZFSet.\{3} {d}, no hypothesis; with 2 for 3, or about {other}, it is not"

/-- Offers `thm`, a theorem about the list `decls`, to the kernel as a proof of its statement about that list with the
declaration `old` replaced by `new` (`new = old`: the list as it is), under the name `thmName`. -/
def offerAltered (thm decls old new thmName : Name) : CoreM Unit := do
  let ci ← getConstInfoDefn decls
  unless ci.value.getUsedConstants.contains old do throwError "OFFER {old} is not in the list"
  let list := thmName ++ `list
  let value := ci.value.replace fun e => if e.isConstOf old then some (.const new []) else none
  addDecl (.defnDecl { ci with name := list, value := value, all := [list] })
  let ty := (← getConstInfo thm).type
  let ty' := ty.replace fun e => if e.isConstOf decls then some (.const list []) else none
  if ty' == ty then throwError "OFFER the statement does not name the list"
  addDecl (.thmDecl { name := thmName, levelParams := [], type := ty', value := .const thm [] })

end KernelAcceptanceLinkTests
