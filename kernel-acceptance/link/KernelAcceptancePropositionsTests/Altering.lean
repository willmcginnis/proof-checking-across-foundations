/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptance.RunFile

/-!
# ✱54·43 altered, by its place in the file

The records of the file are constants (`File.r17`), written at build time; so the altered ones are made from them here, not written out.
-/

set_option autoImplicit false

namespace KernelAcceptancePropositionsTests

open Lean KernelAcceptance.Producer

/-- The place of the record of the theorem `name` in the list `decls`, and its constant. -/
def recordOf (decls : Name) (name : String) : CoreM (Nat × Name) := do
  let mut i := 0
  for e in listElems (← getConstInfoDefn decls).value do
    let some n := e.constName? | throwError "a record that is no constant"
    let v := (← getConstInfoDefn n).value
    if v.isAppOfArity ``Checker.Translate.FDecl.thm 2 then
      if let .lit (.strVal s) := (v.getArg! 0).getArg! 0 then
        if s == name then return (i, n)
    i := i + 1
  throwError "no theorem {name}"

/-- The body of a proof with the last two arguments of the lemma it ends in, the variables 1 and 0, exchanged. -/
partial def exchanged : Expr → Option Expr
  | e => match e.getAppFn.constName?, e.getAppArgs with
    | some ``Fragment.Expr.lam, #[A, b] => return mkApp2 e.getAppFn A (← exchanged b)
    | some ``Fragment.Expr.app, #[f, x] => do
      guard (f.isAppOfArity ``Fragment.Expr.app 2 && f.appArg! == mkApp (mkConst ``Fragment.Expr.bvar) (nat 1) && x == mkApp (mkConst ``Fragment.Expr.bvar) (nat 0))
      return mkApp2 e.getAppFn (mkApp2 f.getAppFn (f.getArg! 0) x) f.appArg!
    | _, _ => none

/-- The list `recs` with the record constant `old` replaced by `new`, under the name `name`. -/
def alteredRecs (name recs old new : Name) : CoreM Unit := do
  let ci ← getConstInfoDefn recs
  unless ci.value.getUsedConstants.contains old do throwError "ALTERED {old} is not in the list"
  addDecl (.defnDecl { ci with name, value := ci.value.replace fun e => if e.isConstOf old then some (.const new []) else none, all := [name] })

/-- ✱54·43 with the statement of ✱54·42 (`badStatement`), and with the two classes α and β that its proof gives its last lemma exchanged (`badProof`), in the file of the namespace `ns`; the lists of records with each (`withStatement`, `withProof`). -/
def alter5443 (ns : Name) : CoreM Unit := do
  let decls := ns ++ `File.decls; let recs := ns ++ `File.recs
  let (i, r) ← recordOf decls "PM.q54_43"; let (_, r') ← recordOf decls "PM.q54_42"
  let v := (← getConstInfoDefn r).value; let v' := (← getConstInfoDefn r').value
  let c := v.getArg! 0
  let bad (n : Name) (value : Expr) : CoreM Unit := addDecl (.defnDecl { name := n, levelParams := [], type := mkConst ``Checker.Translate.FDecl, value, hints := .abbrev, safety := .safe })
  bad `badStatement (mkApp2 v.getAppFn (mkApp3 c.getAppFn (c.getArg! 0) (c.getArg! 1) ((v'.getArg! 0).getArg! 2)) (v.getArg! 1))
  let some e := exchanged (v.getArg! 1) | throwError "the proof of ✱54·43 does not end in the variables 1 and 0"
  bad `badProof (mkApp2 v.getAppFn c e)
  alteredRecs `withStatement recs r `badStatement
  alteredRecs `withProof recs r `badProof
  IO.println s!"ALTERED ✱54·43 is the record {i}, {r}"

end KernelAcceptancePropositionsTests
