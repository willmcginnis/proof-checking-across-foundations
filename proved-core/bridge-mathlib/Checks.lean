/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core-bridge-mathlib 0.1.0. Not part of the library: run it with
`lake env lean Checks.lean` after the build and read the lines starting `CHECK`.

-/
import BridgeMathlib

/-!
# Checks on `run_model_of_omegaInaccessibles`

1. The axioms it depends on, printed (the module itself pins the same list with `#guard_msgs`).
2. `statement-verbatim`: after binding `h`, its type is syntactically (up to bound-variable
   names) `run_model_of_setTheory`'s type instantiated at `V := ZFSet.{u}` and the instance
   `ConLecheBridge.setTheoryOfCarneiro h`.
   `statement-verbatim-negative`: the same comparison (`BridgeChecks.stmtMatches`) against three
   deliberately wrong expected types must report a mismatch for each: `run_model_of_univLib`'s
   type in place of `run_model_of_setTheory`'s, another `ConLeche.SetTheory ZFSet.{u}` instance
   (a fresh local) in place of `setTheoryOfCarneiro h`, and the universe level `u` in place of
   `u+1`.
3. `proof-term`: its proof is `run_model_of_setTheory` applied to `ZFSet.{u}`, exactly that
   instance, and the other three arguments.
   `proof-term-negative`: the same comparison (`BridgeChecks.proofMatches`) on four deliberately
   altered proof terms must report a mismatch for each: the head `run_model_of_univLib`, another
   instance (a fresh local), the arguments `decls` and `budget` swapped, and `ZFSet.{u+1}`.
4. `no-global-instance`: no instance of `ConLeche.SetTheory`, `Fragment.SetLib`,
   `Fragment.UnivLib` or `Fragment.IndLib` on `ZFSet.{0}` is found, even with
   `univLibOfSetTheory` a local instance (as in the theorem's section); controls: Mathlib's
   `Membership ZFSet ZFSet` is found, and with a local `ConLeche.SetTheory ZFSet` in context
   `Fragment.SetLib ZFSet` is found.
-/

open Lean Meta

namespace BridgeChecks

/-- The comparison `statement-verbatim` makes, shared with its negative control: the theorem's
type after its first binder (`rest`), zeta-reduced, against `expected`, as expressions (`==`). -/
def stmtMatches (rest expected : Expr) : MetaM Bool := do
  let rest ← zetaReduce (← instantiateMVars rest)
  return rest == expected

/-- The comparison `proof-term` makes, shared with its negative control: `body` is
`run_model_of_setTheory` applied to exactly `zf`, `inst` and the lambdas `xs[1]`, `xs[2]`,
`xs[3]`, in that order. -/
def proofMatches (body zf inst : Expr) (xs : Array Expr) : Bool :=
  xs.size == 4 && body.isAppOfArity ``ProvedCore.IndModel.run_model_of_setTheory 5 &&
    body.getArg! 0 == zf && body.getArg! 1 == inst &&
    body.getArg! 2 == xs[1]! && body.getArg! 3 == xs[2]! && body.getArg! 4 == xs[3]!

end BridgeChecks

#print axioms ProvedCore.IndModel.run_model_of_omegaInaccessibles

run_meta do
  let env ← getEnv
  let some c1 := env.find? ``ProvedCore.IndModel.run_model_of_omegaInaccessibles
    | throwError "CHECK statement-verbatim FAIL: theorem missing"
  let some c2 := env.find? ``ProvedCore.IndModel.run_model_of_setTheory
    | throwError "CHECK statement-verbatim FAIL: run_model_of_setTheory missing"
  let [u] := c1.levelParams | throwError "CHECK statement-verbatim FAIL: level params {c1.levelParams}"
  unless c2.levelParams.length == 1 do
    throwError "CHECK statement-verbatim FAIL: run_model_of_setTheory level params {c2.levelParams}"
  let lu := mkLevelParam u
  let t2 := c2.instantiateTypeLevelParams [mkLevelSucc lu]
  forallBoundedTelescope c1.type (some 1) fun hs rest => do
    unless hs.size == 1 do throwError "CHECK statement-verbatim FAIL: no first binder"
    let inst := mkApp (mkConst ``ConLecheBridge.setTheoryOfCarneiro [lu]) hs[0]!
    let expected ← instantiateForall t2 #[mkConst ``ZFSet [lu], inst]
    if (← BridgeChecks.stmtMatches rest expected) then
      logInfo m!"CHECK statement-verbatim pass (h : {(← inferType hs[0]!)})"
    else
      let rest ← zetaReduce (← instantiateMVars rest)
      let dq ← isDefEq rest expected
      throwError "CHECK statement-verbatim FAIL (definitionally equal: {dq}):\n{rest}\n---\n{expected}"

run_meta do
  let env ← getEnv
  let some c1 := env.find? ``ProvedCore.IndModel.run_model_of_omegaInaccessibles
    | throwError "CHECK statement-verbatim-negative FAIL: theorem missing"
  let some c2 := env.find? ``ProvedCore.IndModel.run_model_of_setTheory
    | throwError "CHECK statement-verbatim-negative FAIL: run_model_of_setTheory missing"
  let some c3 := env.find? ``ProvedCore.IndModel.run_model_of_univLib
    | throwError "CHECK statement-verbatim-negative FAIL: run_model_of_univLib missing"
  let [u] := c1.levelParams | throwError "CHECK statement-verbatim-negative FAIL: level params"
  unless c2.levelParams.length == 1 && c3.levelParams.length == 1 do
    throwError "CHECK statement-verbatim-negative FAIL: level params of the two restatements"
  let lu := mkLevelParam u
  let zf := mkConst ``ZFSet [lu]
  forallBoundedTelescope c1.type (some 1) fun hs rest => do
    unless hs.size == 1 do throwError "CHECK statement-verbatim-negative FAIL: no first binder"
    let inst := mkApp (mkConst ``ConLecheBridge.setTheoryOfCarneiro [lu]) hs[0]!
    withLocalDeclD `j (← inferType inst) fun j => do
      let right ← instantiateForall (c2.instantiateTypeLevelParams [mkLevelSucc lu]) #[zf, inst]
      unless (← BridgeChecks.stmtMatches rest right) do
        throwError "CHECK statement-verbatim-negative FAIL: the right expected type does not match, so the controls would show nothing"
      let wrong : List (String × Expr) := [
        ("run_model_of_univLib's type",
          (← instantiateForall (c3.instantiateTypeLevelParams [mkLevelSucc lu]) #[zf, inst])),
        ("another SetTheory instance",
          (← instantiateForall (c2.instantiateTypeLevelParams [mkLevelSucc lu]) #[zf, j])),
        ("level u in place of u+1",
          (← instantiateForall (c2.instantiateTypeLevelParams [lu]) #[zf, inst]))]
      let mut missed : Array String := #[]
      for (what, e) in wrong do
        if (← BridgeChecks.stmtMatches rest e) then missed := missed.push what
      unless missed.isEmpty do
        throwError "CHECK statement-verbatim-negative FAIL: wrong expected types reported as matching: {missed}"
      logInfo m!"CHECK statement-verbatim-negative pass: {wrong.length} of {wrong.length} wrong expected types reported as mismatches: {wrong.map (·.1)}"

run_meta do
  let env ← getEnv
  let some c1 := env.find? ``ProvedCore.IndModel.run_model_of_omegaInaccessibles
    | throwError "CHECK proof-term FAIL: theorem missing"
  let v ← match c1 with
    | .thmInfo t => pure t.value
    | _ => throwError "CHECK proof-term FAIL: not a theorem"
  let [u] := c1.levelParams | throwError "CHECK proof-term FAIL: level params"
  let lu := mkLevelParam u
  lambdaTelescope v fun xs body => do
    unless xs.size == 4 do throwError "CHECK proof-term FAIL: {xs.size} lambdas"
    let inst := mkApp (mkConst ``ConLecheBridge.setTheoryOfCarneiro [lu]) xs[0]!
    if BridgeChecks.proofMatches body (mkConst ``ZFSet [lu]) inst xs then
      logInfo m!"CHECK proof-term pass: {body}"
    else throwError "CHECK proof-term FAIL: {body}"

run_meta do
  let env ← getEnv
  let some c1 := env.find? ``ProvedCore.IndModel.run_model_of_omegaInaccessibles
    | throwError "CHECK proof-term-negative FAIL: theorem missing"
  let v ← match c1 with
    | .thmInfo t => pure t.value
    | _ => throwError "CHECK proof-term-negative FAIL: not a theorem"
  let [u] := c1.levelParams | throwError "CHECK proof-term-negative FAIL: level params"
  let lu := mkLevelParam u
  let zf := mkConst ``ZFSet [lu]
  lambdaTelescope v fun xs body => do
    unless xs.size == 4 do throwError "CHECK proof-term-negative FAIL: {xs.size} lambdas"
    let inst := mkApp (mkConst ``ConLecheBridge.setTheoryOfCarneiro [lu]) xs[0]!
    unless BridgeChecks.proofMatches body zf inst xs do
      throwError "CHECK proof-term-negative FAIL: the unaltered proof does not match, so the controls would show nothing"
    let f := body.getAppFn
    let a := body.getAppArgs
    unless a.size == 5 do throwError "CHECK proof-term-negative FAIL: {a.size} arguments"
    withLocalDeclD `j (← inferType inst) fun j => do
      let wrong : List (String × Expr) := [
        ("head run_model_of_univLib",
          mkAppN (mkConst ``ProvedCore.IndModel.run_model_of_univLib f.constLevels!) a),
        ("another SetTheory instance", mkAppN f #[a[0]!, j, a[2]!, a[3]!, a[4]!]),
        ("decls and budget swapped", mkAppN f #[a[0]!, a[1]!, a[3]!, a[2]!, a[4]!]),
        ("ZFSet at level u+1", mkAppN f #[mkConst ``ZFSet [mkLevelSucc lu], a[1]!, a[2]!, a[3]!, a[4]!])]
      let missed := (wrong.filter fun p => BridgeChecks.proofMatches p.2 zf inst xs).map (·.1)
      unless missed.isEmpty do
        throwError "CHECK proof-term-negative FAIL: altered proofs reported as matching: {missed}"
      logInfo m!"CHECK proof-term-negative pass: {wrong.length} of {wrong.length} altered proof terms reported as mismatches: {wrong.map (·.1)}"

section

attribute [local instance] ProvedCore.IndModel.univLibOfSetTheory

run_meta do
  let zf := mkConst ``ZFSet [Level.zero]
  let ctl ← mkAppM ``Membership #[zf, zf]
  let some _ ← synthInstance? ctl | throwError "CHECK no-global-instance FAIL: control Membership not found"
  let found ← [``ConLeche.SetTheory, ``Fragment.SetLib, ``Fragment.UnivLib, ``Fragment.IndLib].filterM
    fun cls => do return (← synthInstance? (← mkAppM cls #[zf])).isSome
  unless found.isEmpty do throwError "CHECK no-global-instance FAIL: found {found}"
  let stTy ← mkAppM ``ConLeche.SetTheory #[zf]
  let routed ← withLocalDecl `inst .instImplicit stTy fun i => do
    let some r ← synthInstance? (← mkAppM ``Fragment.SetLib #[zf]) | return false
    let r ← instantiateMVars r
    return r.containsFVar i.fvarId! && (r.getUsedConstants.contains ``ProvedCore.IndModel.univLibOfSetTheory)
  unless routed do throwError "CHECK no-global-instance FAIL: control with a local SetTheory failed"
  logInfo m!"CHECK no-global-instance pass: none of SetTheory/SetLib/UnivLib/IndLib on ZFSet at level 0; controls found Membership, and SetLib through univLibOfSetTheory from a local SetTheory"

end
