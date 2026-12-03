/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
The end-theorem scan: in the elaborated statements of `model_exists`,
`run_model_bounded`, `run_model_bounded_of`, `firstSubject_model`, `run_model_bounded_covered`,
`firstSubject_model_closed` and `firstSubject_closed_iff` (the last three added after a review;
the link harness's step `scan` wants seven `SCAN … ok` lines), every constant whose last name
component is a judgment (the list below, never copied) must be `Fragment.<that judgment>`, the
unchanged upstream one; and each statement must name at least one such constant (so the scan is not
vacuous). Control: a statement over a fake `Checks` defined here must be reported by the same scan.
Any failure is an error, so building this module fails; each scan prints one `SCAN … ok` line.
-/
import Lean
import BoundedFragmentLink.EndToEnd

namespace BoundedFragmentLinkTests.EndToEndScan

open Lean Elab Command

/-- The judgments (never copied). -/
def judgments : List String :=
  ["Expr", "Level", "Env", "ConstInfo", "IndSpec", "Red", "DefEq", "DefEqLams", "DefEqIn", "Infer",
   "DefOk", "ThmOk", "IndOk", "Decl", "Checks", "applyAll", "constantsOf", "LevelOracle"]

/-- The judgment-named constants of a declaration's statement, and those among them that are not
`Fragment.<judgment>`; `none` if the declaration is missing. -/
def scanStatement (env : Environment) (d : Name) : Option (Array Name × Array Name) := do
  let ci ← env.find? d
  let judg := ci.type.getUsedConstants.filter fun c => match c with
    | .str _ s => judgments.contains s
    | _ => false
  let bad := judg.filter fun c => match c with
    | .str _ s => c != Name.mkStr `Fragment s
    | _ => true
  return (judg, bad)

/-- The control's fake judgment: a `Checks` that is not upstream's. -/
def ScanControl.Checks (_ : List Fragment.Decl) : Prop := True

/-- The control's statement: over the fake `Checks` (and upstream's `Decl`). -/
theorem ScanControl.fake (ds : List Fragment.Decl) (_ : ScanControl.Checks ds) : ds = ds := rfl

/-- The control's twin: the same statement over upstream's `Checks`. -/
theorem ScanControl.twin (o : Fragment.LevelOracle) (ds : List Fragment.Decl)
    (_ : @Fragment.Checks o Fragment.Env.empty ds) : ds = ds := rfl

run_cmd do
  let env ← getEnv
  for d in [``BoundedFragment.model_exists, ``BoundedFragmentLink.run_model_bounded,
      ``BoundedFragmentLink.run_model_bounded_of, ``BoundedFragmentLink.firstSubject_model,
      ``BoundedFragmentLink.run_model_bounded_covered, ``BoundedFragmentLink.firstSubject_model_closed,
      ``BoundedFragmentLink.firstSubject_closed_iff] do
    match scanStatement env d with
    | none => throwError "SCAN {d} FAIL missing"
    | some (judg, bad) =>
      if judg.isEmpty then
        throwError "SCAN {d} FAIL no judgment-named constant in the statement (the scan would be vacuous)"
      unless bad.isEmpty do
        throwError "SCAN {d} FAIL judgment-named constants not from Fragment: {bad.toList}"
      logInfo m!"SCAN {d} ok judgment constants: {judg.toList}"
  -- the control must be reported, and its twin must pass
  match scanStatement env ``ScanControl.fake with
  | none => throwError "SCAN-CONTROL FAIL missing"
  | some (_, bad) =>
    if bad.isEmpty then
      throwError "SCAN-CONTROL FAIL: the scan passed a statement over a fake Checks"
    logInfo m!"SCAN-CONTROL ok: the fake judgment is reported: {bad.toList}"
  match scanStatement env ``ScanControl.twin with
  | none => throwError "SCAN-CONTROL-TWIN FAIL missing"
  | some (judg, bad) =>
    unless bad.isEmpty && judg.contains ``Fragment.Checks do
      throwError "SCAN-CONTROL-TWIN FAIL: the twin over upstream's Checks did not pass: {judg.toList} {bad.toList}"
    logInfo m!"SCAN-CONTROL-TWIN ok: {judg.toList}"

end BoundedFragmentLinkTests.EndToEndScan
