/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
The end-theorem scan: in the elaborated statements of `model_exists`,
`run_model_bounded`, `run_model_bounded_of`, `firstSubject_model`, `run_model_bounded_covered`,
`firstSubject_model_closed` and `firstSubject_closed_iff` (the last three added after a
review), and of the no-proof-of-False corollary's `no_closed_proof_of_forallProp`,
`firstSubject_no_proof_of_false`, `firstSubject_not_infer_forallProp` and `firstSubject_no_theorem_of_false`
(link package 0.2.0; the link harness wanted eleven `SCAN … ok` lines), and (link package
0.3.0) of `stringKept_model`, `stringKept_model_closed`, `stringKept_closed_iff`,
`run_no_proof_of_false_bounded`, the three String-kept no-proof-of-False statements and the first subject's
`firstSubject_blocks_exact`, `firstSubject_blocks_faithful_exact` (it wanted twenty), and (link package
0.4.0) of `qf_model`, `star9_model`, `star9_model_closed`, `star9_closed_iff` and the
three ✱9 no-proof-of-False statements (twenty-seven), and (0.4.1) of
`stringKept_annotations_identity` (twenty-eight), and (0.4.2) of
`no_proof_of_False_constant_of`, `run_no_proof_of_False_constant_bounded` and the two subjects' statements for the
constant `False` (thirty-two), and (0.6.0, in place of 0.5.0's six) of the ten theorems and
clauses of `Good` named at the end of the list below (forty-two wanted now), every constant whose last name
component is a judgment (the list below, never copied) must be `Fragment.<that judgment>`, the
unchanged upstream one; and each statement must name at least one such constant (so the scan is not
vacuous). Control: a statement over a fake `Checks` defined here must be reported by the same scan.
Any failure is an error, so building this module fails; each scan prints one `SCAN … ok` line.
-/
import Lean
import BoundedFragmentLink.EndToEnd
import BoundedFragmentLink.NoProofOfFalse
import BoundedFragmentLink.NoProofOfFalseRun
import BoundedFragmentLink.StringKeptEnd
import BoundedFragmentLink.StringKeptNoProofOfFalse
import BoundedFragmentLink.FirstSubjectExact
import BoundedFragmentLink.QFEnd
import BoundedFragmentLink.Star9End
import BoundedFragmentLink.Star9NoProofOfFalse
import BoundedFragmentLink.EveryFile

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
      ``BoundedFragmentLink.firstSubject_closed_iff, ``BoundedFragmentLink.no_closed_proof_of_forallProp,
      ``BoundedFragmentLink.firstSubject_no_proof_of_false, ``BoundedFragmentLink.firstSubject_not_infer_forallProp,
      ``BoundedFragmentLink.firstSubject_no_theorem_of_false,
      -- link 0.3.0: the String-kept end theorems, the general
      -- no-proof-of-False lemma, the first subject's exactness theorems
      ``BoundedFragmentLink.stringKept_model, ``BoundedFragmentLink.stringKept_model_closed,
      ``BoundedFragmentLink.stringKept_closed_iff, ``BoundedFragmentLink.run_no_proof_of_false_bounded,
      ``BoundedFragmentLink.stringKept_no_proof_of_false, ``BoundedFragmentLink.stringKept_not_infer_forallProp,
      ``BoundedFragmentLink.stringKept_no_theorem_of_false, ``BoundedFragmentLink.firstSubject_blocks_exact,
      ``BoundedFragmentLink.firstSubject_blocks_faithful_exact,
      -- link 0.4.0: the model theorem over the small file with reflexive fields (QF), and
      -- ✱9 without ✱9·31: its end theorems and its no-proof-of-False statements
      ``BoundedFragmentLink.qf_model, ``BoundedFragmentLink.star9_model, ``BoundedFragmentLink.star9_model_closed,
      ``BoundedFragmentLink.star9_closed_iff, ``BoundedFragmentLink.star9_no_proof_of_false,
      ``BoundedFragmentLink.star9_not_infer_forallProp, ``BoundedFragmentLink.star9_no_theorem_of_false,
      -- link 0.4.1: the String-kept subject's consumed annotations are identities
      ``BoundedFragmentLink.stringKept_annotations_identity,
      -- link 0.4.2: the no-proof statements for the constant `False`
      ``BoundedFragmentLink.no_proof_of_False_constant_of,
      ``BoundedFragmentLink.run_no_proof_of_False_constant_bounded,
      ``BoundedFragmentLink.stringKept_no_proof_of_False_constant,
      ``BoundedFragmentLink.star9_no_proof_of_False_constant,
      -- link 0.6.0: the theorem for every file: its proof from the judgments, the clauses of `Good` that name a judgment,
      -- and what follows from them
      ``BoundedFragmentLink.staysBelow_rec, ``BoundedFragmentLink.no_proof_of_falseStatement,
      ``BoundedFragmentLink.good_of_checks, ``BoundedFragmentLink.Good.checked, ``BoundedFragmentLink.Good.proofs,
      ``BoundedFragmentLink.Good.model, ``BoundedFragmentLink.Good.covered, ``BoundedFragmentLink.Good.no_proof,
      ``BoundedFragmentLink.Good.no_constant_proves, ``BoundedFragmentLink.Good.consistent] do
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
