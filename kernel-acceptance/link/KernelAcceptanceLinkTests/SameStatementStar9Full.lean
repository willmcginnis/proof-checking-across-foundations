/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptanceLinkTests.Compare
import KernelAcceptanceLink.Star9
import KernelAcceptanceLink.StringKept
import KernelAcceptanceLink.Star9Full

/-!
# The statements for ✱9 with ✱9·31 are those for ✱9 without it, about the other list

This subject has no theorem with an acceptance hypothesis to compare with. Its twins are the statements of `Star9.lean`,
`Star9Accepted.lean` and one of `BoundedFragmentLink/Star9End.lean` (`star9_closed_iff`): each statement here has to be its twin with the constants `Star9.decls` and `Star9.A` replaced by
`Star9Full.decls` and `Star9Full.A`, and nothing else changed (binder names, hygiene marks apart, and binder kinds
included). One twin is the String-kept subject's: ✱9 without ✱9·31 consumes no annotation and so has no such theorem. For it `StringKept.decls`
is replaced too, so the test would also take that subject's theorem as the twin of `star9Full_checks` or `star9Full_blocks`; the list
of pairs below names the right ones. Controls: a
twin not replaced, a statement with every numeral 3 made 2, and a wrong pair are each reported as
different.
-/

open Lean BoundedFragmentLink KernelAcceptanceLink KernelAcceptanceLinkTests.Compare

/-- `e` about the subject with ✱9·31. -/
def toFull (e : Expr) : Expr := e.replace fun
  | .const n us => if n == ``Star9.decls || n == ``StringKept.decls then some (.const ``Star9Full.decls us)
      else if n == ``Star9.A then some (.const ``Star9Full.A us) else none
  | _ => none

run_cmd do
  let env ← getEnv
  let ty (n : Name) : Elab.Command.CommandElabM Expr := match env.find? n with
    | some c => if c.levelParams.isEmpty then pure c.type else throwError "SAME-STATEMENT FAIL {n} has level parameters"
    | none => throwError "SAME-STATEMENT FAIL {n} missing"
  let same (a b : Expr) : Bool := Expr.equal (plainNames a) (plainNames b)
  let pairs := [(``star9_checks, ``star9Full_checks), (``star9_blocks, ``star9Full_blocks),
    (``star9_model_proved, ``star9Full_model_proved),
    (``star9_model_closed_proved, ``star9Full_model_closed_proved),
    (``star9_no_proof_of_false_proved, ``star9Full_no_proof_of_false_proved),
    (``star9_not_infer_forallProp_proved, ``star9Full_not_infer_forallProp_proved),
    (``star9_no_theorem_of_false_proved, ``star9Full_no_theorem_of_false_proved),
    (``star9_no_proof_of_False_constant_proved, ``star9Full_no_proof_of_False_constant_proved),
    (``stringKept_annotations_identity_proved, ``star9Full_annotations_identity_proved),
    (``star9_closed_iff, ``star9Full_closed_iff)]
  let mut with3 : Nat := 0
  for (o, n) in pairs do
    let a ← ty o; let b ← ty n
    unless same (toFull a) b do throwError "SAME-STATEMENT FAIL {n} is not {o} about the other list"
    if same a b then throwError "SAME-STATEMENT-CONTROL FAIL {o} not replaced passed as {n}"
    let two := b.replace fun e => if e == mkRawNatLit 3 then some (mkRawNatLit 2) else none
    if two != b then
      if same (toFull a) two then throwError "SAME-STATEMENT-CONTROL FAIL {n} with 2 for 3 passed"
      with3 := with3 + 1
    IO.println s!"SAME-STATEMENT ok {n} is {o} about Star9Full"
  if same (toFull (← ty ``star9_model_proved)) (← ty ``star9Full_model_closed_proved) then
    throwError "SAME-STATEMENT-CONTROL FAIL a wrong pair passed"
  unless with3 == 7 do throwError "SAME-STATEMENT-CONTROL FAIL {with3} statements with a 3, expected 7"
  IO.println s!"SAME-STATEMENT-CONTROL ok: {pairs.length} not replaced, {with3} with 2 for 3, a wrong pair: all different"
