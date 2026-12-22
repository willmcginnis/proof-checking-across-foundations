/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptanceLink.Star9
import KernelAcceptanceLinkTests.AcceptedAxiomsStar9

/-!
# What the ✱9 headline theorems rest on

As `Axioms.lean`, for the six theorems of `KernelAcceptanceLink/Star9.lean`, with the same control.
-/

#print axioms KernelAcceptanceLink.star9_model_proved
#print axioms KernelAcceptanceLink.star9_model_closed_proved
#print axioms KernelAcceptanceLink.star9_no_proof_of_false_proved
#print axioms KernelAcceptanceLink.star9_not_infer_forallProp_proved
#print axioms KernelAcceptanceLink.star9_no_theorem_of_false_proved
#print axioms KernelAcceptanceLink.star9_no_proof_of_False_constant_proved

open Lean KernelAcceptanceLinkTests in
run_cmd Elab.Command.liftCoreM do
  for n in [``KernelAcceptanceLink.star9_model_proved, ``KernelAcceptanceLink.star9_model_closed_proved,
      ``KernelAcceptanceLink.star9_no_proof_of_false_proved,
      ``KernelAcceptanceLink.star9_not_infer_forallProp_proved,
      ``KernelAcceptanceLink.star9_no_theorem_of_false_proved,
      ``KernelAcceptanceLink.star9_no_proof_of_False_constant_proved] do
    checkClosure n
  unless (closure (← getEnv) [``BoundedFragmentLink.star9_model]).contains ``ProvedCore.run do
    throwError "CLOSURE-CONTROL FAIL: ProvedCore.run not seen under star9_model"
  IO.println "CLOSURE-CONTROL ok: ProvedCore.run is seen under the old star9_model"
