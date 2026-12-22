/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptanceLink.FirstSubject
import KernelAcceptanceLinkTests.AcceptedAxioms

/-!
# What the general and the headline theorems rest on

Printed axioms, and the closure check of `Closure.lean` on each headline theorem. Control: the
old `firstSubject_model` does use `ProvedCore.run` (in its hypothesis), and the check sees it.
-/

#print axioms KernelAcceptanceLink.checked_model_bounded_of
#print axioms KernelAcceptanceLink.checked_model_bounded
#print axioms KernelAcceptanceLink.checked_no_proof_of_false_bounded
#print axioms KernelAcceptanceLink.checked_no_proof_of_False_constant_bounded
#print axioms KernelAcceptanceLink.firstSubject_model_proved
#print axioms KernelAcceptanceLink.firstSubject_model_closed_proved
#print axioms KernelAcceptanceLink.firstSubject_blocks_faithful_exact_proved
#print axioms KernelAcceptanceLink.firstSubject_no_proof_of_false_proved
#print axioms KernelAcceptanceLink.firstSubject_not_infer_forallProp_proved
#print axioms KernelAcceptanceLink.firstSubject_no_theorem_of_false_proved

open Lean KernelAcceptanceLinkTests in
run_cmd Elab.Command.liftCoreM do
  for n in [``KernelAcceptanceLink.firstSubject_model_proved, ``KernelAcceptanceLink.firstSubject_model_closed_proved,
      ``KernelAcceptanceLink.firstSubject_blocks_faithful_exact_proved, ``KernelAcceptanceLink.firstSubject_no_proof_of_false_proved,
      ``KernelAcceptanceLink.firstSubject_not_infer_forallProp_proved,
      ``KernelAcceptanceLink.firstSubject_no_theorem_of_false_proved] do
    checkClosure n
  unless (closure (← getEnv) [``BoundedFragmentLink.firstSubject_model]).contains ``ProvedCore.run do
    throwError "CLOSURE-CONTROL FAIL: ProvedCore.run not seen under firstSubject_model"
  IO.println "CLOSURE-CONTROL ok: ProvedCore.run is seen under the old firstSubject_model"
