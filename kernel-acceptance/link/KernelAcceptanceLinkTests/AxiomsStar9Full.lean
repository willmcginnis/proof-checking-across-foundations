/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptanceLink.Star9Full
import KernelAcceptanceLinkTests.AcceptedAxiomsStar9Full

/-!
# What the headline theorems for ✱9 with ✱9·31 rest on

As `AxiomsStar9.lean`, for the seven headline theorems of `KernelAcceptanceLink/Star9Full.lean` and for
`star9Full_stores_9_31` (`BoundedFragmentLink/Star9FullCensus.lean`). The control is on a general theorem
of the link package that has the acceptance hypothesis (this subject has none of its own): the walk sees `ProvedCore.run`
under it.
-/

#print axioms KernelAcceptanceLink.star9Full_model_proved
#print axioms KernelAcceptanceLink.star9Full_model_closed_proved
#print axioms KernelAcceptanceLink.star9Full_no_proof_of_false_proved
#print axioms KernelAcceptanceLink.star9Full_not_infer_forallProp_proved
#print axioms KernelAcceptanceLink.star9Full_no_theorem_of_false_proved
#print axioms KernelAcceptanceLink.star9Full_no_proof_of_False_constant_proved
#print axioms KernelAcceptanceLink.star9Full_annotations_identity_proved
#print axioms BoundedFragmentLink.star9Full_stores_9_31

open Lean KernelAcceptanceLinkTests in
run_cmd Elab.Command.liftCoreM do
  for n in [``KernelAcceptanceLink.star9Full_model_proved, ``KernelAcceptanceLink.star9Full_model_closed_proved,
      ``KernelAcceptanceLink.star9Full_no_proof_of_false_proved,
      ``KernelAcceptanceLink.star9Full_not_infer_forallProp_proved,
      ``KernelAcceptanceLink.star9Full_no_theorem_of_false_proved,
      ``KernelAcceptanceLink.star9Full_no_proof_of_False_constant_proved,
      ``KernelAcceptanceLink.star9Full_annotations_identity_proved, ``BoundedFragmentLink.star9Full_stores_9_31] do
    checkClosure n
  unless (closure (← getEnv) [``BoundedFragmentLink.run_model_bounded]).contains ``ProvedCore.run do
    throwError "CLOSURE-CONTROL FAIL: ProvedCore.run not seen under run_model_bounded"
  IO.println "CLOSURE-CONTROL ok: ProvedCore.run is seen under the link package's run_model_bounded"
