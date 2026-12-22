/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptanceLink.StringKept
import KernelAcceptanceLinkTests.AcceptedAxiomsStringKept

/-!
# What the String-kept headline theorems rest on

As `Axioms.lean`, for the seven theorems of `KernelAcceptanceLink/StringKept.lean`, with the same control. And a
control for the annotation check: on the block `HPow` alone, with `outParam` not stored before it, it says no.
-/

#print axioms KernelAcceptanceLink.stringKept_model_proved
#print axioms KernelAcceptanceLink.stringKept_annotations_identity_proved
#print axioms KernelAcceptanceLink.stringKept_model_closed_proved
#print axioms KernelAcceptanceLink.stringKept_no_proof_of_false_proved
#print axioms KernelAcceptanceLink.stringKept_not_infer_forallProp_proved
#print axioms KernelAcceptanceLink.stringKept_no_theorem_of_false_proved
#print axioms KernelAcceptanceLink.stringKept_no_proof_of_False_constant_proved

-- `d9` is `outParam`, `d10` the block `HPow`, which consumes it
example : KernelAcceptanceLink.annotationsIdentB Fragment.Env.empty
    [BoundedFragmentLink.StringKept.d10] = false := by decide +kernel
example : KernelAcceptanceLink.annotationsIdentB Fragment.Env.empty
    [BoundedFragmentLink.StringKept.d9, BoundedFragmentLink.StringKept.d10] = true := by decide +kernel

open Lean KernelAcceptanceLinkTests in
run_cmd Elab.Command.liftCoreM do
  for n in [``KernelAcceptanceLink.stringKept_model_proved,
      ``KernelAcceptanceLink.stringKept_annotations_identity_proved,
      ``KernelAcceptanceLink.stringKept_model_closed_proved,
      ``KernelAcceptanceLink.stringKept_no_proof_of_false_proved,
      ``KernelAcceptanceLink.stringKept_not_infer_forallProp_proved,
      ``KernelAcceptanceLink.stringKept_no_theorem_of_false_proved,
      ``KernelAcceptanceLink.stringKept_no_proof_of_False_constant_proved] do
    checkClosure n
  unless (closure (← getEnv) [``BoundedFragmentLink.stringKept_model]).contains ``ProvedCore.run do
    throwError "CLOSURE-CONTROL FAIL: ProvedCore.run not seen under stringKept_model"
  IO.println "CLOSURE-CONTROL ok: ProvedCore.run is seen under the old stringKept_model"
