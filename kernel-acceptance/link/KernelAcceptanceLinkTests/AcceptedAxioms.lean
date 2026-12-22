/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptanceLinkTests.Closure
import KernelAcceptanceLink.FirstSubjectAccepted

/-!
What the first subject's two facts (`…_checks` and `…_blocks`) rest on:
printed axioms, then `Closure.lean`'s checks and their control. No Mathlib.
-/

#print axioms KernelAcceptanceLink.firstSubject_checks
#print axioms KernelAcceptanceLink.firstSubject_blocks

open KernelAcceptanceLinkTests in
run_cmd Lean.Elab.Command.liftCoreM do
  checkClosure ``KernelAcceptanceLink.firstSubject_checks
  checkClosure ``KernelAcceptanceLink.firstSubject_blocks
  checkClosureControl
  checkModule `KernelAcceptanceLink.FirstSubjectAccepted
