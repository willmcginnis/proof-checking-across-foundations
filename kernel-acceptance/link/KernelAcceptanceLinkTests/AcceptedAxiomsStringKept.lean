/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptanceLinkTests.Closure
import KernelAcceptanceLink.StringKeptAccepted

/-!
What the String-kept subject's two facts (`…_checks` and `…_blocks`) rest on:
printed axioms, then `Closure.lean`'s checks and their control. No Mathlib.
-/

#print axioms KernelAcceptanceLink.stringKept_checks
#print axioms KernelAcceptanceLink.stringKept_blocks

open KernelAcceptanceLinkTests in
run_cmd Lean.Elab.Command.liftCoreM do
  checkClosure ``KernelAcceptanceLink.stringKept_checks
  checkClosure ``KernelAcceptanceLink.stringKept_blocks
  checkClosureControl
  checkModule `KernelAcceptanceLink.StringKeptAccepted
