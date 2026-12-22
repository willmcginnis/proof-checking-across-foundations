/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptanceLinkTests.Closure
import KernelAcceptanceLink.Star9FullAccepted

/-!
What the two facts (`…_checks` and `…_blocks`) of ✱9 with ✱9·31 rest on:
printed axioms, then `Closure.lean`'s checks and their control. No Mathlib.
-/

#print axioms KernelAcceptanceLink.star9Full_checks
#print axioms KernelAcceptanceLink.star9Full_blocks

open KernelAcceptanceLinkTests in
run_cmd Lean.Elab.Command.liftCoreM do
  checkClosure ``KernelAcceptanceLink.star9Full_checks
  checkClosure ``KernelAcceptanceLink.star9Full_blocks
  checkClosureControl
  checkModule `KernelAcceptanceLink.Star9FullAccepted
