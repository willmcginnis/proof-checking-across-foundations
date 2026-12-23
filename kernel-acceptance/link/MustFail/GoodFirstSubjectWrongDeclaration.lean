/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link. MUST FAIL.

`firstSubject_good` offered to Lean's kernel as a proof of `Good 3 ZFSet.{3}` about the first subject with one declaration altered: `PM.t2_08`,
its statement unchanged, its proof the wrong one of `WrongDeclarationKernel.lean`. The kernel refuses it. The same offer for the list
written out again, unaltered, comes first and is accepted (prints `TWIN accepted`).

What the refusal shows: that the proof is about this very list. The kernel finds two different constants where the lists differ, and would
refuse a harmless change, and a right proof of the altered declaration, in the same way: nothing here says that `Good` is false of the
altered list. The control that says that of an altered list is `altered_not_good` in `KernelAcceptanceLinkTests/GoodStar9Full.lean`.
-/
import KernelAcceptanceLink.FirstSubjectGood
import KernelAcceptanceLinkTests.CompareGood

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open BoundedFragmentLink.FirstSubject Fragment Checker.Translate

def dBad : FDecl := .thm { name := "PM.t2_08", lparams := [], type := (.pi (.const "PM.F" []) (.app (.const "PM.Thm" []) e589)) } (.lam (.const "PM.F" []) (.app (.app (.app (.app (.const "PM.Thm.mp" []) e593) e589) (.app e646 (.app (.const "PM.Thm.taut" []) e593))) (.app (.const "PM.Thm.taut" []) e593)))

run_cmd Lean.Elab.Command.liftCoreM do
  KernelAcceptanceLinkTests.offerAltered ``KernelAcceptanceLink.firstSubject_good ``decls ``d19 ``d19 `goodSubject_good
  IO.println "TWIN accepted"

run_cmd Lean.Elab.Command.liftCoreM do
  KernelAcceptanceLinkTests.offerAltered ``KernelAcceptanceLink.firstSubject_good ``decls ``d19 ``dBad `badSubject_good
  IO.println "BAD accepted"
