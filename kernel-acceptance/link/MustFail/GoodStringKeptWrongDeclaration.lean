/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link. MUST FAIL.

`stringKept_good` offered to Lean's kernel as a proof of `Good 3 ZFSet.{3}` about the first subject with String kept with one declaration altered: `PM.t2_08`,
its statement unchanged, its proof the wrong one of `StringKeptWrongDeclarationKernel.lean`. The kernel refuses it. The same offer for the list
written out again, unaltered, comes first and is accepted (prints `TWIN accepted`).

What the refusal shows: that the proof is about this very list. The kernel finds two different constants where the lists differ, and would
refuse a harmless change, and a right proof of the altered declaration, in the same way: nothing here says that `Good` is false of the
altered list. The control that says that of an altered list is `altered_not_good` in `KernelAcceptanceLinkTests/GoodStar9Full.lean`.
-/
import KernelAcceptanceLink.StringKeptGood
import KernelAcceptanceLinkTests.CompareGood

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open BoundedFragmentLink.StringKept Fragment Checker.Translate

def dBad : FDecl := .thm { name := "PM.t2_08", lparams := [], type := (.pi (.const "PM.F" []) (.app (.const "PM.Thm" []) e8906)) } (.lam (.const "PM.F" []) (.app (.app (.app (.app (.const "PM.Thm.mp" []) e8910) e8906) (.app e8963 (.app (.const "PM.Thm.taut" []) e8910))) (.app (.const "PM.Thm.taut" []) e8910)))

run_cmd Lean.Elab.Command.liftCoreM do
  KernelAcceptanceLinkTests.offerAltered ``KernelAcceptanceLink.stringKept_good ``decls ``d272 ``d272 `goodSubject_good
  IO.println "TWIN accepted"

run_cmd Lean.Elab.Command.liftCoreM do
  KernelAcceptanceLinkTests.offerAltered ``KernelAcceptanceLink.stringKept_good ``decls ``d272 ``dBad `badSubject_good
  IO.println "BAD accepted"
