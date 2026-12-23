/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link. MUST FAIL.

`star9Full_good` offered to Lean's kernel as a proof of `Good 3 ZFSet.{3}` about ✱9 with ✱9·31 with one declaration altered: `PM.t2_07`,
its statement unchanged, its proof the wrong one of `Star9FullWrongDeclarationKernel.lean`. The kernel refuses it. The same offer for the list
written out again, unaltered, comes first and is accepted (prints `TWIN accepted`).

What the refusal shows: that the proof is about this very list. The kernel finds two different constants where the lists differ, and would
refuse a harmless change, and a right proof of the altered declaration, in the same way: nothing here says that `Good` is false of the
altered list. The control that says that of an altered list is `altered_not_good` in `KernelAcceptanceLinkTests/GoodStar9Full.lean`.
-/
import KernelAcceptanceLink.Star9FullGood
import KernelAcceptanceLinkTests.CompareGood

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open BoundedFragmentLink.Star9Full Fragment Checker.Translate

def dBad : FDecl := .thm { name := "PM.t2_07", lparams := [], type := (.pi (.const "PM.F" []) (.app (.const "PM.Thm" []) (.app (.const "PM.s2_07" []) (.bvar 0)))) } (.lam (.const "PM.F" []) (.app e6842 (.app (.const "PM.F.neg" []) (.bvar 0))))

run_cmd Lean.Elab.Command.liftCoreM do
  KernelAcceptanceLinkTests.offerAltered ``KernelAcceptanceLink.star9Full_good ``decls ``d189 ``d189 `goodSubject_good
  IO.println "TWIN accepted"

run_cmd Lean.Elab.Command.liftCoreM do
  KernelAcceptanceLinkTests.offerAltered ``KernelAcceptanceLink.star9Full_good ``decls ``d189 ``dBad `badSubject_good
  IO.println "BAD accepted"
