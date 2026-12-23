/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptanceLink.StringKeptGood
import KernelAcceptanceLinkTests.CompareGood
import BoundedFragmentLink.FirstSubject.Decls

/-!
# What `stringKept_good` says and rests on

Its statement compared with `Good 3 ZFSet.{3} StringKept.decls` (`CompareGood.lean`), its printed axioms, and
everything it uses (`Closure.lean`): the three standard axioms, and no `ProvedCore.run`, so no program's answer. The names wanted are in
`axioms-required-names.txt`.
-/

#print axioms KernelAcceptanceLink.stringKept_good

open Lean KernelAcceptanceLinkTests in
run_cmd Elab.Command.liftCoreM do
  checkGood ``KernelAcceptanceLink.stringKept_good ``BoundedFragmentLink.StringKept.decls
    ``BoundedFragmentLink.FirstSubject.decls
  for n in [``KernelAcceptanceLink.stringKept_good] do
    checkClosure n
  checkClosureControl
