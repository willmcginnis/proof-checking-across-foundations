/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptanceLink.FirstSubjectGood
import KernelAcceptanceLinkTests.CompareGood
import BoundedFragmentLink.Star9.Decls

/-!
# What `firstSubject_good` says and rests on

Its statement compared with `Good 3 ZFSet.{3} FirstSubject.decls` (`CompareGood.lean`), its printed axioms, and
everything it uses (`Closure.lean`): the three standard axioms, and no `ProvedCore.run`, so no program's answer. The names wanted are in
`axioms-required-names.txt`.
-/

#print axioms KernelAcceptanceLink.firstSubject_good

open Lean KernelAcceptanceLinkTests in
run_cmd Elab.Command.liftCoreM do
  checkGood ``KernelAcceptanceLink.firstSubject_good ``BoundedFragmentLink.FirstSubject.decls ``BoundedFragmentLink.Star9.decls
  for n in [``KernelAcceptanceLink.firstSubject_good] do
    checkClosure n
  checkClosureControl
