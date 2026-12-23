/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptanceLink.Star9Good
import KernelAcceptanceLinkTests.CompareGood
import BoundedFragmentLink.Star9Full.Decls

/-!
# What `star9_good` says and rests on

Its statement compared with `Good 3 ZFSet.{3} Star9.decls` (`CompareGood.lean`), its printed axioms, and
everything it uses (`Closure.lean`): the three standard axioms, and no `ProvedCore.run`, so no program's answer. The names wanted are in
`axioms-required-names.txt`.
-/

#print axioms KernelAcceptanceLink.star9_good

open Lean KernelAcceptanceLinkTests in
run_cmd Elab.Command.liftCoreM do
  checkGood ``KernelAcceptanceLink.star9_good ``BoundedFragmentLink.Star9.decls ``BoundedFragmentLink.Star9Full.decls
  for n in [``KernelAcceptanceLink.star9_good] do
    checkClosure n
  checkClosureControl
