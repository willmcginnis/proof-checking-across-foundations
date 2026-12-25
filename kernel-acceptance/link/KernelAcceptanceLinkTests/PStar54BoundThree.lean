/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptance.ReadFile
import KernelAcceptanceLink.PStar54.Store
import KernelAcceptanceLinkTests.Altered

/-!
# The bound 3 is refused for ✱54

The level check of ✱54 (`KernelAcceptanceLink/PStar54/Levels.lean`) at the bound 3 in place of 4: Lean's kernel refuses it, at the 25 records from record 650. So the bound 4 of
`pstar54_good` is not chosen larger than this way of checking needs. That no other list of level values would pass at 3 is not shown.
-/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open KernelAcceptance.Producer in
#level_pairs KernelAcceptanceLink.pstar54_recs into BoundThree

#refused_by_kernel "(kernel) declaration type mismatch, 'BoundThree.level650' has type" in
open KernelAcceptance.Producer in
#check_levels KernelAcceptanceLink.pstar54_recs bound 3 from 0 to 1236 into BoundThree

-- the same records at the bound 4 are not refused, and the control says so
#control_fails "REFUSAL FAIL: 0 errors" in
#refused_by_kernel "(kernel) declaration type mismatch, 'BoundThree.level650' has type" in
open KernelAcceptance.Producer in
#check_levels KernelAcceptanceLink.pstar54_recs bound 4 from 650 to 675 into BoundThree
