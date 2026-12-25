/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptance.ReadFile
import KernelAcceptanceLink.PStar54.Store

/-!
# The chapter ✱54: its universe levels

The pairs of a constant and its level values that the file reaches from level values 0 (`A`, found by proved-core's search, which proves nothing), and for each record, evaluated by Lean's
kernel: the list is closed under what the record uses, every sort met is below 4, and what the record stores is listed at level values 0. A few records at a time, so that it takes
little memory; `KernelAcceptance.Levels.census` puts them together. No Mathlib here.
-/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open KernelAcceptance.Producer in
#level_pairs KernelAcceptanceLink.pstar54_recs into KernelAcceptance.OutPStar54
open KernelAcceptance.Producer in
#check_levels KernelAcceptanceLink.pstar54_recs bound 4 from 0 to 1236 into KernelAcceptance.OutPStar54
open KernelAcceptance.Producer in
#assemble_levels KernelAcceptanceLink.pstar54_recs bound 4 into KernelAcceptance.OutPStar54

namespace KernelAcceptanceLink

open BoundedFragmentLink

/-- **✱54's universe levels stay below 4**, and every constant is listed at level values 0. -/
theorem pstar54_levels : KernelAcceptance.Levels 4 KernelAcceptance.OutPStar54.T (PStar54.decls.map ProvedCore.Rec.decl) :=
  pstar54_recs_eq ▸ KernelAcceptance.OutPStar54.levels

end KernelAcceptanceLink
