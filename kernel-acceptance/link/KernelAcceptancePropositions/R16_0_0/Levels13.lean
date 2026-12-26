/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link. Written by a program of this project (not published): do not edit.
-/
import KernelAcceptancePropositions.R16_0_0.Pairs

/-!
# The level check of the records 6125 to 6645
-/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open KernelAcceptance.Producer in
#check_levels KernelAcceptancePropositions.R16_0_0.File.recs bound 4 from 6125 to 6646 into KernelAcceptancePropositions.R16_0_0.File
