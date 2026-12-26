/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link. Written by a program of this project (not published): do not edit.
-/
import KernelAcceptance.ReadFile
import KernelAcceptancePropositions.R16_0_0.Store

/-!
# The pairs of a constant and its level values that the file reaches from level values 0

Found by proved-core's search, which proves nothing.
-/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open KernelAcceptance.Producer in
#level_pairs KernelAcceptancePropositions.R16_0_0.File.recs into KernelAcceptancePropositions.R16_0_0.File
