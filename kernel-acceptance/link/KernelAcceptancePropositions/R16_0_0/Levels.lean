/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link. Written by a program of this project (not published): do not edit.
-/
import KernelAcceptancePropositions.R16_0_0.Levels01
import KernelAcceptancePropositions.R16_0_0.Levels02
import KernelAcceptancePropositions.R16_0_0.Levels03
import KernelAcceptancePropositions.R16_0_0.Levels04
import KernelAcceptancePropositions.R16_0_0.Levels05
import KernelAcceptancePropositions.R16_0_0.Levels06
import KernelAcceptancePropositions.R16_0_0.Levels07
import KernelAcceptancePropositions.R16_0_0.Levels08
import KernelAcceptancePropositions.R16_0_0.Levels09
import KernelAcceptancePropositions.R16_0_0.Levels10
import KernelAcceptancePropositions.R16_0_0.Levels11
import KernelAcceptancePropositions.R16_0_0.Levels12
import KernelAcceptancePropositions.R16_0_0.Levels13

/-!
# The file's universe levels stay below 4
-/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open KernelAcceptance.Producer in
#assemble_levels KernelAcceptancePropositions.R16_0_0.File.recs bound 4 into KernelAcceptancePropositions.R16_0_0.File
