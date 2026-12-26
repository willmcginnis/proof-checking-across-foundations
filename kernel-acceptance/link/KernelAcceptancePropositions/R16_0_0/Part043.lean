/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link. Written by a program of this project (not published): do not edit.
-/
import KernelAcceptancePropositions.R16_0_0.Store

/-!
# The records 4003 to 4076

The untrusted producer writes a derivation for each, and Lean's kernel checks it (`#check_records`). No part needs another.
-/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open KernelAcceptance.Producer in
#check_records KernelAcceptancePropositions.R16_0_0.File.recs from 4003 to 4077 into KernelAcceptancePropositions.R16_0_0.File
