/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptanceLink.PStar54.Store

/-!
# The chapter ✱54: the records 1017 to 1235

The untrusted producer writes a derivation for each, and Lean's kernel checks it (`KernelAcceptance/RunFile.lean`, `#check_records`). The four parts do not need each other.
-/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open KernelAcceptance.Producer in
#check_records KernelAcceptanceLink.pstar54_recs from 1017 to 1236 into KernelAcceptance.OutPStar54
