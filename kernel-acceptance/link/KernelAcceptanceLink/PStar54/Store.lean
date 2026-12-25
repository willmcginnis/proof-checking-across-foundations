/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptance.RunFile
import BoundedFragmentLink.PStar54.Decls

/-!
# The chapter ✱54 of the Principia formalization: its constants, stored

`BoundedFragmentLink.PStar54.decls` (1,236 records, 1,368 constants) is the closure of the 32 propositions of ✱54 in release 11.0.0 of the Principia formalization
(commit 8d0f35b), as our reader reads that part of the export. Here the environment after each record is written out, with the look-ups in it, and what proved-core's
theorems on numbers ask of it (`KernelAcceptance/RunFile.lean`). Nothing here says that a record is right; that is `Part1` to `Part4`.
-/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace KernelAcceptanceLink
#records_of BoundedFragmentLink.PStar54.decls into pstar54_recs
end KernelAcceptanceLink

open KernelAcceptance.Producer in
#store_file KernelAcceptanceLink.pstar54_recs into KernelAcceptance.OutPStar54
