/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptanceLink.PStar54.Part1
import KernelAcceptanceLink.PStar54.Part2
import KernelAcceptanceLink.PStar54.Part3
import KernelAcceptanceLink.PStar54.Part4

/-!
# The chapter ✱54 of the Principia formalization is accepted, by proof

`ProvedCore.FileOk false Env.empty`, record after record, is what `checkFileA` finds of the records of a file it says yes to (`checkFileA_yes`). Here it is put together
from the facts of `Part1` to `Part4`, each checked by Lean's kernel. No Mathlib here.
-/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open KernelAcceptance.Producer in
#assemble_file KernelAcceptanceLink.pstar54_recs into KernelAcceptance.OutPStar54

namespace KernelAcceptanceLink

open BoundedFragmentLink

/-- **✱54 with all it uses is accepted record after record.** -/
theorem pstar54_fileOk : ProvedCore.FileOk false Fragment.Env.empty (PStar54.decls.map ProvedCore.Rec.decl) :=
  pstar54_recs_eq ▸ KernelAcceptance.OutPStar54.fileOk0

end KernelAcceptanceLink
