/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
Measurement: the level census at N = 3 holds on the first subject with the admissible set given as the generated literal `FirstSubject.A` (no closure computed in the kernel).
Kernel evaluation only (`decide +kernel`), never `native_decide`; the build script times the module.
-/
import BoundedFragmentLink.FirstSubject.Decls
import BoundedFragmentLink.FirstSubject.A
import ProvedCore.Check
import BoundedFragment.Census

set_option maxHeartbeats 0

namespace BoundedFragmentLinkTests.FirstSubjectCensusA3

open BoundedFragmentLink

/-- The first subject's fragment declarations (each declaration accepted). -/
abbrev ds : List Fragment.Decl := FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted

theorem censusA3 :
    BoundedFragment.levelCensus 3 FirstSubject.A ds = true := by
  decide +kernel

end BoundedFragmentLinkTests.FirstSubjectCensusA3
