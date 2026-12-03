/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
Measurement: the level census at N = 3 holds on the first subject, with the admissible set computed by `censusClosure` (fuel 1000000).
Kernel evaluation only (`decide +kernel`), never `native_decide`; the build script times the module.
-/
import BoundedFragmentLink.FirstSubject.Decls
import ProvedCore.Check
import BoundedFragment.Census

set_option maxHeartbeats 0

namespace BoundedFragmentLinkTests.FirstSubjectCensus3

open BoundedFragmentLink

/-- The first subject's fragment declarations (each declaration accepted). -/
abbrev ds : List Fragment.Decl := FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted

theorem census3 :
    BoundedFragment.levelCensus 3 (BoundedFragment.censusClosure 1000000 ds) ds = true := by
  decide +kernel

end BoundedFragmentLinkTests.FirstSubjectCensus3
