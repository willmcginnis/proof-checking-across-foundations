/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
Measurement: control: the level census at N = 2 fails on the first subject (a sort at level 2 is reached).
Kernel evaluation only (`decide +kernel`), never `native_decide`; the build script times the module.
-/
import BoundedFragmentLink.FirstSubject.Decls
import ProvedCore.Check
import BoundedFragment.Census

set_option maxHeartbeats 0

namespace BoundedFragmentLinkTests.FirstSubjectCensus2

open BoundedFragmentLink

/-- The first subject's fragment declarations (each declaration accepted). -/
abbrev ds : List Fragment.Decl := FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted

theorem census2 :
    BoundedFragment.levelCensus 2 (BoundedFragment.censusClosure 1000000 ds) ds = false := by
  decide +kernel

end BoundedFragmentLinkTests.FirstSubjectCensus2
