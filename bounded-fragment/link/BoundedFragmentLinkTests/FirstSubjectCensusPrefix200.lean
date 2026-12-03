/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
Measurement: scaling: the level census at N = 3 on the first 200 fragment declarations of the first subject (a prefix is closed: file order), with the admissible set computed by `censusClosure` (fuel 1000000).
Kernel evaluation only (`decide +kernel`), never `native_decide`; the build script times the module.
-/
import BoundedFragmentLink.FirstSubject.Decls
import ProvedCore.Check
import BoundedFragment.Census

set_option maxHeartbeats 0

namespace BoundedFragmentLinkTests.FirstSubjectCensusPrefix200

open BoundedFragmentLink

/-- The first 200 fragment declarations of the first subject (each declaration accepted). -/
abbrev ds : List Fragment.Decl := (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted).take 200

theorem census3_prefix200 :
    BoundedFragment.levelCensus 3 (BoundedFragment.censusClosure 1000000 ds) ds = true := by
  decide +kernel

end BoundedFragmentLinkTests.FirstSubjectCensusPrefix200
