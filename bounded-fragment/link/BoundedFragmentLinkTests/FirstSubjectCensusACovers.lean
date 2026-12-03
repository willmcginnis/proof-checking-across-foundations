/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
Measurement: every constant the first subject stores has an admissible valuation in the literal `FirstSubject.A`.
Kernel evaluation only (`decide +kernel`), never `native_decide`; the build script times the module.
-/
import BoundedFragmentLink.FirstSubject.Decls
import BoundedFragmentLink.FirstSubject.A
import ProvedCore.Check
import BoundedFragment.Census

set_option maxHeartbeats 0

namespace BoundedFragmentLinkTests.FirstSubjectCensusACovers

open BoundedFragmentLink

/-- The first subject's fragment declarations (each declaration accepted). -/
abbrev ds : List Fragment.Decl := FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted

theorem coversA :
    BoundedFragment.censusCovers FirstSubject.A ds = true := by
  decide +kernel

end BoundedFragmentLinkTests.FirstSubjectCensusACovers
