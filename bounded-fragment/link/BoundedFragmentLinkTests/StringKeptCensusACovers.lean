/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
Measurement:
every constant the String-kept subject stores has an admissible valuation in the literal `StringKept.A`.
Kernel evaluation only (`decide +kernel`), never `native_decide`; the harness times the module.
-/
import BoundedFragmentLink.StringKept.Decls
import BoundedFragmentLink.StringKept.A
import BoundedFragmentLink.BlockAnns
import ProvedCore.Check
import BoundedFragment.Census

set_option maxHeartbeats 0

namespace BoundedFragmentLinkTests.StringKeptCensusACovers

open BoundedFragmentLink

/-- The String-kept subject's fragment declarations (each declaration accepted). -/
abbrev ds : List Fragment.Decl := StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted

theorem coversA :
    BoundedFragment.censusCovers StringKept.A ds = true := by
  decide +kernel

end BoundedFragmentLinkTests.StringKeptCensusACovers
