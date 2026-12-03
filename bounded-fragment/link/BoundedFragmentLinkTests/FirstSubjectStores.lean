/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
Measurement: the kernel evaluates the constants the first subject's
fragment declarations store (`Fragment.storesAll`, the list `constantsOf` reads): 372 definitions
and theorems and the 27 members of the six blocks. Kernel evaluation only (`decide +kernel`), never
`native_decide`; the build script times the module.
-/
import BoundedFragmentLink.FirstSubject.Decls
import ProvedCore.EndToEnd

set_option maxHeartbeats 0

namespace BoundedFragmentLinkTests.FirstSubjectStores

open BoundedFragmentLink

attribute [local instance] ProvedCore.classicalOracle

/-- The first subject's fragment declarations store 399 constants. -/
theorem stores_length :
    (Fragment.storesAll (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted)).length =
      399 := by
  decide +kernel

end BoundedFragmentLinkTests.FirstSubjectStores
