/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
Measurement: the kernel evaluates the length of the generated first
subject. Kernel evaluation only (`decide +kernel`), never `native_decide`; the build script times
the module.
-/
import BoundedFragmentLink.FirstSubject.Decls

set_option maxHeartbeats 0

namespace BoundedFragmentLinkTests.FirstSubjectLength

open BoundedFragmentLink

/-- The reader's 378 declarations of the first subject: 177 definitions, 195 theorems, 6 inductive
blocks (27 members). -/
theorem decls_length : FirstSubject.decls.length = 378 := by decide +kernel

end BoundedFragmentLinkTests.FirstSubjectLength
