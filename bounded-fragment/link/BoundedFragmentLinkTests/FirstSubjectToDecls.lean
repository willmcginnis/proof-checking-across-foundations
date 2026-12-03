/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
Measurement: the kernel evaluates proved-core's `toDecls` (at
`.accepted`) over the generated first subject, `specOfE` of the six inductive blocks included.
Kernel evaluation only (`decide +kernel`), never `native_decide`; the build script times the module.
-/
import BoundedFragmentLink.FirstSubject.Decls
import ProvedCore.Check

set_option maxHeartbeats 0

namespace BoundedFragmentLinkTests.FirstSubjectToDecls

open BoundedFragmentLink

/-- Every declaration of the first subject, accepted, stands for exactly one fragment declaration:
a definition or a theorem itself, a block its `Decl.ind` (so `specOfE` succeeds on all six). -/
theorem toDecls_length :
    (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted).length = 378 := by
  decide +kernel

end BoundedFragmentLinkTests.FirstSubjectToDecls
