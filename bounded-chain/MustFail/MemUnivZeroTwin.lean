/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-chain. Test
tooling, untrusted. One negative control, for the law `SetLibB.mem_univ_zero`.

MustFail/MemUnivZero.lean must fail and MustFail/MemUnivZeroTwin.lean must compile; the two files
differ in one line only: the candidate's body, the line after `def cand`. The twin's candidate is a
local copy of the instance's data (`univ 0` of `instUnivLibB3` at `u = 0`, which is
`Route3.univ0 = {∅, {pt3}}`), and the law's proof below is the instance's own field, so it compiles
only when the candidate is definitionally the instance's. The must-fail file's candidate is `{∅}`
(it drops `{pt}`). That the law is false for it, so that no proof could pass, is
`BoundedChainTests.Controls.MemUnivZero.wrong_fails`, compiled with the test library. Run by
this project's unpublished build script (full mode) with `lake env lean --json`; the error must be the
one below, inside the marked span (this project's unpublished must-fail matcher).

The law is stated once, as `BoundedChainTests.Controls.MemUnivZero.Law` (this file imports that module), which
`right_holds` and `wrong_fails` there state too (since this project's unpublished build script 0.2.1).
-/
-- EXPECT: Type mismatch
-- EXPECT: SetLibB.mem_univ_zero
-- EXPECT: T ∈ cand ↔
-- EXPECT-NOT: deterministic timeout
-- EXPECT-NOT: maximum recursion depth
import BoundedChain.ZF.Instance
import BoundedChainTests.Controls.MemUnivZero

namespace BoundedChainMustFail.MemUnivZero

open ZFSet Route3 BoundedChain

/-- The candidate for `univ 0`. -/
noncomputable def cand : ZFSet.{3} :=
  {∅, {pt3}}

-- MUST-FAIL-BEGIN
/-- `SetLibB.mem_univ_zero` for the candidate (membership `∈`, the point `pt3`). -/
theorem law : BoundedChainTests.Controls.MemUnivZero.Law cand :=
  fun {T} => @SetLibB.mem_univ_zero 3 ZFSet.{3} instUnivLibB3.{0}.toSetLibB T
-- MUST-FAIL-END

end BoundedChainMustFail.MemUnivZero
