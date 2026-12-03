/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-chain. Test
tooling, untrusted. One negative control, for the law `UnivLibB.nat_inj`.

MustFail/NatInj.lean must fail and MustFail/NatInjTwin.lean must compile; the two files differ in
one line only: the candidate's body, the line after `def cand`. The twin's candidate is a local copy
of the instance's data (`nat` of `instUnivLibB3` at `u = 0`, which is `Route3.vnat`, the von Neumann
numerals), and the law's proof below is the instance's own field, so it compiles only when the
candidate is definitionally the instance's. The must-fail file's candidate is `fun _ => ∅` (every
numeral the empty set). That the law is false for it, so that no proof could pass, is
`BoundedChainTests.Controls.NatInj.wrong_fails`, compiled with the test library. Run by
this project's unpublished build script (full mode) with `lake env lean --json`; the error must be the
one below, inside the marked span (this project's unpublished must-fail matcher).

The law is stated once, as `BoundedChainTests.Controls.NatInj.Law` (this file imports that module), which
`right_holds` and `wrong_fails` there state too (since this project's unpublished build script 0.2.1).
-/
-- EXPECT: Application type mismatch
-- EXPECT: cand k = cand l
-- EXPECT: UnivLibB.nat_inj h
-- EXPECT-NOT: deterministic timeout
-- EXPECT-NOT: maximum recursion depth
import BoundedChain.ZF.Instance
import BoundedChainTests.Controls.NatInj

namespace BoundedChainMustFail.NatInj

open ZFSet Route3 BoundedChain

/-- The candidate for `nat`. -/
noncomputable def cand : ℕ → ZFSet.{3} :=
  fun k => vnat.{3} k

-- MUST-FAIL-BEGIN
/-- `UnivLibB.nat_inj` for the candidate. -/
theorem law : BoundedChainTests.Controls.NatInj.Law cand :=
  fun {k l} h => @UnivLibB.nat_inj 3 ZFSet.{3} instUnivLibB3.{0} k l h
-- MUST-FAIL-END

end BoundedChainMustFail.NatInj
