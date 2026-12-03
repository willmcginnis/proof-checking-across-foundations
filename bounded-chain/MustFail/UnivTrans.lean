/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-chain. Test
tooling, untrusted. One negative control, for the law `UnivLibB.univ_trans`.

MustFail/UnivTrans.lean must fail and MustFail/UnivTransTwin.lean must compile; the two files differ
in one line only: the candidate's body, the line after `def cand`. The twin's candidate is a local
copy of the instance's data (the chain `univ` of `instUnivLibB3` at `u = 0`, which is
`Route3.chain3`), and the law's proof below is the instance's own field, so it compiles only when
the candidate is definitionally the instance's. The must-fail file's candidate is the chain with
stage 1 replaced by `{univ0}` (not transitive: `∅ ∈ univ0 ∈ {univ0}`, `∅ ∉ {univ0}`). That the law
is false for it, so that no proof could pass, is `BoundedChainTests.Controls.UnivTrans.wrong_fails`,
compiled with the test library. Run by this project's unpublished build script (full mode) with
`lake env lean --json`; the error must be the one below, inside the marked span (this project's shared
must-fail matcher, not published).

The law is stated once, as `BoundedChainTests.Controls.UnivTrans.Law` (this file imports that module), which
`right_holds` and `wrong_fails` there state too (since this project's unpublished build script 0.2.1).
-/
-- EXPECT: Application type mismatch
-- EXPECT: A ∈ cand n
-- EXPECT: UnivLibB.univ_trans h0 hn hA
-- EXPECT-NOT: deterministic timeout
-- EXPECT-NOT: maximum recursion depth
import BoundedChain.ZF.Instance
import BoundedChainTests.Controls.UnivTrans

namespace BoundedChainMustFail.UnivTrans

open ZFSet Route3 BoundedChain

/-- The candidate for the chain `univ`. -/
noncomputable def cand : ℕ → ZFSet.{3} :=
  fun n => if n = 1 then {univ0} else chain3.{0} n

-- MUST-FAIL-BEGIN
/-- `UnivLibB.univ_trans` at the bound 3 for the candidate (membership `∈`). -/
theorem law : BoundedChainTests.Controls.UnivTrans.Law cand :=
  fun {n A x} h0 hn hA hx => @UnivLibB.univ_trans 3 ZFSet.{3} instUnivLibB3.{0} n A x h0 hn hA hx
-- MUST-FAIL-END

end BoundedChainMustFail.UnivTrans
