/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-chain. Test
tooling, untrusted. One negative control, for the law `SetLibB.univ_mem_succ`.

MustFail/UnivMemSucc.lean must fail and MustFail/UnivMemSuccTwin.lean must compile; the two files
differ in one line only: the candidate's body, the line after `def cand`. The twin's candidate is a
local copy of the instance's data (the chain `univ` of `instUnivLibB3` at `u = 0`, which is
`Route3.chain3`), and the law's proof below is the instance's own field, so it compiles only when
the candidate is definitionally the instance's. The must-fail file's candidate is the chain whose
stage 2 is stage 1 again (`c 1 ∈ c 1` is false by regularity). That the law is false for it, so that
no proof could pass, is `BoundedChainTests.Controls.UnivMemSucc.wrong_fails`, compiled with the
test library. Run by this project's unpublished build script (full mode) with `lake env lean --json`;
the error must be the one below, inside the marked span (this project's shared
must-fail matcher, not published).

The law is stated once, as `BoundedChainTests.Controls.UnivMemSucc.Law` (this file imports that module), which
`right_holds` and `wrong_fails` there state too (since this project's unpublished build script 0.2.1).
-/
-- EXPECT: Type mismatch
-- EXPECT: SetLibB.univ_mem_succ n hn
-- EXPECT: cand n ∈ cand (n + 1)
-- EXPECT-NOT: deterministic timeout
-- EXPECT-NOT: maximum recursion depth
import BoundedChain.ZF.Instance
import BoundedChainTests.Controls.UnivMemSucc

namespace BoundedChainMustFail.UnivMemSucc

open ZFSet Route3 BoundedChain

/-- The candidate for the chain `univ`. -/
noncomputable def cand : ℕ → ZFSet.{3} :=
  fun n => if n = 2 then chain3.{0} 1 else chain3.{0} n

-- MUST-FAIL-BEGIN
/-- `SetLibB.univ_mem_succ` at the bound 3 for the candidate (membership `∈`). -/
theorem law : BoundedChainTests.Controls.UnivMemSucc.Law cand :=
  fun n hn => @SetLibB.univ_mem_succ 3 ZFSet.{3} instUnivLibB3.{0}.toSetLibB n hn
-- MUST-FAIL-END

end BoundedChainMustFail.UnivMemSucc
