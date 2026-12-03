/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-chain. Test
tooling, untrusted. One negative control, for the law `SetLibB.graph_ne_pt`.

MustFail/GraphNePt.lean must fail and MustFail/GraphNePtTwin.lean must compile; the two files
differ in one line only: the candidate's body, the line after `def cand`. The twin's candidate is a
local copy of the instance's data (the point `pt` of `instUnivLibB3` at `u = 0`, which is
`Route3.pt3 = {{∅}}`), and the law's proof below is the instance's own field, so it compiles only
when the candidate is definitionally the instance's. The must-fail file's candidate is `∅` (the
graph on `∅` is `∅`). That the law is false for it, so that no proof could pass, is
`BoundedChainTests.Controls.GraphNePt.wrong_fails`, compiled with the test library. Run by
this project's unpublished build script (full mode) with `lake env lean --json`; the error must be the
one below, inside the marked span (this project's unpublished must-fail matcher).

The law is stated once, as `BoundedChainTests.Controls.GraphNePt.Law` (this file imports that module), which
`right_holds` and `wrong_fails` there state too (since this project's unpublished build script 0.2.1).
-/
-- EXPECT: Type mismatch
-- EXPECT: SetLibB.graph_ne_pt
-- EXPECT: graphS F A ≠ cand
-- EXPECT-NOT: deterministic timeout
-- EXPECT-NOT: maximum recursion depth
import BoundedChain.ZF.Instance
import BoundedChainTests.Controls.GraphNePt

namespace BoundedChainMustFail.GraphNePt

open ZFSet Route3 BoundedChain

/-- The candidate for the point `pt`. -/
noncomputable def cand : ZFSet.{3} :=
  {{∅}}

-- MUST-FAIL-BEGIN
/-- `SetLibB.graph_ne_pt` for the candidate (graphs `graphS`). -/
theorem law : BoundedChainTests.Controls.GraphNePt.Law cand :=
  fun F A => @SetLibB.graph_ne_pt 3 ZFSet.{3} instUnivLibB3.{0}.toSetLibB F A
-- MUST-FAIL-END

end BoundedChainMustFail.GraphNePt
