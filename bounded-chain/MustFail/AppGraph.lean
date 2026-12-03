/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-chain. Test
tooling, untrusted. One negative control, for the law `SetLibB.app_graph`.

MustFail/AppGraph.lean must fail and MustFail/AppGraphTwin.lean must compile; the two files differ
in one line only: the candidate's body, the line after `def cand`. The twin's candidate is a local
copy of the instance's data (`app` of `instUnivLibB3` at `u = 0`, which is `Route3.appS`: the `y`
with `(a, y) ∈ f`, chosen, else the point), and the law's proof below is the instance's own field,
so it compiles only when the candidate is definitionally the instance's. The must-fail file's
candidate reads the pair the wrong way round (`(y, a) ∈ f`). That the law is false for it, so that
no proof could pass, is `BoundedChainTests.Controls.AppGraph.wrong_fails`, compiled with the test
library. Run by this project's unpublished build script (full mode) with `lake env lean --json`; the
error must be the one below, inside the marked span (this project's shared
must-fail matcher, not published).

The law is stated once, as `BoundedChainTests.Controls.AppGraph.Law` (this file imports that module), which
`right_holds` and `wrong_fails` there state too (since this project's unpublished build script 0.2.1).
-/
-- EXPECT: Type mismatch
-- EXPECT: SetLibB.app_graph ha
-- EXPECT: cand (graphS F A) a = F a
-- EXPECT-NOT: deterministic timeout
-- EXPECT-NOT: maximum recursion depth
import BoundedChain.ZF.Instance
import BoundedChainTests.Controls.AppGraph

namespace BoundedChainMustFail.AppGraph

open ZFSet Route3 BoundedChain

open Classical in
/-- The candidate for `app`. -/
noncomputable def cand (f a : ZFSet.{3}) : ZFSet.{3} :=
  if h : ∃ y, ZFSet.pair y a ∈ f then Classical.choose h else pt3

-- MUST-FAIL-BEGIN
/-- `SetLibB.app_graph` for the candidate (graphs `graphS`). -/
theorem law : BoundedChainTests.Controls.AppGraph.Law cand :=
  fun F A a ha => @SetLibB.app_graph 3 ZFSet.{3} instUnivLibB3.{0}.toSetLibB F A a ha
-- MUST-FAIL-END

end BoundedChainMustFail.AppGraph
