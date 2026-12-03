/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-chain. Test
tooling, untrusted. One negative control, for the law `SetLibB.graph_dom_unique`.

MustFail/GraphDomUnique.lean must fail and MustFail/GraphDomUniqueTwin.lean must compile; the two
files differ in one line only: the candidate's body, the line after `def cand`. The twin's
candidate is a local copy of the instance's data (`graph` of `instUnivLibB3` at `u = 0`, which is
`Route3.graphS`, the set of the Kuratowski pairs `(a, F a)`), and the law's proof below is the
instance's own field, so it compiles only when the candidate is definitionally the instance's. The
must-fail file's candidate is the set of the values `F a` only (`ZFSet.range`). That the law is
false for it, so that no proof could pass, is `BoundedChainTests.Controls.GraphDomUnique.wrong_fails`,
compiled with the test library. Run by this project's unpublished build script (full mode) with
`lake env lean --json`; the error must be the one below, inside the marked span (this project's shared
must-fail matcher, not published).

The law is stated once, as `BoundedChainTests.Controls.GraphDomUnique.Law` (this file imports that module), which
`right_holds` and `wrong_fails` there state too (since this project's unpublished build script 0.2.1).
-/
-- EXPECT: Application type mismatch
-- EXPECT: cand F A = cand F' A'
-- EXPECT: SetLibB.graph_dom_unique h
-- EXPECT-NOT: deterministic timeout
-- EXPECT-NOT: maximum recursion depth
import BoundedChain.ZF.Instance
import BoundedChainTests.Controls.GraphDomUnique

namespace BoundedChainMustFail.GraphDomUnique

open ZFSet Route3 BoundedChain

/-- The candidate for `graph`. -/
noncomputable def cand (F : ZFSet.{3} → ZFSet.{3}) (A : ZFSet.{3}) : ZFSet.{3} :=
  ZFSet.range (fun a : A => F a.1)

-- MUST-FAIL-BEGIN
/-- `SetLibB.graph_dom_unique` for the candidate. -/
theorem law : BoundedChainTests.Controls.GraphDomUnique.Law cand :=
  fun F F' A A' h => @SetLibB.graph_dom_unique 3 ZFSet.{3} instUnivLibB3.{0}.toSetLibB F F' A A' h
-- MUST-FAIL-END

end BoundedChainMustFail.GraphDomUnique
