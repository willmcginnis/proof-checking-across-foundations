/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-chain. Test
tooling, untrusted. Parts (c) and (d) of the negative control for the law
`SetLibB.graph_ne_pt` (parts (a) and (b): MustFail/GraphNePtTwin.lean, MustFail/GraphNePt.lean).
`right` and `wrong` are the twin's and the must-fail file's candidates, each signature and body line copied (the name changed)
verbatim (this project's unpublished build script checks the copy): `wrong_fails` proves the law false
for `wrong`, so no better proof could make the must-fail file compile; `right_holds` proves it for
`right`, stated as `Law right`, by the instance's own field; `right_is_instance` says that `right` is
the instance's data (`rfl`). Compiled by `lake build BoundedChainTests`; `wrong_fails` and
`right_holds` are required names of the axioms gate.

The law is stated once, `Law c` for a candidate `c`: `right_holds : Law right`, `wrong_fails :
¬ Law wrong` and the twin's and the must-fail file's `law : Law cand` (both import this module) all
state it through that one definition (since version 0.2.1 of the build
script, which checks those four statement lines).
-/
import BoundedChain.ZF.Instance

namespace BoundedChainTests.Controls.GraphNePt

open ZFSet Route3 BoundedChain

noncomputable def right : ZFSet.{3} :=
  {{∅}}

noncomputable def wrong : ZFSet.{3} :=
  ∅

theorem right_is_instance : right = @SetLibB.pt 3 ZFSet.{3} instUnivLibB3.{0}.toSetLibB := rfl

/-- `SetLibB.graph_ne_pt` for a candidate `c` for the point (graphs `graphS`). -/
def Law (c : ZFSet.{3}) : Prop :=
  ∀ (F : ZFSet.{3} → ZFSet.{3}) (A : ZFSet.{3}), graphS F A ≠ c

theorem right_holds : Law right :=
  fun F A => @SetLibB.graph_ne_pt 3 ZFSet.{3} instUnivLibB3.{0}.toSetLibB F A

/-- The graph of any function on `∅` is `∅`. -/
theorem wrong_fails : ¬ Law wrong := by
  intro h
  apply h (fun x => x) ∅
  ext z
  constructor
  · intro hz
    obtain ⟨a, ha, -⟩ := mem_graphS.1 hz
    exact absurd ha (ZFSet.notMem_empty a)
  · intro hz
    exact absurd hz (ZFSet.notMem_empty z)

end BoundedChainTests.Controls.GraphNePt
