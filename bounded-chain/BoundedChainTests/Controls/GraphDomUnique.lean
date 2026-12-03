/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-chain. Test
tooling, untrusted. Parts (c) and (d) of the negative control for the law
`SetLibB.graph_dom_unique` (parts (a) and (b): MustFail/GraphDomUniqueTwin.lean,
MustFail/GraphDomUnique.lean). `right` and `wrong` are the twin's and the must-fail file's
candidates, each signature and body line copied (the name changed) verbatim (this project's unpublished build script checks the copy):
`wrong_fails` proves the law false for `wrong`, so no better proof could make the must-fail file
compile; `right_holds` proves it for `right`, stated as `Law right`, by the instance's own field;
`right_is_instance` says that `right` is the instance's data (`rfl`). Compiled by
`lake build BoundedChainTests`; `wrong_fails` and `right_holds` are required names of the axioms gate.

The law is stated once, `Law c` for a candidate `c`: `right_holds : Law right`, `wrong_fails :
¬ Law wrong` and the twin's and the must-fail file's `law : Law cand` (both import this module) all
state it through that one definition (since version 0.2.1 of the build
script, which checks those four statement lines).
-/
import BoundedChain.ZF.Instance

namespace BoundedChainTests.Controls.GraphDomUnique

open ZFSet Route3 BoundedChain

noncomputable def right (F : ZFSet.{3} → ZFSet.{3}) (A : ZFSet.{3}) : ZFSet.{3} :=
  graphS F A

noncomputable def wrong (F : ZFSet.{3} → ZFSet.{3}) (A : ZFSet.{3}) : ZFSet.{3} :=
  ZFSet.range (fun a : A => F a.1)

theorem right_is_instance : right = @SetLibB.graph 3 ZFSet.{3} instUnivLibB3.{0}.toSetLibB := rfl

/-- `SetLibB.graph_dom_unique` for a candidate `c` for `graph`. -/
def Law (c : (ZFSet.{3} → ZFSet.{3}) → ZFSet.{3} → ZFSet.{3}) : Prop :=
  ∀ (F F' : ZFSet.{3} → ZFSet.{3}) (A A' : ZFSet.{3}), c F A = c F' A' → A = A'

theorem right_holds : Law right :=
  fun F F' A A' h => @SetLibB.graph_dom_unique 3 ZFSet.{3} instUnivLibB3.{0}.toSetLibB F F' A A' h

/-- The constant function `∅` has the values `{∅}` on `{∅}` and on `{{∅}}`, two different
domains. -/
theorem wrong_fails : ¬ Law wrong := by
  intro h
  have e : wrong (fun _ => ∅) {∅} = wrong (fun _ => ∅) {{∅}} := by
    ext z
    unfold wrong
    rw [ZFSet.mem_range, ZFSet.mem_range]
    constructor
    · rintro ⟨_, hz⟩
      exact ⟨⟨{∅}, ZFSet.mem_singleton.2 rfl⟩, hz⟩
    · rintro ⟨_, hz⟩
      exact ⟨⟨∅, ZFSet.mem_singleton.2 rfl⟩, hz⟩
  have h2 : (∅ : ZFSet.{3}) = {∅} := ZFSet.singleton_inj.1 (h _ _ _ _ e)
  have h3 : (∅ : ZFSet.{3}) ∈ ({∅} : ZFSet.{3}) := ZFSet.mem_singleton.2 rfl
  rw [← h2] at h3
  exact ZFSet.notMem_empty _ h3

end BoundedChainTests.Controls.GraphDomUnique
