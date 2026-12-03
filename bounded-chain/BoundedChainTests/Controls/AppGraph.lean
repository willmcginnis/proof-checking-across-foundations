/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-chain. Test
tooling, untrusted. Parts (c) and (d) of the negative control for the law
`SetLibB.app_graph` (parts (a) and (b): MustFail/AppGraphTwin.lean, MustFail/AppGraph.lean).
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

namespace BoundedChainTests.Controls.AppGraph

open ZFSet Route3 BoundedChain

open Classical in
noncomputable def right (f a : ZFSet.{3}) : ZFSet.{3} :=
  if h : ∃ y, ZFSet.pair a y ∈ f then Classical.choose h else pt3

open Classical in
noncomputable def wrong (f a : ZFSet.{3}) : ZFSet.{3} :=
  if h : ∃ y, ZFSet.pair y a ∈ f then Classical.choose h else pt3

theorem right_is_instance : right = @SetLibB.app 3 ZFSet.{3} instUnivLibB3.{0}.toSetLibB := rfl

/-- `SetLibB.app_graph` for a candidate `c` for `app` (graphs `graphS`). -/
def Law (c : ZFSet.{3} → ZFSet.{3} → ZFSet.{3}) : Prop :=
  ∀ (F : ZFSet.{3} → ZFSet.{3}) (A a : ZFSet.{3}), a ∈ A → c (graphS F A) a = F a

theorem right_holds : Law right :=
  fun F A a ha => @SetLibB.app_graph 3 ZFSet.{3} instUnivLibB3.{0}.toSetLibB F A a ha

/-- The graph of the constant `{∅}` on `{∅}` is `{(∅, {∅})}`: no pair `(y, ∅)` is in it, so the
wrong application gives the point `{{∅}}`, not `{∅}`. -/
theorem wrong_fails : ¬ Law wrong := by
  intro h
  have hn : ¬ ∃ y, ZFSet.pair y ∅ ∈ graphS (fun _ => ({∅} : ZFSet.{3})) {∅} := by
    rintro ⟨y, hy⟩
    have e : (∅ : ZFSet.{3}) = {∅} := (kpair_mem_graphS.1 hy).2
    have h3 : (∅ : ZFSet.{3}) ∈ ({∅} : ZFSet.{3}) := ZFSet.mem_singleton.2 rfl
    rw [← e] at h3
    exact ZFSet.notMem_empty _ h3
  have e1 : wrong (graphS (fun _ => ({∅} : ZFSet.{3})) {∅}) ∅ = pt3 := by
    unfold wrong
    split
    · next h' => exact absurd h' hn
    · rfl
  have e2 := h (fun _ => {∅}) {∅} ∅ (ZFSet.mem_singleton.2 rfl)
  have e3 : ({{∅}} : ZFSet.{3}) = {∅} := e1.symm.trans e2
  have e4 : ({∅} : ZFSet.{3}) = ∅ := ZFSet.singleton_inj.1 e3
  have h3 : (∅ : ZFSet.{3}) ∈ ({∅} : ZFSet.{3}) := ZFSet.mem_singleton.2 rfl
  rw [e4] at h3
  exact ZFSet.notMem_empty _ h3

end BoundedChainTests.Controls.AppGraph
