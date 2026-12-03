/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-chain. Test
tooling, untrusted. Parts (c) and (d) of the negative control for the law
`UnivLibB.univ_trans` (parts (a) and (b): MustFail/UnivTransTwin.lean, MustFail/UnivTrans.lean).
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

namespace BoundedChainTests.Controls.UnivTrans

open ZFSet Route3 BoundedChain

noncomputable def right : ℕ → ZFSet.{3} :=
  fun n => chain3.{0} n

noncomputable def wrong : ℕ → ZFSet.{3} :=
  fun n => if n = 1 then {univ0} else chain3.{0} n

theorem right_is_instance : right = @SetLibB.univ 3 ZFSet.{3} instUnivLibB3.{0}.toSetLibB := rfl

/-- `UnivLibB.univ_trans` at the bound 3 for a candidate `c` for the chain (membership `∈`). -/
def Law (c : ℕ → ZFSet.{3}) : Prop :=
  ∀ {n : ℕ} {A x : ZFSet.{3}}, n ≠ 0 → n ≤ 3 → A ∈ c n → x ∈ A → x ∈ c n

theorem right_holds : Law right :=
  fun {n A x} h0 hn hA hx => @UnivLibB.univ_trans 3 ZFSet.{3} instUnivLibB3.{0} n A x h0 hn hA hx

/-- At `n = 1`: `∅ ∈ univ0 ∈ {univ0}`, but `∅ ∉ {univ0}` (`∅ ≠ univ0`, which has members). -/
theorem wrong_fails : ¬ Law wrong := by
  intro h
  have e : wrong 1 = {univ0} := by simp [wrong]
  have h0 : (∅ : ZFSet.{3}) ∈ (univ0 : ZFSet.{3}) := by
    unfold univ0
    exact ZFSet.mem_pair.2 (Or.inl rfl)
  have hA : (univ0 : ZFSet.{3}) ∈ wrong 1 := by
    rw [e]
    exact ZFSet.mem_singleton.2 rfl
  have hx := @h 1 univ0 ∅ (by decide) (by decide) hA h0
  rw [e] at hx
  have e2 : (∅ : ZFSet.{3}) = univ0 := ZFSet.mem_singleton.1 hx
  rw [← e2] at h0
  exact ZFSet.notMem_empty _ h0

end BoundedChainTests.Controls.UnivTrans
