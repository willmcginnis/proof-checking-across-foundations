/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-chain. Test
tooling, untrusted. Parts (c) and (d) of the negative control for the law
`SetLibB.univ_mem_succ` (parts (a) and (b): MustFail/UnivMemSuccTwin.lean, MustFail/UnivMemSucc.lean).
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

namespace BoundedChainTests.Controls.UnivMemSucc

open ZFSet Route3 BoundedChain

noncomputable def right : ℕ → ZFSet.{3} :=
  fun n => chain3.{0} n

noncomputable def wrong : ℕ → ZFSet.{3} :=
  fun n => if n = 2 then chain3.{0} 1 else chain3.{0} n

theorem right_is_instance : right = @SetLibB.univ 3 ZFSet.{3} instUnivLibB3.{0}.toSetLibB := rfl

/-- `SetLibB.univ_mem_succ` at the bound 3 for a candidate `c` (membership `∈`). -/
def Law (c : ℕ → ZFSet.{3}) : Prop :=
  ∀ n : ℕ, n < 3 → c n ∈ c (n + 1)

theorem right_holds : Law right :=
  fun n hn => @SetLibB.univ_mem_succ 3 ZFSet.{3} instUnivLibB3.{0}.toSetLibB n hn

/-- At `n = 1` the law would say `chain3 1 ∈ chain3 1`, false by regularity. -/
theorem wrong_fails : ¬ Law wrong := by
  intro h
  have h1 : wrong 1 ∈ wrong 2 := h 1 (by decide)
  have e1 : wrong 1 = chain3.{0} 1 := by simp [wrong]
  have e2 : wrong 2 = chain3.{0} 1 := by simp [wrong]
  rw [e1, e2] at h1
  exact ZFSet.mem_irrefl _ h1

end BoundedChainTests.Controls.UnivMemSucc
