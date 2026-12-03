/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-chain. Test
tooling, untrusted. Parts (c) and (d) of the negative control for the law
`UnivLibB.nat_inj` (parts (a) and (b): MustFail/NatInjTwin.lean, MustFail/NatInj.lean).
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

namespace BoundedChainTests.Controls.NatInj

open ZFSet Route3 BoundedChain

noncomputable def right : ℕ → ZFSet.{3} :=
  fun k => vnat.{3} k

noncomputable def wrong : ℕ → ZFSet.{3} :=
  fun _ => ∅

theorem right_is_instance : right = @UnivLibB.nat 3 ZFSet.{3} instUnivLibB3.{0} := rfl

/-- `UnivLibB.nat_inj` for a candidate `c` for `nat`. -/
def Law (c : ℕ → ZFSet.{3}) : Prop :=
  ∀ {k l : ℕ}, c k = c l → k = l

theorem right_holds : Law right :=
  fun {k l} h => @UnivLibB.nat_inj 3 ZFSet.{3} instUnivLibB3.{0} k l h

/-- `0` and `1` get the same numeral. -/
theorem wrong_fails : ¬ Law wrong := fun h =>
  absurd (@h 0 1 rfl) (by decide)

end BoundedChainTests.Controls.NatInj
