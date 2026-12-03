/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-chain. Test
tooling, untrusted. Parts (c) and (d) of the negative control for the law
`SetLibB.mem_univ_zero` (parts (a) and (b): MustFail/MemUnivZeroTwin.lean, MustFail/MemUnivZero.lean).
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

namespace BoundedChainTests.Controls.MemUnivZero

open ZFSet Route3 BoundedChain

noncomputable def right : ZFSet.{3} :=
  {∅, {pt3}}

noncomputable def wrong : ZFSet.{3} :=
  {∅}

theorem right_is_instance : right = @SetLibB.univ 3 ZFSet.{3} instUnivLibB3.{0}.toSetLibB 0 := rfl

/-- `SetLibB.mem_univ_zero` for a candidate `c` for `univ 0` (membership `∈`, the point `pt3`). -/
def Law (c : ZFSet.{3}) : Prop :=
  ∀ {T : ZFSet.{3}}, T ∈ c ↔ ∀ z, z ∈ T → z = pt3

theorem right_holds : Law right :=
  fun {T} => @SetLibB.mem_univ_zero 3 ZFSet.{3} instUnivLibB3.{0}.toSetLibB T

/-- `{pt3}` has only `pt3` as a member, yet it is not a member of `{∅}`. -/
theorem wrong_fails : ¬ Law wrong := by
  intro h
  have h1 : ({pt3} : ZFSet.{3}) ∈ ({∅} : ZFSet.{3}) :=
    (@h {pt3}).2 (fun z hz => ZFSet.mem_singleton.1 hz)
  have e : ({pt3} : ZFSet.{3}) = ∅ := ZFSet.mem_singleton.1 h1
  have h2 : (pt3 : ZFSet.{3}) ∈ ({pt3} : ZFSet.{3}) := ZFSet.mem_singleton.2 rfl
  rw [e] at h2
  exact ZFSet.notMem_empty _ h2

end BoundedChainTests.Controls.MemUnivZero
