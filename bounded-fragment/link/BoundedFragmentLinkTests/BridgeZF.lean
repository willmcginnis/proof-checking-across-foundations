/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
The bridge at bounded-chain's instance `IndLibB 3 ZFSet.{3}` (the model of the closed
corollary). Imports Mathlib through bounded-chain's ZF instance, so building it builds the Mathlib
modules it needs from source.
-/
import BoundedChain.ZF.Instance
import BoundedFragmentLink.Bridge

namespace BoundedFragmentLinkTests.BridgeZF

open BoundedFragment

/-- Our `IndLib` in `ZFSet.{3}`, from bounded-chain's instance with no hypothesis. -/
noncomputable example : IndLib ZFSet.{3} := IndLib.ofIndLibB 3 ZFSet.{3}

/-- Its bound is 3. -/
example : @SetLib.bound ZFSet.{3} (IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib = 3 := rfl

/-- Its universe chain is bounded-chain's `chain3`. -/
example : @SetLib.univ ZFSet.{3} (IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib = Route3.chain3.{0} :=
  BoundedChain.instUnivLibB3_univ

/-- Its membership is `ZFSet`'s. -/
example : @SetLib.Mem ZFSet.{3} (IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib = fun x y => x ∈ y := rfl

end BoundedFragmentLinkTests.BridgeZF
