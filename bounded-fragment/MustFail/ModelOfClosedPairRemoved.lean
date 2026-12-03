-- SPDX-License-Identifier: MIT OR Apache-2.0
-- bounded-fragment negative control ModelOfClosedPairRemoved: the twin (…Twin.lean) compiles; the must-fail file fails.
-- New (not a copy); part of bounded-fragment, run by this project's unpublished build script.
-- `ModelOf_iff_of_closed` turns the bounded clause of a closed constant into upstream's unrestricted one
-- when `adm` admits the constant at `[]`. Here `adm` admits ("k", []), so its premise is `⟨rfl, rfl⟩`.
-- MustFail/ModelOfClosedPairRemoved.lean differs in the one line `admK`: the pair ("k", []) is removed
-- (only ("k", [0]) is admitted), so the premise cannot be supplied and the file must fail.
-- EXPECT: mismatch
import BoundedFragment.IsModel

namespace BoundedFragmentMustFail.ModelOfClosedPairRemoved

universe u

-- MUST-FAIL-BEGIN
abbrev admK : Fragment.Name → List Nat → Prop := fun c vs => c = "k" ∧ vs = [0]

theorem cand {V : Type u} [BoundedFragment.SetLib V] {M : Fragment.Name → List Nat → V}
    {ci : Fragment.ConstInfo} (hps : ci.lparams = []) (h : BoundedFragment.ModelOf admK M "k" ci) :
    BoundedFragment.ModelOfAll M "k" ci :=
  (BoundedFragment.ModelOf_iff_of_closed (adm := admK) hps ⟨rfl, rfl⟩).1 h
-- MUST-FAIL-END

end BoundedFragmentMustFail.ModelOfClosedPairRemoved
