-- SPDX-License-Identifier: MIT OR Apache-2.0
-- bounded-fragment negative control InferSoundAtBound: the twin (…Twin.lean) compiles; the must-fail file fails.
-- New (not a copy); part of bounded-fragment, run by this project's unpublished build script.
-- The bounded soundness `infer_sound` applied to the subject `Sort p` at the valuation `p ↦ k`: with
-- `k < bound` its `Below` premise is `below_sort.2 hk`. MustFail/InferSoundAtBound.lean differs in the one
-- line `hk`: `k ≤ bound`, which allows the sort AT the bound, so the premise cannot be supplied and the
-- file must fail (if `Below`'s sort clause were weakened to `≤ N`, the must-fail file would compile and
-- the control would FAIL).
-- EXPECT: mismatch
import BoundedFragment.Sound

namespace BoundedFragmentMustFail.InferSoundAtBound

universe u

-- MUST-FAIL-BEGIN
theorem cand {V : Type u} [BoundedFragment.SetLib V] [Fragment.LevelOracle]
    {adm : Fragment.Name → List Nat → Prop} {env : Fragment.Env} (m : BoundedFragment.EnvModel V adm env)
    (hE : BoundedFragment.EnvBelow adm (BoundedFragment.SetLib.bound (V := V)) env) (k : Nat)
    (h : Fragment.Infer env [] (.sort (.param "p")) (.sort (.succ (.param "p"))))
    (hk : k < BoundedFragment.SetLib.bound (V := V)) :
    BoundedFragment.InferSem m (fun _ => k) [] (.sort (.param "p")) (.sort (.succ (.param "p"))) :=
  BoundedFragment.infer_sound hE h BoundedFragment.ctxBelow_nil (BoundedFragment.below_sort.2 hk)
-- MUST-FAIL-END

end BoundedFragmentMustFail.InferSoundAtBound
