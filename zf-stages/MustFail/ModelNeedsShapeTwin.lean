-- SPDX-License-Identifier: Apache-2.0
-- zf-stages negative control ModelNeedsShape: the twin (…Twin.lean) compiles; the must-fail file fails. The two differ in one line.
-- Part of zf-stages 0.1.0. The statement restates con-leche's `model_exists`, adapted from con-leche's whitepaper/Fragment at 4d39834 (Apache-2.0, a copy in zf-stages/LICENSE-con-leche), modified.
-- The main theorem does not apply to a list of declarations of which nothing is said about the shape.
-- EXPECT: mismatch
import ZfStages.Main

namespace ZfStagesMustFail.ModelNeedsShape
open Fragment

universe u

-- MUST-FAIL-BEGIN
theorem cand (V : Type u) [ZfStages.IndLib V] [LevelOracle] {ds : List Decl} (h : Checks Env.empty ds)
    (hshape : ∀ d ∈ ds, ZfStages.DeclShape d) :
    ∃ M : Name → List Nat → V, ZfStages.IsModel V M (constantsOf ds) :=
  ZfStages.model_exists V h hshape
-- MUST-FAIL-END

end ZfStagesMustFail.ModelNeedsShape
