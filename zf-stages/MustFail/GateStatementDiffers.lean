-- SPDX-License-Identifier: Apache-2.0
-- zf-stages negative control GateStatementDiffers: the twin (…Twin.lean) compiles; the must-fail file fails. The two differ in one line.
-- Part of zf-stages 0.1.0. The statement restates con-leche's `model_exists`, adapted from con-leche's whitepaper/Fragment at 4d39834 (Apache-2.0, a copy in zf-stages/LICENSE-con-leche), modified.
-- A planted main theorem with a second added hypothesis, on the length of the list. The twin has the shape hypothesis only.
-- EXPECT: STATEMENT ZfStagesMustFail.GateStatementDiffers.model_exists FAIL differs from con-leche's by more than the shape hypothesis
import ZfStagesTests.DefinitionGate

namespace ZfStagesMustFail.GateStatementDiffers
open Fragment

universe u

-- MUST-FAIL-BEGIN
theorem model_exists (V : Type u) [ZfStages.IndLib V] [LevelOracle] {ds : List Decl} (h : Checks Env.empty ds)
    (hshape : ∀ d ∈ ds, ZfStages.DeclShape d)
    (_ : ds.length ≤ 1000) :
    ∃ M : Name → List Nat → V, ZfStages.IsModel V M (constantsOf ds) :=
  ZfStages.model_exists V h hshape

run_meta ZfStagesTests.DefinitionGate.run [(``ZfStages.model_exists, ``model_exists)]
-- MUST-FAIL-END

end ZfStagesMustFail.GateStatementDiffers
