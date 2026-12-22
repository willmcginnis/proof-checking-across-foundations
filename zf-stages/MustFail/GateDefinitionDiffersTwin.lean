-- SPDX-License-Identifier: Apache-2.0
-- zf-stages negative control GateDefinitionDiffers: the twin (…Twin.lean) compiles; the must-fail file fails. The two differ in one line.
-- Part of zf-stages 0.1.0. The planted text is adapted from con-leche's whitepaper/Fragment at 4d39834 (Apache-2.0, a copy in zf-stages/LICENSE-con-leche), modified.
-- A planted definition that differs from con-leche's in one place, deep inside `interp`: `Sort n` above 0 denotes every member
-- of the stage instead of the types among them. The twin plants con-leche's own text under the other name.
-- EXPECT: DEF ZfStagesMustFail.GateDefinitionDiffers.typeU FAIL differs from Fragment.SetLib.typeU
import ZfStagesTests.DefinitionGate

namespace ZfStagesMustFail.GateDefinitionDiffers
open ZfStages ZfStages.SetLib

universe u

-- MUST-FAIL-BEGIN
noncomputable def typeU {V : Type u} [SetLib V] (n : Nat) : V :=
  if n = 0 then univ 0 else sep (univ n) IsTy

run_meta ZfStagesTests.DefinitionGate.run [(``ZfStages.SetLib.typeU, ``typeU)]
-- MUST-FAIL-END

end ZfStagesMustFail.GateDefinitionDiffers
