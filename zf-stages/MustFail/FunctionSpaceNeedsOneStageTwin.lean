-- SPDX-License-Identifier: Apache-2.0
-- zf-stages negative control FunctionSpaceNeedsOneStage: the twin (…Twin.lean) compiles; the must-fail file fails. The two differ in one line.
-- Part of zf-stages 0.1.0. The statement restates con-leche's `piSet_mem_univ`, adapted from con-leche's whitepaper/Fragment at 4d39834 (Apache-2.0, a copy in zf-stages/LICENSE-con-leche), modified.
-- con-leche's closure law for function spaces, for an arbitrary family of members of the stage, is not what the interface's law
-- gives: the premise is that the fibres are included in ONE member of the stage. The twin has that premise.
-- EXPECT: mismatch
import ZfStages.Stages

namespace ZfStagesMustFail.FunctionSpaceNeedsOneStage
open ZfStages ZfStages.SetLib

universe u

-- MUST-FAIL-BEGIN
theorem cand {V : Type u} [SetLib V] {n : Nat} {A C : V} {B : V → V} (hn : n ≠ 0) (hA : Mem A (univ n)) (hC : Mem C (univ n))
    (h : ∀ x, Mem x A → ∀ y, Mem y (B x) → Mem y C) :
    Mem (piSet A B) (univ n) :=
  piSet_mem_univ hn hA hC h
-- MUST-FAIL-END

end ZfStagesMustFail.FunctionSpaceNeedsOneStage
