-- SPDX-License-Identifier: Apache-2.0
-- zf-stages negative control GateReplacementLaw: the twin (…Twin.lean) compiles; the must-fail file fails. The two differ in one line.
-- Part of zf-stages 0.1.0. The planted text is adapted from con-leche's whitepaper/Fragment at 4d39834 (Apache-2.0, a copy in zf-stages/LICENSE-con-leche), modified.
-- A planted class law: the interface with replacement inside a stage (con-leche's `mem_image` and `image_mem_univ` in one
-- law); in ZFC, a stage V_λ with λ above ω that satisfies it has λ inaccessible. The twin's class adds nothing.
-- EXPECT: TABLE image_closed | con-leche - | ours ZfStagesMustFail.GateReplacementLaw.IndLib | FAIL
import ZfStagesTests.DefinitionGate

namespace ZfStagesMustFail.GateReplacementLaw
open ZfStages.SetLib

universe u

-- MUST-FAIL-BEGIN
class IndLib (V : Type u) extends ZfStages.IndLib V where
  image_closed : ∀ {n : Nat} {f : V → V} {A : V}, n ≠ 0 → Mem A (univ n) → (∀ a, Mem a A → Mem (f a) (univ n)) → ∃ I, Mem I (univ n) ∧ ∀ z, Mem z I ↔ ∃ w, Mem w A ∧ z = f w

run_meta ZfStagesTests.DefinitionGate.run [(``ZfStages.IndLib, ``IndLib)]
-- MUST-FAIL-END

end ZfStagesMustFail.GateReplacementLaw
