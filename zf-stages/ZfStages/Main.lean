/-
SPDX-License-Identifier: Apache-2.0
Copied from con-leche (github.com/leanprover/con-leche), whitepaper/Fragment/Main.lean at commit
4d3983423b57b7aa127118e1677517e5b40b959e,
Apache License 2.0, a copy in zf-stages/LICENSE-con-leche;
by way of bounded-fragment 0.1.0 (bounded-fragment/BoundedFragment/Main.lean); part of zf-stages 0.1.0.
CHANGED: classic file in namespace ZfStages, over the stage interface. `model_exists` asks that every declaration has the shape
(`DeclShape`); its conclusion is con-leche's, at every level valuation. The consistency corollaries, which con-leche states
for an empty inductive proposition, are not copied.
-/

import ZfStages.ModularModel

/-!
# The main theorem, over stages of the cumulative hierarchy

**What the checker accepts has a model** (`model_exists`): a list of
declarations that checks from the empty environment (`Checks`,
`Modular.lean`), each of the shape `DeclShape` (`Shape.lean`: a `∀` in value position has a constant body, and a block
whose sort is not literally `Prop` has ordinary fields whose types may stand as values themselves and mention no earlier field, and no function-valued recursive field), has a model of its constants in every structure
with the stage interface (`IndLib`, `Stages.lean`), at every level valuation (`IsModel`, `IsModel.lean`;
`constantsOf`, `Modular.lean`).  The statement reads the input alone: the declarations' constants and
the reading of terms as sets.  The proof builds the model along the
check (`Checks.blockModel`, `ModularModel.lean`): the installation of
every declaration keeps the internal invariant (`EnvModel`,
`BlockModel`) and makes the declaration's constants hold
(`Holds.lean`).

The interface asks for no inaccessible cardinal; what it says instead of con-leche's closure of the universes under
all function spaces is in `Stages.lean`, with the reason in ZF beside every law.  The shape is decidable
(`declsShapeB_iff`).  Input that fails it is outside this theorem, not refuted by it.

Con-leche's counterpart: `model_exists` (`ConLeche/MainTheorem.lean`).
-/

namespace ZfStages
open Fragment
open ZfStages.SetLib ZfStages.IndLib

universe u

/-- **The main theorem.**  Every list of declarations the checker
accepts from the empty environment, each of the shape `DeclShape`, has a model of its constants, in
any structure with the stage interface. -/
theorem model_exists (V : Type u) [IndLib V] [LevelOracle] {ds : List Decl} (h : Checks Env.empty ds)
    (hshape : ∀ d ∈ ds, DeclShape d) :
    ∃ M : Name → List Nat → V, IsModel V M (constantsOf ds) := by
  obtain ⟨m, -, -, hh⟩ := Checks.blockModel h Env.Scoped.empty envShape_empty hshape
    (BlockModel.empty (V := V) fun _ _ => pt) (fun _ _ hf => by simp at hf) (Holds.empty _)
  exact ⟨m.M, fun n ci ⟨d, hd, hm⟩ => hh n ci (h.find?_of_stores hd hm)⟩

end ZfStages
