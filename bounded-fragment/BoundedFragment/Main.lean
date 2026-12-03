/-
SPDX-License-Identifier: Apache-2.0
Copied from con-leche (github.com/leanprover/con-leche), whitepaper/Fragment/Main.lean at commit
4d3983423b57b7aa127118e1677517e5b40b959e,
Apache License 2.0, a copy in bounded-fragment/LICENSE-con-leche;
part of bounded-fragment.
CHANGED: classic file in namespace BoundedFragment; `model_exists` restated over bounded level
valuations: over the bounded `IndLib V` (its chain laws hold only up to the class's
`bound`), for an admissibility predicate `adm`, with the level invariant
`hlev : DeclsBelow adm (SetLib.bound (V := V)) ds` and every block plain
(`hplain : ∀ S, Decl.ind S ∈ ds → S.nest = none`), its conclusion is a model at the admitted
valuations (`IsModel V adm`); `Checks`, `Decl`, `constantsOf`, `Env.empty` are upstream's (imported,
never copied). Dropped (the consistency corollary, not on `model_exists`'s path):
`IsModel.no_false`, `no_false_constant`, `no_empty_prop_inhabitant` (over bounded valuations each
would need the recursor's and the constant's admission at the all-zero valuation, so none comes
for free). Text otherwise upstream's.
-/

import BoundedFragment.ModularModel


/-!
# The main theorem, over bounded level valuations

**What the checker accepts has a model** (`model_exists`): a list of
declarations that checks from the empty environment (`Checks`,
`Modular.lean`) has a model of its constants in every set theory with
libraries whose universe chain holds up to its bound (`IsModel`, `IsModel.lean`; `constantsOf`,
`Modular.lean`), at every valuation an admissibility predicate `adm` admits, provided every
declaration's stored syntax is below the bound at every admitted use (`DeclsBelow`, `Below.lean`)
and every block is plain.  The statement reads the input alone: the declarations' constants and
the reading of terms as sets.  The proof builds the model along the
check (`Checks.blockModel`, `ModularModel.lean`): the installation of
every declaration keeps the internal invariant (`EnvModel`,
`BlockModel`) and makes the declaration's constants hold
(`Holds.lean`).

Con-leche's counterpart: `model_exists` (`ConLeche/MainTheorem.lean`).
-/

namespace BoundedFragment
open Fragment
open BoundedFragment.SetLib BoundedFragment.IndLib

universe u

variable (V : Type u) [IndLib V] [LevelOracle]

/-- **The main theorem, over bounded level valuations.**  Every list of declarations the checker
accepts from the empty environment, whose stored syntax is below the class's bound at every valuation
`adm` admits and whose blocks are plain, has a model of its constants at the admitted valuations, in
any set theory with libraries up to that bound. -/
theorem model_exists {ds : List Decl} (h : Checks Env.empty ds)
    (adm : Name → List Nat → Prop) (hlev : DeclsBelow adm (SetLib.bound (V := V)) ds)
    (hplain : ∀ S, Decl.ind S ∈ ds → S.nest = none) :
    ∃ M : Name → List Nat → V, IsModel V adm M (constantsOf ds) := by
  obtain ⟨m, -, -, hh⟩ := Checks.blockModel h Env.Scoped.empty envBelow_empty hlev hplain
    (BlockModel.empty (V := V) adm fun _ _ => pt) (fun _ _ hf => by simp at hf) (Holds.empty _ _)
  exact ⟨m.M, fun n ci ⟨d, hd, hm⟩ => hh n ci (h.find?_of_stores hd hm)⟩

end BoundedFragment
