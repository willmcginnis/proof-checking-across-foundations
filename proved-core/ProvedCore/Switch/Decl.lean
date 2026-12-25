/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: `Sw.DefOk` and `Sw.ThmOk` are con-leche's `DefOk` and `ThmOk`, whitepaper/Fragment/Decl.lean at 4d39834, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche, by way of BoundedFragment/Eta/Checks.lean;
MODIFIED: their judgments are the switched ones.)
Part of proved-core 0.15.0 (2026-12-24).
-/
import ProvedCore.Switch.Contains
import BoundedFragment.Eta.Checks

/-!
# A definition and a theorem, by the switched rules

What the core finds of a definition or a theorem (`checkDefOkSw`, Check.lean), and what that is: switched off, con-leche's `DefOk` and `ThmOk`; on or off, those with structure eta (`BoundedFragment.Eta`).
-/

namespace ProvedCore.Sw

open Fragment hiding Infer Red DefEq DefEqLams DefEqIn DefOk ThmOk

variable [Switch] [LevelOracle]

/-- con-leche's `DefOk`, by the switched rules. -/
def DefOk (env : Env) (c : Name) (ci : ConstInfo) : Prop :=
  env.find? c = none ∧
  (∃ s u, Infer env [] ci.type s ∧ Red env [] s (.sort u)) ∧
  (∃ v T, ci.kind = .defn v ∧ Infer env [] v T ∧ DefEq env [] T ci.type ∧
    v.lparamsIn ci.lparams = true) ∧
  ci.type.lparamsIn ci.lparams = true

/-- The last part of con-leche's `ThmOk`, by the switched rules: the statement's sort is 0. -/
def PropSort (env : Env) (T : Expr) : Prop := ∃ s u, Infer env [] T s ∧ Red env [] s (.sort u) ∧ LevelOracle.eq u .zero = true

variable {env : Env} {c : Name} {ci : ConstInfo} {T : Expr}

theorem DefOk.to_fragment (off : Switch.on = false) : DefOk env c ci → Fragment.DefOk env c ci
  | ⟨h1, ⟨s, u, h2, h3⟩, ⟨v, T, h4, h5, h6, h7⟩, h8⟩ =>
    ⟨h1, ⟨s, u, infer_to_fragment off h2, red_to_fragment off h3⟩, ⟨v, T, h4, infer_to_fragment off h5, defEq_to_fragment off h6, h7⟩, h8⟩

theorem PropSort.to_fragment (off : Switch.on = false) : PropSort env T → ∃ s u, Fragment.Infer env [] T s ∧ Fragment.Red env [] s (.sort u) ∧ LevelOracle.eq u .zero = true
  | ⟨s, u, h1, h2, h3⟩ => ⟨s, u, infer_to_fragment off h1, red_to_fragment off h2, h3⟩

theorem DefOk.to_eta : DefOk env c ci → BoundedFragment.Eta.DefOk env c ci
  | ⟨h1, ⟨s, u, h2, h3⟩, ⟨v, T, h4, h5, h6, h7⟩, h8⟩ =>
    ⟨h1, ⟨s, u, infer_to_eta h2, red_to_eta h3⟩, ⟨v, T, h4, infer_to_eta h5, defEq_to_eta h6, h7⟩, h8⟩

theorem PropSort.to_eta : PropSort env T → ∃ s u, BoundedFragment.Eta.Infer env [] T s ∧ BoundedFragment.Eta.Red env [] s (.sort u) ∧ LevelOracle.eq u .zero = true
  | ⟨s, u, h1, h2, h3⟩ => ⟨s, u, infer_to_eta h1, red_to_eta h2, h3⟩

end ProvedCore.Sw
