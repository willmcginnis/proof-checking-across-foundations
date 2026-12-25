/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: the first two claims restate con-leche's `model_exists` and its consequence, Main.lean of its proof fragment at con-leche 4d39834, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche, as BoundedFragment/Choice/All.lean has
them, modified: for lists checked with structure eta.)
New in bounded-fragment. The statement; it is proved in another file.
-/
import BoundedFragment.Eta.Checks
import BoundedFragment.Choice.All

/-!
# The model of a list of declarations checked with structure eta

`EtaModelStatement` is `model_exists_all` and `no_proof_of_all` (Choice/All.lean) with one word changed in the hypotheses (a bound above 0, level values covered as `CoversAll` asks and no nested inductive type are asked as there): the list passes the check with structure eta (`Eta.ChecksGiven`) and not con-leche's. The first conclusion is the old one: ONE model of
all constants, Lean's three axioms and the quotient constants among them, and where the list has these, `Quot.lift` computes in it. So `model_exists_all` is the special case of a list that con-leche's rules accept (`Eta.ChecksGiven.of_fragment`).

The second speaks of more terms than the old one, for the same list: no closed term within the bound that has a type BY THE RULES WITH STRUCTURE ETA proves `∀ p : Prop, p`.
-/

namespace BoundedFragment.Eta
open Fragment BoundedFragment.SetLib

universe u

/-- **A list of declarations checked with structure eta, without nested inductive types and with level values covered below a bound above 0, has a model of its constants, and no closed term within the bound proves `∀ p : Prop, p`.** -/
def EtaModelStatement : Prop :=
  ∀ [LevelOracle] (V : Type u) [IndLib V] {ds : List Decl}, ChecksGiven false Env.empty ds →
    ∀ adm : Name → List Nat → Prop, 0 < bound (V := V) → CoversAll adm (bound (V := V)) ds → (∀ S, Decl.ind S ∈ ds → S.nest = none) →
      (∃ m : BlockModel V adm (applyAll ds Env.empty), IsModel V adm m.M (constantsOf ds) ∧ ((∀ p ∈ quotStores, constantsOf ds p.1 p.2) → LiftComputes adm m.M)) ∧
      ∀ (φ : Name → Nat) (t T : Expr), Below adm (bound (V := V)) φ t → Infer (applyAll ds Env.empty) [] t T → ¬ DefEq (applyAll ds Env.empty) [] T (.pi (.sort .zero) (.bvar 0))

end BoundedFragment.Eta
