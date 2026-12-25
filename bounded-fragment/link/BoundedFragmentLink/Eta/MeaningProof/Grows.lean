/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the link package bounded-fragment/link/. As EnvGrows.lean, for the rules with structure eta.
-/
import BoundedFragmentLink.Eta.MeaningProof.Typed

/-!
# What has a type keeps it when constants are added

`Grows.infer` (EnvGrows.lean) for the rules with structure eta. New is the case of the one rule more: a structure stays one, since its three constants stay stored.
-/

-- In this namespace the rules' names are those with structure eta.
namespace BoundedFragment.Eta

open Fragment
open BoundedFragmentLink (Grows)

/-- A structure stays one in an environment that stores more. -/
theorem isStructure_grows {env env' : Env} (g : Grows env env') {S : IndSpec} {c : CtorSpec} (h : BoundedFragment.IsStructure env S c) : BoundedFragment.IsStructure env' S c :=
  { h with type := g _ _ h.type, ctor := g _ _ h.ctor, recursor := g _ _ h.recursor }

set_option linter.concreteInstances false

variable [LevelOracle] {env env' : Env}

-- one list of ways for all the rules: not every way is needed for each
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option maxHeartbeats 4000000 in
/-- Inference survives a growing environment. -/
theorem infer_grows (g : Grows env env') {Γ : List Expr} {a b : Expr} (h : Infer env Γ a b) : Infer env' Γ a b := by
  refine Infer.rec (motive_1 := fun Γ a b _ => Red env' Γ a b) (motive_2 := fun Γ a b _ => DefEq env' Γ a b)
    (motive_3 := fun Γ a b _ => DefEqLams env' Γ a b) (motive_4 := fun Γ T a b _ => DefEqIn env' Γ T a b)
    (motive_5 := fun Γ a b _ => Infer env' Γ a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  -- each rule again: its premises from the hypotheses, a stored constant from `g`
  all_goals intros
  all_goals first
    | exact .refl | exact .beta | exact .zeta | exact .sort
    | (apply Red.trans <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply Red.appFn <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply Red.delta <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply Red.iota <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply Red.iotaProp <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply Red.iotaNested <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply Red.iotaSlot <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply Red.iotaNestedSlot <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply Red.iotaStrict <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply Red.iotaNestedStrict <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply Red.iotaK <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply Red.etaStruct <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply DefEq.symm <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply DefEq.redL <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply DefEq.sort <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply DefEq.const <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply DefEq.pi <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply DefEq.lam <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply DefEq.lamProp <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply DefEq.lamConst <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply DefEq.etaProp <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply DefEq.appIn <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply DefEq.app <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply DefEq.eta <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply DefEq.proofIrrel <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply DefEq.lams <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply DefEqLams.inner <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply DefEqLams.outer <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply DefEqIn.of <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply DefEqIn.symm <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply DefEqIn.lam <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply DefEqIn.eta <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply Infer.bvar <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply Infer.const <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply Infer.pi <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply Infer.lam <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply Infer.app <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))
    | (apply Infer.letE <;> first | assumption | exact g _ _ (by assumption) | exact isStructure_grows g (by assumption))

end BoundedFragment.Eta

namespace BoundedFragmentLink.Eta

set_option linter.concreteInstances false in
/-- `BoundedFragmentLink.Grows.infer`, by the rules with structure eta. -/
theorem Grows.infer [Fragment.LevelOracle] {env env' : Fragment.Env} (g : Grows env env') {Γ : List Fragment.Expr} {a b : Fragment.Expr} (h : BoundedFragment.Eta.Infer env Γ a b) :
    BoundedFragment.Eta.Infer env' Γ a b := BoundedFragment.Eta.infer_grows g h

end BoundedFragmentLink.Eta
