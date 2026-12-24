/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: `eqBlock` restates the type `Eq` of Lean's own library, Apache-2.0. The rest is ours.) Part of bounded-fragment. A test, not part of the proof: compiling this file is the test.
-/
import Lean
import BoundedFragment.Quot.Obstacle
import BoundedFragment.Quot.Cover

/-!
# The quotient constants' types are Lean's

Each type written by hand in `BoundedFragment/Quot/` is compared with the type Lean's own environment has for the constant of that name, binder
names and binder kinds left out. The last checks are controls: a changed type, a changed level order, and another constant are told apart.
-/

namespace BoundedFragmentTests

section Meta
open Lean

def levelOf : Lean.Level → Option Fragment.Level
  | .zero => some .zero
  | .succ l => .succ <$> levelOf l
  | .max a b => .max <$> levelOf a <*> levelOf b
  | .imax a b => .imax <$> levelOf a <*> levelOf b
  | .param n => some (.param n.toString)
  | .mvar _ => none

def exprOf : Lean.Expr → Option Fragment.Expr
  | .bvar i => some (.bvar i)
  | .sort l => .sort <$> levelOf l
  | .const c ls => .const c.toString <$> ls.mapM levelOf
  | .app f a => .app <$> exprOf f <*> exprOf a
  | .lam _ A b _ => .lam <$> exprOf A <*> exprOf b
  | .forallE _ A b _ => .pi <$> exprOf A <*> exprOf b
  | .letE _ T v b _ => .letE <$> exprOf T <*> exprOf v <*> exprOf b
  | .mdata _ e => exprOf e
  | _ => none

/-- Does Lean's constant `c` have these level parameters and this type? -/
def same (c : Lean.Name) (ps : List String) (T : Fragment.Expr) : CoreM Bool := do
  let i ← getConstInfo c
  return i.levelParams.map toString == ps && exprOf i.type == some T

open Fragment in
#eval show CoreM Unit from do
  let checks : List (Lean.Name × ConstInfo) :=
    [(``Quot, quotCI), (``Quot.mk, mkCI), (``Quot.lift, liftCI), (``Quot.lift, directCI), (``Quot.ind, indCI), (``Quot.sound, soundCI)]
  for (c, ci) in checks do
    unless ← same c ci.lparams ci.type do throwError "{c}: not Lean's type"
  -- the names stored are Lean's, but for the auxiliary constant
  unless quotStores.map (·.1) == ["Quot", "Quot.mk", liftAux, "Quot.lift", "Quot.ind", soundAux] do throwError "names"
  if (← getEnv).contains (.mkSimple liftAux) || (← getEnv).contains (.mkSimple soundAux) then throwError "an auxiliary name is taken"
  -- controls
  if ← same ``Quot.lift ["v", "u"] liftCI.type then throwError "control: level order"
  if ← same ``Quot.lift liftCI.lparams liftAuxCI.type then throwError "control: the auxiliary type"
  if ← same ``Quot.ind quotCI.lparams quotCI.type then throwError "control: another constant"

/-- The entries of Lean's `Eq`, `Eq.refl` and `Eq.rec`, with whatever kinds. -/
def eqEnv (k₁ k₂ k₃ : Fragment.ConstKind) : Fragment.Env := open Fragment in
  ((Env.empty.add "Eq" ⟨["u_1"], .pi (.sort (.param "u_1")) (.pi (.bvar 0) (.pi (.bvar 1) (.sort .zero))), k₁⟩).add "Eq.refl"
    ⟨["u_1"], .pi (.sort (.param "u_1")) (.pi (.bvar 0) (eqTm (.param "u_1") (.bvar 1) (.bvar 0) (.bvar 0))), k₂⟩).add "Eq.rec"
    ⟨["u", "u_1"], .pi (.sort (.param "u_1")) (.pi (.bvar 0)
      (.pi (.pi (.bvar 1) (.pi (eqTm (.param "u_1") (.bvar 2) (.bvar 1) (.bvar 0)) (.sort (.param "u"))))
        (.pi (.app (.app (.bvar 0) (.bvar 1)) (.app (.app (.const "Eq.refl" [.param "u_1"]) (.bvar 2)) (.bvar 1)))
          (.pi (.bvar 3) (.pi (eqTm (.param "u_1") (.bvar 4) (.bvar 3) (.bvar 0)) (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))))))), k₃⟩

/-- They satisfy the pins. -/
example (k₁ k₂ k₃ : Fragment.ConstKind) : BoundedFragment.EqPins (eqEnv k₁ k₂ k₃) :=
  ⟨⟨"u_1", k₁, rfl⟩, ⟨"u_1", k₂, rfl⟩, ⟨"u", "u_1", k₃, by decide, rfl⟩⟩

-- and they are Lean's
#eval show CoreM Unit from do
  for c in [``Eq, ``Eq.refl, ``Eq.rec] do
    let some ci := (eqEnv .assumed .assumed .assumed).find? c.toString | throwError "{c}: not stored"
    unless ← same c ci.lparams ci.type do throwError "{c}: not Lean's type"

end Meta

/-! ## The hypotheses about level values can be met -/

/-- All level values below `N`, for every constant. -/
def allBelow (N : Nat) : Fragment.Name → List Nat → Prop := fun _ vs => ∀ v ∈ vs, v < N

open Fragment BoundedFragment in
/-- With these every constant of the layer is within the bound, at every bound above `0`: the quotient constants are covered at **all** level values
below it, `Quot.lift.{0, 1}` among them. -/
example (N : Nat) (hN : 0 < N) : (∀ p ∈ quotStores, CIBelow (allBelow N) N p.1 p.2) ∧ CIBelow (allBelow N) N "Quot.sound" soundCI ∧
    EqAdm (allBelow N) ∧ ∀ n, allBelow N "Quot.sound" [n] → allBelow N soundAux [n] := by
  have one : ∀ (c : Name) (ps : List Name) (k : ConstKind) (T : Expr), ps.length = 1 → k.value? = none →
      (∀ nP nM nm nI rules, k ≠ .recursor nP nM nm nI rules) →
      (∀ (φ : Name → Nat) (l : Level), l.eval φ < N → Below (allBelow N) N φ (T.instL ps [l])) → CIBelow (allBelow N) N c ⟨ps, T, k⟩ := by
    intro c ps k T hps hk hr h φ ls hls hadm
    obtain ⟨l, rfl⟩ : ∃ l, ls = [l] := List.length_eq_one_iff.1 (hls.trans hps)
    exact ⟨h φ l (hadm _ (by simp)), fun v hv => (by rw [show ConstInfo.value? _ = k.value? from rfl, hk] at hv; cases hv),
      fun nP nM nm nI rules h' => absurd h' (hr nP nM nm nI rules)⟩
  have q : CIBelow (allBelow N) N "Quot" quotCI := one _ _ _ _ rfl rfl (by intros; simp) fun φ l h => by
    rw [quotTy_instL]; simp [quotTy, h, hN]
  have k : CIBelow (allBelow N) N "Quot.mk" mkCI := one _ _ _ _ rfl rfl (by intros; simp) fun φ l h => by
    rw [mkTy_instL]; simp [mkTy, allBelow, h, hN]
  have i : CIBelow (allBelow N) N "Quot.ind" indCI := one _ _ _ _ rfl rfl (by intros; simp) fun φ l h => by
    rw [indTy_instL]; simp [indTy, allBelow, h, hN]
  have s : ∀ c, CIBelow (allBelow N) N c soundCI := fun c => one _ _ _ _ rfl rfl (by intros; simp) fun φ l h => by
    rw [soundTy_instL]; simp [soundTy, allBelow, h, hN]
  have x : CIBelow (allBelow N) N liftAux liftAuxCI := by
    intro φ ls hls hadm
    match ls, hls with
    | [k, l], _ =>
      have h1 : k.eval φ < N := hadm _ (by simp)
      have h2 : l.eval φ < N := hadm _ (by simp)
      refine ⟨?_, And.intro ?_ ?_⟩
      · show Below _ N φ (liftAuxTy l k)
        simp [liftAuxTy, liftTyTo, liftH, allBelow, h1, h2, hN]
      · intro _ h; cases h
      · intro _ _ _ _ _ h rl hrl
        cases h
        cases List.mem_singleton.1 hrl
        show Below _ N φ (liftRhs l k)
        simp [liftRhs, liftH, allBelow, h1, h2, hN]
  have l : CIBelow (allBelow N) N "Quot.lift" liftCI := by
    intro φ ls hls hadm
    match ls, hls with
    | [l, k], _ =>
      have h1 : k.eval φ < N := hadm _ (by simp)
      have h2 : l.eval φ < N := hadm _ (by simp)
      refine ⟨?_, And.intro ?_ ?_⟩
      · show Below _ N φ (liftTy l k)
        simp [liftTy, liftTyTo, liftH, allBelow, h1, h2, hN]
      · intro v h
        cases h
        show Below _ N φ (.const liftAux [k, l])
        simp [allBelow, h1, h2]
      · intro _ _ _ _ _ h; cases h
  refine ⟨?_, s _, fun v h => ⟨h, ?_⟩, fun n h => h⟩
  · simp only [quotStores, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨q, k, x, l, i, s _⟩
  · intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact hN
    · exact h w hw

/-! ## con-leche's own specification of `Eq` gives the pins -/

/-- Lean's `Eq`, as a specification of con-leche's (parameters and fields last first). -/
def eqBlock (u e : Fragment.Name) : Fragment.IndSpec where
  name := "Eq"
  lparams := [u]
  params := [.bvar 0, .sort (.param u)]
  indices := [.bvar 1]
  sort := .zero
  ctors := [⟨"Eq.refl", [], [.bvar 0]⟩]
  recName := "Eq.rec"
  large := true
  elim := e

/-- Where it is stored whole, `EqPins` holds. -/
example (E : Fragment.Env) (u e : Fragment.Name) (hne : e ≠ u) (h1 : E.find? "Eq" = some (eqBlock u e).indInfo)
    (h2 : E.find? "Eq.refl" = some ((eqBlock u e).ctorInfo ⟨"Eq.refl", [], [.bvar 0]⟩))
    (h3 : E.find? "Eq.rec" = some (eqBlock u e).recInfo) : BoundedFragment.EqPins E :=
  ⟨⟨u, _, h1.trans rfl⟩, ⟨u, _, h2.trans rfl⟩, ⟨e, u, _, hne, h3.trans rfl⟩⟩

/-- info: 'BoundedFragment.model_exists_quot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BoundedFragment.model_exists_quot
/-- info: 'BoundedFragment.no_model_of_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BoundedFragment.no_model_of_direct
/-- info: 'BoundedFragment.recRuleLawN_direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BoundedFragment.recRuleLawN_direct
/-- info: 'BoundedFragment.quot_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BoundedFragment.quot_step
/-- info: 'BoundedFragment.sound_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BoundedFragment.sound_step
/-- info: 'BoundedFragment.lift_computes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BoundedFragment.lift_computes
/-- info: 'BoundedFragment.covered_soundAux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BoundedFragment.covered_soundAux
/-- info: 'Fragment.quot_lift_red' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Fragment.quot_lift_red

end BoundedFragmentTests
