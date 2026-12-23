/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
New in link 0.6.0: con-leche's judgments survive a growing environment. It imports only core packages (no Mathlib).
-/
import Fragment.ModularModel
import Fragment.ScopeOfInfer

/-!
# The judgments in a larger environment

con-leche checks a declaration in the environment of the declarations before it. To speak of it in the environment a file
ends in, the judgments are carried over: reduction, definitional equality and inference only ever ask that a constant is
stored, so they hold in every environment that stores at least the same constants.
-/

namespace BoundedFragmentLink

open Fragment

/-- `env'` stores every constant `env` stores, as it is. -/
def Grows (env env' : Env) : Prop := ∀ c ci, env.find? c = some ci → env'.find? c = some ci

variable [LevelOracle] {env env' : Env}

/-- One case of the induction below: the constructor `t` again, its premises from the hypotheses, a stored constant from
`g`. -/
local macro "again" g:ident t:ident : tactic =>
  `(tactic| (apply $t <;> first | assumption | exact $g _ _ (by assumption)))

/-- A recursion on the five judgments at once: each constructor is applied again. -/
local macro "grow" g:ident : tactic => `(tactic| (intros; first
  | exact .refl | exact .beta | exact .zeta | exact .sort
  | again $g Red.trans | again $g Red.appFn | again $g Red.delta | again $g Red.iota | again $g Red.iotaProp
  | again $g Red.iotaNested | again $g Red.iotaSlot | again $g Red.iotaNestedSlot | again $g Red.iotaStrict
  | again $g Red.iotaNestedStrict | again $g Red.iotaK
  | again $g DefEq.symm | again $g DefEq.redL | again $g DefEq.sort | again $g DefEq.const | again $g DefEq.pi
  | again $g DefEq.lam | again $g DefEq.lamProp | again $g DefEq.lamConst | again $g DefEq.etaProp | again $g DefEq.appIn
  | again $g DefEq.app | again $g DefEq.eta | again $g DefEq.proofIrrel | again $g DefEq.lams
  | again $g DefEqLams.inner | again $g DefEqLams.outer
  | again $g DefEqIn.of | again $g DefEqIn.symm | again $g DefEqIn.lam | again $g DefEqIn.eta
  | again $g Infer.bvar | again $g Infer.const | again $g Infer.pi | again $g Infer.lam | again $g Infer.app
  | again $g Infer.letE))

set_option maxHeartbeats 4000000 in
/-- Reduction survives a growing environment. -/
theorem Grows.red (g : Grows env env') {Γ : List Expr} {a b : Expr} (h : Red env Γ a b) : Red env' Γ a b := by
  refine Red.rec (motive_1 := fun Γ a b _ => Red env' Γ a b) (motive_2 := fun Γ a b _ => DefEq env' Γ a b)
    (motive_3 := fun Γ a b _ => DefEqLams env' Γ a b) (motive_4 := fun Γ T a b _ => DefEqIn env' Γ T a b)
    (motive_5 := fun Γ a b _ => Infer env' Γ a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> grow g

set_option maxHeartbeats 4000000 in
/-- Definitional equality survives a growing environment. -/
theorem Grows.defEq (g : Grows env env') {Γ : List Expr} {a b : Expr} (h : DefEq env Γ a b) : DefEq env' Γ a b := by
  refine DefEq.rec (motive_1 := fun Γ a b _ => Red env' Γ a b) (motive_2 := fun Γ a b _ => DefEq env' Γ a b)
    (motive_3 := fun Γ a b _ => DefEqLams env' Γ a b) (motive_4 := fun Γ T a b _ => DefEqIn env' Γ T a b)
    (motive_5 := fun Γ a b _ => Infer env' Γ a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> grow g

set_option maxHeartbeats 4000000 in
/-- Inference survives a growing environment. -/
theorem Grows.infer (g : Grows env env') {Γ : List Expr} {a b : Expr} (h : Infer env Γ a b) : Infer env' Γ a b := by
  refine Infer.rec (motive_1 := fun Γ a b _ => Red env' Γ a b) (motive_2 := fun Γ a b _ => DefEq env' Γ a b)
    (motive_3 := fun Γ a b _ => DefEqLams env' Γ a b) (motive_4 := fun Γ T a b _ => DefEqIn env' Γ T a b)
    (motive_5 := fun Γ a b _ => Infer env' Γ a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> grow g

/-- The environment a checked list ends in stores what each earlier environment stored. -/
theorem grows_applyAll {E : Env} {ds : List Decl} (hc : Checks E ds) : Grows E (applyAll ds E) :=
  fun _ _ h => hc.find?_context h

/-- A checked list, cut in two. -/
theorem checks_append {E : Env} : ∀ {ds es : List Decl}, Checks E (ds ++ es) → Checks E ds ∧ Checks (applyAll ds E) es
  | [], _, h => ⟨.nil, h⟩
  | _ :: _, _, .cons hd h => ⟨.cons hd (checks_append h).1, (checks_append h).2⟩

omit [LevelOracle] in
theorem applyAll_append : ∀ (ds es : List Decl) (E : Env), applyAll (ds ++ es) E = applyAll es (applyAll ds E)
  | [], _, _ => rfl
  | d :: ds, es, E => applyAll_append ds es (d.apply E)

end BoundedFragmentLink
