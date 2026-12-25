/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance.
-/
import KernelAcceptance.Rules
import Fragment.ModularModel
import Fragment.ScopeOfInfer

/-!
# A derivation kept for later records

What was derived in the environment of some records holds in that of more. So the producer writes a longer derivation about closed terms as a theorem of its own, and
uses it again in later records: `C.ext`, `QA.ext`, `JA.ext`. The three inductions repeat `bounded-fragment/link/BoundedFragmentLink/EnvGrows.lean` (that package needs Mathlib, this
one does not).
-/

namespace KernelAcceptance

open Fragment

section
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
theorem Grown.red (g : Ext env env') {Γ : List Expr} {a b : Expr} (h : Red env Γ a b) : Red env' Γ a b := by
  refine Red.rec (motive_1 := fun Γ a b _ => Red env' Γ a b) (motive_2 := fun Γ a b _ => DefEq env' Γ a b)
    (motive_3 := fun Γ a b _ => DefEqLams env' Γ a b) (motive_4 := fun Γ T a b _ => DefEqIn env' Γ T a b)
    (motive_5 := fun Γ a b _ => Infer env' Γ a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> grow g

set_option maxHeartbeats 4000000 in
/-- Definitional equality survives a growing environment. -/
theorem Grown.defEq (g : Ext env env') {Γ : List Expr} {a b : Expr} (h : DefEq env Γ a b) : DefEq env' Γ a b := by
  refine DefEq.rec (motive_1 := fun Γ a b _ => Red env' Γ a b) (motive_2 := fun Γ a b _ => DefEq env' Γ a b)
    (motive_3 := fun Γ a b _ => DefEqLams env' Γ a b) (motive_4 := fun Γ T a b _ => DefEqIn env' Γ T a b)
    (motive_5 := fun Γ a b _ => Infer env' Γ a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> grow g

set_option maxHeartbeats 4000000 in
/-- Inference survives a growing environment. -/
theorem Grown.infer (g : Ext env env') {Γ : List Expr} {a b : Expr} (h : Infer env Γ a b) : Infer env' Γ a b := by
  refine Infer.rec (motive_1 := fun Γ a b _ => Red env' Γ a b) (motive_2 := fun Γ a b _ => DefEq env' Γ a b)
    (motive_3 := fun Γ a b _ => DefEqLams env' Γ a b) (motive_4 := fun Γ T a b _ => DefEqIn env' Γ T a b)
    (motive_5 := fun Γ a b _ => Infer env' Γ a b) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h <;> grow g

end

/-- `Q` in every context: for closed terms. -/
def QA (E : Env) (a b : Expr) : Prop := ∀ Γ, Q E Γ a b
/-- `J` in every context: for a closed term. -/
def JA (E : Env) (e T : Expr) : Prop := ∀ Γ, J E Γ e T

theorem C.ext (E E' : Env) (a b : Expr) (g : Ext E E') (h : C E a b) : C E' a b := fun Γ o => @Grown.red o E E' g Γ a b (h Γ o)
theorem QA.ext (E E' : Env) (a b : Expr) (g : Ext E E') (h : QA E a b) : QA E' a b := fun Γ o => @Grown.defEq o E E' g Γ a b (h Γ o)
theorem JA.ext (E E' : Env) (e T : Expr) (g : Ext E E') (h : JA E e T) : JA E' e T := fun Γ o => @Grown.infer o E E' g Γ e T (h Γ o)
theorem QA.at (E : Env) (Γ : List Expr) (a b : Expr) (h : QA E a b) : Q E Γ a b := h Γ
theorem JA.at (E : Env) (Γ : List Expr) (e T : Expr) (h : JA E e T) : J E Γ e T := h Γ

end KernelAcceptance
