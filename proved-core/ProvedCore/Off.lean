/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.15.0 (2026-12-24): the three questions that the check of an inductive block asks. Until 0.14.4 they stood at the end of Typing.lean.
-/
import ProvedCore.Typing

/-!
# Types and sorts by con-leche's own rules, for the check of a block

The declaration and block checks ask about con-leche's terms, the ones the fragment's judgements for them name. These three convert (`Tm.lean`) and give the fact about the terms asked.

(0.15.0) They work the answer out with the switch off (`Switch.off`: no structure eta) and hand it on in con-leche's rules (`Switch/Contains.lean`). An inductive type is always checked so.
-/

namespace ProvedCore

open Fragment


/-- A type of `e` in `Γ`, as the core's term. (0.9.2) What is converted is charged (`chargeNodes`): a block's check asks once for each field, with all the
fields before it. -/
def inferE (env : PEnv) (n : Nat) (Γ : List Expr) (e : Expr) :
    CM env.env {T : Tm // ∀ o : LevelOracle, @Infer o env.env Γ e T.toExpr} := do
  chargeNodes (e :: Γ)
  let G := toCtx env.pool Γ
  let t := toTm env.pool e
  let ⟨T, hT⟩ ← infer env n G.1 t.1
  pure ⟨T, fun o => by have h := Sw.infer_to_fragment rfl (hT o); rw [G.2, t.2] at h; exact h⟩

/-- The level of the type `A` in `Γ`. -/
def sortOfE (env : PEnv) (n : Nat) (Γ : List Expr) (A : Expr) :
    CM env.env {u : Level // ∃ s : Expr, (∀ o : LevelOracle, @Infer o env.env Γ A s) ∧
      ∀ o : LevelOracle, @Red o env.env Γ s (.sort u)} := do
  chargeNodes (A :: Γ)
  let G := toCtx env.pool Γ
  let t := toTm env.pool A
  let ⟨u, hu⟩ ← sortOf env n G.1 t.1
  pure ⟨u.l, by
    obtain ⟨s, h1, h2⟩ := hu
    exact ⟨s.toExpr, fun o => by have h := Sw.infer_to_fragment rfl (h1 o); rw [G.2, t.2] at h; exact h,
      fun o => by have h := Sw.red_to_fragment rfl (h2 o); rw [G.2] at h; exact h⟩⟩

/-- (0.9.2) The level of the type that stands at place `i` of a context `G`, in what is left of `G` after it: what a block's check asks of each field
and of each binder of a field, `G` converted once for all of them (until 0.9.1 once for each). -/
def sortInCtx (env : PEnv) (n : Nat) (G : Ctx) (i : Nat) (A : Expr) (hA : G.toExprs[i]? = some A) :
    CM env.env {u : Level // ∃ s : Expr, (∀ o : LevelOracle, @Infer o env.env (G.toExprs.drop (i + 1)) A s) ∧
      ∀ o : LevelOracle, @Red o env.env (G.toExprs.drop (i + 1)) s (.sort u)} := do
  chargePast i
  match h : G.at? i with
  | ⟨some t, ht⟩ =>
    let ⟨u, hu⟩ ← sortOf env n (G.drop (i + 1)) t
    pure ⟨u.l, by
      have e : t.toExpr = A := Option.some.inj ((ht.symm.trans hA : some t.toExpr = some A))
      obtain ⟨s, h1, h2⟩ := hu
      exact ⟨s.toExpr, fun o => by have h := Sw.infer_to_fragment rfl (h1 o); rw [Ctx.toExprs_drop, e] at h; exact h,
        fun o => by have h := Sw.red_to_fragment rfl (h2 o); rw [Ctx.toExprs_drop] at h; exact h⟩⟩
  | ⟨none, ht⟩ => absurd (ht.symm.trans hA) (by simp)

/-- With the switch off, a reduction found by the core is one by con-leche's rules. -/
theorem DerRed.to_fragment {env : Env} {Γ : List Expr} {a b : Expr} (h : DerRed env Γ a b) (o : LevelOracle) : @Red o env Γ a b := Sw.red_to_fragment rfl (h o)

/-- And so is an equality. -/
theorem DerEq.to_fragment {env : Env} {Γ : List Expr} {a b : Expr} (h : DerEq env Γ a b) (o : LevelOracle) : @DefEq o env Γ a b := Sw.defEq_to_fragment rfl (h o)

end ProvedCore
