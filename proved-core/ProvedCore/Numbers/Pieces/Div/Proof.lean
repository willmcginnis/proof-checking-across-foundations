/-
SPDX-License-Identifier: MIT OR Apache-2.0
The proof of Statement.lean beside it.
-/
import ProvedCore.Numbers.Pieces.Div.Statement
import ProvedCore.Numbers.Pieces.Fuel

/-!
# `Nat.div`

`Nat.div a b` is `0` when `b` is `0`, else `Nat.div.go` with fuel `a + 1`. One step of that decides `b ≤ x` (`divF_dite`), and the
recursion goes by induction on the fuel (`divGo_num`): `m / n = (m - n) / n + 1` when `0 < n` and `n ≤ m`.
-/

namespace ProvedCore.Numbers

open Fragment

variable [Switch]

variable {env : Env} {Γ : List Expr} {w : LeansVersion}

/-- The step function of `Nat.div.go`, at the divisor `y`. -/
abbrev divF (y hy : Expr) : Expr := app2 (.const "Nat.div.go._f" []) y hy

/-- One step, up to the decision: the two branches `T` and `E` are found by unification, and only what they do is kept. -/
theorem divF_dite (h : DivOk w env) {y hy e e' R x p : Expr} (he : ERed env Γ e (cS e')) :
    ∃ T E, ERed env Γ (app4 (divF y hy) e R x p) (app5 (.const "dite" [L1]) cNat (leE y x) (app2 (.const "Nat.decLe" []) y x) T E) ∧
      (∀ r, ∃ q, ERed env Γ (.app T r) (binOp addN (app2 (fuelCall e' R) (binOp subN x y) q) (litE 1))) ∧
      ∀ r, ERed env Γ (.app E r) (litE 0) := by
  refine ⟨?T, ?E, ?a, ?b, ?c⟩
  case a =>
    refine .trans (h.dgf.red [] rfl [y, hy, e, R, x, p] (by inst_eq [divGoFV])) ?_
    refine .trans (ERed.app (h.dgm.red [L1] rfl [_, _, _, _, _] (by inst_eq [divGoMatchV, divGoMatchPs])) _) ?_
    refine .trans (ERed.app (ERed.app (casesOn_succ h.toCasesOk he) _) _) ?_
    refine .trans (ered_beta [_, _, _] _ (by inst_eq [])) ?_
    refine .trans (ered_beta [_, _, _] _ (by inst_eq [])) ?_
    exact .refl
  case b => exact fun r => ⟨_, ered_beta [r] _ (by inst_eq [addN, subN, succChain])⟩
  case c => exact fun r => ered_beta [r] _ (by inst_eq [succChain])

/-- The recursion, by induction on the fuel: `X` is the recursive call at the fuel `e`, or `Nat.brecOn` itself. -/
theorem divGo_num (h : DivOk w env) {y hy : Expr} {n : Nat} (hn : 0 < n) (hy' : IsNum env Γ y n) {e : Expr} {f : Nat} (he : IsNum env Γ e f) :
    ∀ {X x p : Expr} {m : Nat}, m < f → IsNum env Γ x m →
      (∀ a', ERed env Γ e (cS a') → ERed env Γ X (app2 (divF y hy) (cS a') (goR fuelM (divF y hy) a'))) →
      IsNum env Γ (app2 X x p) (m / n) := by
  induction he with
  | zero _ => intro X x p m hm; omega
  | @succ e e' f he _ ih =>
    intro X x p m hm hx hX
    obtain ⟨T, E, h1, h2, h3⟩ := divF_dite (Γ := Γ) h (y := y) (hy := hy) (e := cS e') (R := goR fuelM (divF y hy) e') (x := x) (p := p) .refl
    obtain ⟨r, h4⟩ := dite_le h.dec (A := cNat) (t := T) (f := E) hy' hx
    refine .red (.trans (ERed.app (ERed.app (hX _ he) x) p) (.trans h1 h4)) ?_
    by_cases hle : n ≤ m
    · rw [ite_eq_left hle, Nat.div_eq_sub_div hn hle]
      obtain ⟨q, h5⟩ := h2 r
      refine .red (.trans h5 (binOp_red h.hadd _ _)) (add_num h.toAddOk ?_ (litE_num h.toOfNatOk 1))
      refine ih (by omega) (.red (binOp_red h.hsub _ _) (sub_num h.toSubOk hx hy')) ?_
      intro a' ha'
      exact goR_succ h.toRecOk (by simp) (by simp) .refl rfl .refl ha'
    · rw [ite_eq_right hle, Nat.div_eq_of_lt (by omega)]
      exact .red (h3 r) (litE_num h.toOfNatOk 0)

theorem div_num : DivStatement := by
  intro w env h Γ a b m n ha hb
  refine .red (h.div.red [] rfl [a, b] (r := app5 (.const "dite" [L1]) cNat (ltE (litE 0) b) (app2 (.const "Nat.decLt" []) (litE 0) b)
    (.lam (ltE (litE 0) b) (app5 (.const "Nat.div.go" []) (b.liftN 1) (.bvar 0) (cS (a.liftN 1)) (a.liftN 1)
      (.app (.const "Nat.lt_succ_self" []) (a.liftN 1)))) (.lam (notE (ltE (litE 0) b)) (litE 0))) (by inst_eq [divV, succChain])) ?_
  obtain ⟨r, h1⟩ := dite_lt (Γ := Γ) h.dec (A := cNat) (t := (.lam (ltE (litE 0) b) (app5 (.const "Nat.div.go" []) (b.liftN 1) (.bvar 0) (cS (a.liftN 1)) (a.liftN 1)
      (.app (.const "Nat.lt_succ_self" []) (a.liftN 1))))) (f := (.lam (notE (ltE (litE 0) b)) (litE 0))) (litE_num h.toOfNatOk 0) hb
  refine .red h1 ?_
  by_cases hn : 0 < n
  · rw [ite_eq_left hn]
    refine .red (ered_beta [r] _ (by inst_eq [])) ?_
    refine .red (h.dgo.red [] rfl [_, _, _, _, _] (by inst_eq [divGoV])) ?_
    exact divGo_num h hn hb (.succ .refl ha) (Nat.lt_succ_self m) ha fun _ => brecOn_succ h.toRecOk
  · rw [ite_eq_right hn, show n = 0 by omega, Nat.div_zero]
    exact .red (ered_beta [r] _ (by inst_eq [])) (litE_num h.toOfNatOk 0)

end ProvedCore.Numbers
