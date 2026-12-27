/-
SPDX-License-Identifier: MIT OR Apache-2.0
The proof of Statement.lean beside it.
-/
import ProvedCore.Numbers.Pieces.Mod.Statement
import ProvedCore.Numbers.Pieces.Fuel

/-!
# `Nat.mod`

`Nat.mod 0 b` is `0`, and `Nat.mod (n + 1) b` is `Nat.modCore (n + 1) b` when `b ≤ n + 1`, else `n + 1`. `Nat.modCore` is `Nat.div`'s
recursion with other branches: `m % n = (m - n) % n` when `n ≤ m`, else `m`.
-/

namespace ProvedCore.Numbers

open Fragment

variable [Switch]

variable {env : Env} {Γ : List Expr} {w : LeansVersion}

/-- The step function of `Nat.modCore.go`, at the divisor `y`. -/
abbrev modF (y hy : Expr) : Expr := app2 (.const "Nat.modCore.go._f" []) y hy

/-- One step, up to the decision, as `divF_dite`. -/
theorem modF_dite (h : ModOk w env) {y hy e e' R x p : Expr} (he : ERed env Γ e (cS e')) :
    ∃ T E, ERed env Γ (app4 (modF y hy) e R x p) (app5 (.const "dite" [L1]) cNat (leE y x) (app2 (.const "Nat.decLe" []) y x) T E) ∧
      (∀ r, ∃ q, ERed env Γ (.app T r) (app2 (fuelCall e' R) (binOp subN x y) q)) ∧
      ∀ r, ERed env Γ (.app E r) x := by
  refine ⟨?T, ?E, ?a, ?b, ?c⟩
  case a =>
    refine .trans (h.mgf.red [] rfl [y, hy, e, R, x, p] (by inst_eq [modGoFV])) ?_
    refine .trans (ERed.app (h.dgm.red [L1] rfl [_, _, _, _, _] (by inst_eq [divGoMatchV, divGoMatchPs])) _) ?_
    refine .trans (ERed.app (ERed.app (casesOn_succ h.toCasesOk he) _) _) ?_
    refine .trans (ered_beta [_, _, _] _ (by inst_eq [])) ?_
    refine .trans (ered_beta [_, _, _] _ (by inst_eq [])) ?_
    exact .refl
  case b => exact fun r => ⟨_, ered_beta [r] _ (by inst_eq [subN])⟩
  case c => exact fun r => ered_beta [r] _ (by inst_eq [])

/-- The recursion, by induction on the fuel: `X` is the recursive call at the fuel `e`, or `Nat.brecOn` itself. -/
theorem modGo_num (h : ModOk w env) {y hy : Expr} {n : Nat} (hn : 0 < n) (hy' : IsNum env Γ y n) {e : Expr} {f : Nat} (he : IsNum env Γ e f) :
    ∀ {X x p : Expr} {m : Nat}, m < f → IsNum env Γ x m →
      (∀ a', ERed env Γ e (cS a') → ERed env Γ X (app2 (modF y hy) (cS a') (goR fuelM (modF y hy) a'))) →
      IsNum env Γ (app2 X x p) (m % n) := by
  induction he with
  | zero _ => intro X x p m hm; omega
  | @succ e e' f he _ ih =>
    intro X x p m hm hx hX
    obtain ⟨T, E, h1, h2, h3⟩ := modF_dite (Γ := Γ) h (y := y) (hy := hy) (e := cS e') (R := goR fuelM (modF y hy) e') (x := x) (p := p) .refl
    obtain ⟨r, h4⟩ := dite_le h.ite.le (A := cNat) (t := T) (f := E) hy' hx
    refine .red (.trans (ERed.app (ERed.app (hX _ he) x) p) (.trans h1 h4)) ?_
    by_cases hle : n ≤ m
    · rw [ite_eq_left hle, Nat.mod_eq_sub_mod hle]
      obtain ⟨q, h5⟩ := h2 r
      refine .red h5 ?_
      refine ih (by omega) (.red (binOp_red h.hsub _ _) (sub_num h.toSubOk hx hy')) ?_
      intro a' ha'
      exact goR_succ h.toRecOk (by simp) (by simp) .refl rfl .refl ha'
    · rw [ite_eq_right hle, Nat.mod_eq_of_lt (by omega)]
      exact .red (h3 r) hx

theorem modCore_num (h : ModOk w env) {a b : Expr} {m n : Nat} (ha : IsNum env Γ a m) (hb : IsNum env Γ b n) :
    IsNum env Γ (app2 (.const "Nat.modCore" []) a b) (m % n) := by
  have : ∃ T E, ERed env Γ (app2 (.const "Nat.modCore" []) a b)
      (app5 (.const "dite" [L1]) cNat (ltE (litE 0) b) (app2 (.const "Nat.decLt" []) (litE 0) b) T E) ∧
      (∀ r, ∃ q, ERed env Γ (.app T r) (app5 (.const "Nat.modCore.go" []) b r (cS a) a q)) ∧ ∀ r, ERed env Γ (.app E r) a := by
    refine ⟨?T, ?E, ?a, ?b, ?c⟩
    case a => (refine .trans (h.mcore.red [] rfl [a, b] (by inst_eq [modCoreV])) ?_; exact .refl)
    case b => exact fun r => ⟨_, ered_beta [r] _ (by inst_eq [])⟩
    case c => exact fun r => ered_beta [r] _ (by inst_eq [])
  obtain ⟨T, E, h1, h2, h3⟩ := this
  obtain ⟨r, h4⟩ := dite_lt (Γ := Γ) h.ite.le (A := cNat) (t := T) (f := E) (litE_num h.toOfNatOk 0) hb
  refine .red (h1.trans h4) ?_
  by_cases hn : 0 < n
  · rw [ite_eq_left hn]
    obtain ⟨q, h5⟩ := h2 r
    refine .red h5 (.red (h.mgo.red [] rfl [_, _, _, _, _] (by inst_eq [modGoV])) ?_)
    exact modGo_num h hn hb (.succ .refl ha) (Nat.lt_succ_self m) ha fun _ => brecOn_succ h.toRecOk
  · rw [ite_eq_right hn, show n = 0 by omega, Nat.mod_zero]
    exact .red (h3 r) ha

theorem mod_num : ModStatement := by
  intro w env h Γ a b m n ha hb
  refine .red (h.mod.red [] rfl [a, b] (by inst_eq [modV])) ?_
  refine .red (h.mm.red [L1] rfl [_, _, _, _, _] (by inst_eq [modMatchV, modMatchPs])) ?_
  cases ha with
  | zero ha =>
    rw [Nat.zero_mod]
    exact .red (casesOn_zero h.toCasesOk ha) (.red (ered_beta [_] _ (r := litE 0) (by inst_eq [succChain])) (litE_num h.toOfNatOk 0))
  | @succ _ a' m ha hm =>
    refine .red (casesOn_succ h.toCasesOk ha) (.red (ered_beta [_] _ (by inst_eq [])) ?_)
    refine .red (ered_beta [_, _, _, _] _ (r := app5 (.const "ite" [L1]) cNat (leE b (cS a')) (app2 (.const "Nat.decLe" []) b (cS a'))
      (app2 (.const "Nat.modCore" []) (cS a') b) (cS a')) (by inst_eq [])) ?_
    have hs : IsNum env Γ (cS a') (m + 1) := .succ .refl hm
    refine .red (ite_le h.ite hb hs) ?_
    by_cases hle : n ≤ m + 1
    · rw [ite_eq_left hle]; exact modCore_num h hs hb
    · rw [ite_eq_right hle, Nat.mod_eq_of_lt (by omega)]; exact hs

end ProvedCore.Numbers
