/-
SPDX-License-Identifier: MIT OR Apache-2.0
The proof of Statement.lean beside it.
-/
import ProvedCore.Numbers.Pieces.Gcd.Statement

/-!
# `Nat.gcd`

`Nat.gcd a b` is `WellFounded.Nat.fix F (a, b)` (`gcd_shape`); by induction on the fuel, with `gcd m n = gcd (n % m) m` for `m ≠ 0`.
-/

namespace ProvedCore.Numbers

open Fragment

variable [Switch]

variable {env : Env} {Γ : List Expr} {w : LeansVersion}

/-- `Nat.gcd a b` is `fixE F (a, b)`, and `F` at a pair, with recursive call `G`, decides `a = 0`: `b`, or `G (b % a, a) _`. -/
theorem gcd_shape (h : GcdOk w env) : ∃ F, (∀ a b, ERed env Γ (app2 (.const "Nat.gcd" []) a b) (fixE F (pairE a b))) ∧
    ∀ x a b G, ERed env Γ x (pairE a b) → ∃ T E, ERed env Γ (app2 F x G)
        (app5 (.const "dite" [L1]) cNat (eqNat a (litE 0)) (app2 (.const "instDecidableEqNat" []) a (litE 0)) T E) ∧
      (∀ r, ERed env Γ (.app T r) b) ∧ ∀ r, ∃ q, ERed env Γ (.app E r) (app2 G (pairE (binOp modN b a) a) q) := by
  refine ⟨?F, ?u, ?s⟩
  case u =>
    intro a b
    refine .trans (h.g.red [] rfl [a, b] (r := .app (.const "Nat.gcd._unary" []) (pairE a b)) (by inst_eq [gcdV])) ?_
    exact h.gu.red [] rfl [pairE a b] (by rw [gcdUnaryV]; inst_simp []; rfl)
  case s =>
    intro x a b G hx
    refine ⟨?T, ?E, ?a, ?b, ?c⟩
    case a =>
      refine .trans (ered_beta [x, G] _ (by inst_eq [])) ?_
      refine .trans (ERed.app (pairCases_red h.toPairOk hx) _) ?_
      refine .trans (ered_beta [a, b, G] _ (by inst_eq [])) ?_
      exact .refl
    case b => exact fun r => ered_beta [r] _ (by inst_eq [])
    case c => exact fun r => ⟨_, ered_beta [r] _ (by inst_eq [modN])⟩

theorem gcd_num : GcdStatement := by
  intro hmod w env h Γ a b m n ha hb
  obtain ⟨F, hu, hs⟩ := gcd_shape (Γ := Γ) h
  have key : ∀ k G, Calls env Γ F k G → ∀ (m n : Nat) (a b r : Expr), m < k → IsNum env Γ a m → IsNum env Γ b n →
      IsNum env Γ (app2 G (pairE a b) r) (Nat.gcd m n) := by
    intro k
    induction k with
    | zero => intros; omega
    | succ k ih =>
      intro G hG m n a b r hm ha hb
      obtain ⟨G', hG', h1⟩ := hG (pairE a b) r
      obtain ⟨T, E, h2, h3, h4⟩ := hs (pairE a b) a b G' .refl
      obtain ⟨p, h5⟩ := dite_natEq h.eq (A := cNat) (t := T) (f := E) ha (litE_num h.toOfNatOk 0)
      refine .red (h1.trans (h2.trans h5)) ?_
      by_cases hz : m = 0
      · rw [ite_eq_left hz]; subst hz; rw [Nat.gcd_zero_left]; exact .red (h3 p) hb
      · rw [ite_eq_right hz]
        obtain ⟨q, h6⟩ := h4 p
        refine .red h6 ?_
        rw [Nat.gcd_rec]
        have : n % m < m := Nat.mod_lt _ (by omega)
        exact ih G' hG' _ _ _ _ q (by omega) (.red (binOp_red h.hmod _ _) (hmod w env h.toModOk Γ b a n m hb ha)) ha
  obtain ⟨G, r, hG, h1⟩ := fix_red h.toFixOk F b ha
  exact .red ((hu a b).trans h1) (key _ G hG _ _ _ _ r (Nat.lt_succ_self m) ha hb)

end ProvedCore.Numbers
