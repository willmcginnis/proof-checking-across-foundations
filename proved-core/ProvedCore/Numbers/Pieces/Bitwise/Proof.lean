/-
SPDX-License-Identifier: MIT OR Apache-2.0
The proof of Statement.lean beside it.
-/
import ProvedCore.Numbers.Pieces.Bitwise.Statement

/-!
# `Nat.bitwise`

`Nat.bitwise f a b` is `WellFounded.Nat.fix F (a, b)`. `bitwise_step` says what one step does, in terms alone; `bitwise_num` is the
arithmetic, by induction on the fuel: the halves of both numbers, and the last bits.
-/

namespace ProvedCore.Numbers

open Fragment

variable [Switch]

variable {env : Env} {Γ : List Expr} {w : LeansVersion}

/-- `if x = true then … else …`, `if x = 0 then … else …`, `a % 2 = 1` as a truth value, and `a / 2`, as the definition writes them. -/
abbrev isT (x : Expr) (T E : Expr) : Expr :=
  app5 (.const "dite" [L1]) cNat (eqBool x fTrue) (app2 (.const "instDecidableEqBool" []) x fTrue) T E
abbrev isZ (x : Expr) (T E : Expr) : Expr :=
  app5 (.const "dite" [L1]) cNat (eqNat x (litE 0)) (app2 (.const "instDecidableEqNat" []) x (litE 0)) T E
abbrev bit (a : Expr) : Expr :=
  app2 (.const "Decidable.decide" []) (eqNat (binOp modN a (litE 2)) (litE 1)) (app2 (.const "instDecidableEqNat" []) (binOp modN a (litE 2)) (litE 1))
abbrev half (a : Expr) : Expr := binOp divN a (litE 2)

/-- `Nat.bitwise f a b` is `fixE F (a, b)`, and one step of `F` at a pair, with recursive call `G`: every decision on the way, and what
each branch gives. Nothing else is kept of `F`. -/
theorem bitwise_step (h : BitwiseOk w env) (f : Expr) :
    ∃ F, (∀ a b, ERed env Γ (app3 (.const "Nat.bitwise" []) f a b) (fixE F (pairE a b))) ∧
    ∀ x a b G, ERed env Γ x (pairE a b) → ∃ T E, ERed env Γ (app2 F x G) (isZ a T E) ∧
      (∀ r, ∃ T1 E1, ERed env Γ (.app T r) (isT (app2 f fFalse fTrue) T1 E1) ∧
        (∀ r, ERed env Γ (.app T1 r) b) ∧ ∀ r, ERed env Γ (.app E1 r) (litE 0)) ∧
      ∀ r, ∃ T2 E2, ERed env Γ (.app E r) (isZ b T2 E2) ∧
        (∀ r, ∃ T3 E3, ERed env Γ (.app T2 r) (isT (app2 f fTrue fFalse) T3 E3) ∧
          (∀ r, ERed env Γ (.app T3 r) a) ∧ ∀ r, ERed env Γ (.app E3 r) (litE 0)) ∧
        ∀ r, ∃ q T4 E4, ERed env Γ (.app E2 r) (isT (app2 f (bit a) (bit b)) T4 E4) ∧
          (∀ r, ERed env Γ (.app T4 r) (binOp addN (binOp addN (app2 G (pairE (half a) (half b)) q) (app2 G (pairE (half a) (half b)) q)) (litE 1))) ∧
          ∀ r, ERed env Γ (.app E4 r) (binOp addN (app2 G (pairE (half a) (half b)) q) (app2 G (pairE (half a) (half b)) q)) := by
  refine ⟨?F, ?u, ?s⟩
  case u =>
    intro a b
    refine .trans (h.bw.red [] rfl [f, a, b] (r := app2 (.const "Nat.bitwise._unary" []) f (pairE a b)) (by inst_eq [bitwiseV])) ?_
    exact h.bwu.red [] rfl [f, pairE a b] (by rw [bitwiseUnaryV]; inst_simp []; rfl)
  case s =>
    intro x a b G hx
    refine ⟨?T, ?E, ?a, ?b, ?c⟩
    case a =>
      refine .trans (ered_beta [x, G] _ (by inst_eq [])) ?_
      refine .trans (ERed.app (pairCases_red h.toPairOk hx) _) ?_
      refine .trans (ered_beta [a, b, G] _ (by inst_eq [])) ?_
      exact .refl
    case b =>
      intro r
      refine ⟨?T1, ?E1, ?a1, ?b1, ?c1⟩
      case a1 => (refine .trans (ered_beta [r] _ (by inst_eq [])) ?_; exact .refl)
      case b1 => exact fun r => ered_beta [r] _ (by inst_eq [])
      case c1 => exact fun r => ered_beta [r] _ (by inst_eq [succChain])
    case c =>
      intro r
      refine ⟨?T2, ?E2, ?a2, ?b2, ?c2⟩
      case a2 => (refine .trans (ered_beta [r] _ (by inst_eq [])) ?_; exact .refl)
      case b2 =>
        intro r
        refine ⟨?T3, ?E3, ?a3, ?b3, ?c3⟩
        case a3 => (refine .trans (ered_beta [r] _ (by inst_eq [])) ?_; exact .refl)
        case b3 => exact fun r => ered_beta [r] _ (by inst_eq [])
        case c3 => exact fun r => ered_beta [r] _ (by inst_eq [succChain])
      case c2 =>
        intro r
        refine ⟨?q, ?T4, ?E4, ?a4, ?b4, ?c4⟩
        case a4 =>
          refine .trans (ered_beta [r] _ (by inst_eq [])) ?_
          refine .trans (ered_zeta _ _ _ (by inst_eq [])) ?_
          refine .trans (ered_zeta _ _ _ (by inst_eq [])) ?_
          refine .trans (ered_zeta _ _ _ (by inst_eq [])) ?_
          refine .trans (ered_zeta _ _ _ (by inst_eq [])) ?_
          refine .trans (ered_zeta _ _ _ (by inst_eq [])) ?_
          exact .refl
        case b4 => exact fun r => ered_beta [r] _ (by inst_eq [addN, divN, succChain])
        case c4 => exact fun r => ered_beta [r] _ (by inst_eq [addN, divN, succChain])

theorem bitwise_num : BitwiseStatement := by
  intro hdiv hmod w env h Γ f g hf a b m n ha hb
  obtain ⟨F, hu, hs⟩ := bitwise_step (Γ := Γ) h f
  have two : ∀ {a : Expr} {m : Nat}, IsNum env Γ a m → IsNum env Γ (half a) (m / 2) := fun ha =>
    .red (binOp_red h.hdiv _ _) (hdiv w env h.toDivOk Γ _ _ _ _ ha (litE_num h.toOfNatOk 2))
  have hbit : ∀ {a : Expr} {m : Nat}, IsNum env Γ a m → ERed env Γ (bit a) (boolE (decide (m % 2 = 1))) := fun ha =>
    decide_natEq h.decide (.red (binOp_red h.hmod _ _) (hmod w env h.toModOk Γ _ _ _ _ ha (litE_num h.toOfNatOk 2))) (litE_num h.toOfNatOk 1)
  have key : ∀ k G, Calls env Γ F k G → ∀ (m n : Nat) (a b r : Expr), m < k → IsNum env Γ a m → IsNum env Γ b n →
      IsNum env Γ (app2 G (pairE a b) r) (Nat.bitwise g m n) := by
    intro k
    induction k with
    | zero => intros; omega
    | succ k ih =>
      intro G hG m n a b r hm ha hb
      obtain ⟨G', hG', h1⟩ := hG (pairE a b) r
      obtain ⟨T, E, h2, hT, hE⟩ := hs (pairE a b) a b G' .refl
      obtain ⟨p, h5⟩ := dite_natEq h.eq (A := cNat) (t := T) (f := E) ha (litE_num h.toOfNatOk 0)
      refine .red (h1.trans (h2.trans h5)) ?_
      rw [Nat.bitwise]
      by_cases hz : m = 0
      · rw [ite_eq_left hz]
        obtain ⟨T1, E1, k1, k2, k3⟩ := hT p
        obtain ⟨p', k4⟩ := dite_boolEq h.eq (A := cNat) (t := T1) (f := E1) (v := true) (hf _ _ false true .refl .refl) .refl
        refine .red (k1.trans k4) ?_
        by_cases hg : g false true = true
        · simp only [hz, hg, ite_true]; exact .red (k2 _) hb
        · simp only [hz, hg, ite_true]; exact .red (k3 _) (litE_num h.toOfNatOk 0)
      · rw [ite_eq_right hz]
        obtain ⟨T2, E2, k1, k2, k3⟩ := hE p
        obtain ⟨p2, k4⟩ := dite_natEq h.eq (A := cNat) (t := T2) (f := E2) hb (litE_num h.toOfNatOk 0)
        refine .red (k1.trans k4) ?_
        by_cases hn : n = 0
        · rw [ite_eq_left hn]
          obtain ⟨T3, E3, l1, l2, l3⟩ := k2 p2
          obtain ⟨p3, l4⟩ := dite_boolEq h.eq (A := cNat) (t := T3) (f := E3) (v := true) (hf _ _ true false .refl .refl) .refl
          refine .red (l1.trans l4) ?_
          by_cases hg : g true false = true
          · simp only [hz, hn, hg, ite_true, ite_false]; exact .red (l2 _) ha
          · simp only [hz, hn, hg, ite_true, ite_false]; exact .red (l3 _) (litE_num h.toOfNatOk 0)
        · rw [ite_eq_right hn]
          obtain ⟨q, T4, E4, l1, l2, l3⟩ := k3 p2
          obtain ⟨p3, l4⟩ := dite_boolEq h.eq (A := cNat) (t := T4) (f := E4) (v := true) (hf _ _ _ _ (hbit ha) (hbit hb)) .refl
          refine .red (l1.trans l4) ?_
          have hr := ih G' hG' (m / 2) (n / 2) _ _ q (by omega) (two ha) (two hb)
          have hrr := IsNum.red (binOp_red h.hadd _ _) (add_num h.toAddOk hr hr)
          by_cases hg : g (decide (m % 2 = 1)) (decide (n % 2 = 1)) = true
          · simp only [hz, hn, hg, ite_true, ite_false]
            exact .red ((l2 _).trans (binOp_red h.hadd _ _)) (add_num h.toAddOk hrr (litE_num h.toOfNatOk 1))
          · simp only [hz, hn, hg, ite_false]
            exact .red (l3 _) hrr
  obtain ⟨G, r, hG, h1⟩ := fix_red h.toFixOk F b ha
  exact .red ((hu a b).trans h1) (key _ G hG _ _ _ _ r (Nat.lt_succ_self m) ha hb)

end ProvedCore.Numbers
