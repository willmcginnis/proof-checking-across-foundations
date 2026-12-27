/-
SPDX-License-Identifier: MIT OR Apache-2.0
The proof of Statement.lean beside it.
-/
import ProvedCore.Numbers.Pieces.ShiftRight.Statement

/-!
# `Nat.shiftRight`

A structural recursion on the second argument, as `Nat.mul`'s (`mul_num`): `m >>> (n + 1) = (m >>> n) / 2`, the division by `DivStatement`.
-/

namespace ProvedCore.Numbers

open Fragment

variable [Switch]

variable {env : Env} {Γ : List Expr} {w : LeansVersion}

theorem shiftRightF_zero (h : ShiftRightOk w env) {b x a : Expr} (hb : ERed env Γ b cZ) :
    ERed env Γ (app3 (.const "Nat.shiftRight._f" []) b x a) a := by
  refine .trans (h.srf.red [] rfl [b, x, a] (by inst_eq [shiftRightFV])) ?_
  refine .trans (ERed.app (h.shm.red [L1] rfl [_, _, _, _, _] (by inst_eq [shiftMatchV, shiftMatchPs])) _) ?_
  refine .trans (ERed.app (casesOn_zero h.toCasesOk hb) _) ?_
  exact ered_beta [_, _] _ (by inst_simp [])

theorem shiftRightF_succ (h : ShiftRightOk w env) {b b' x a : Expr} (hb : ERed env Γ b (cS b')) :
    ERed env Γ (app3 (.const "Nat.shiftRight._f" []) b x a) (binOp divN (.app (recCall cNat b' x) a) (litE 2)) := by
  refine .trans (h.srf.red [] rfl [b, x, a] (by inst_eq [shiftRightFV])) ?_
  refine .trans (ERed.app (h.shm.red [L1] rfl [_, _, _, _, _] (by inst_eq [shiftMatchV, shiftMatchPs])) _) ?_
  refine .trans (ERed.app (casesOn_succ h.toCasesOk hb) _) ?_
  refine .trans (ERed.app (ered_beta [_] _ (by inst_eq [])) _) ?_
  exact ered_beta [_, _, _] _ (by inst_simp [divN, succChain])

theorem shiftRight_reaches (hd : DivStatement) (h : ShiftRightOk w env) {b : Expr} {n : Nat} (hb : IsNum env Γ b n) :
    ∀ {X a : Expr} {m : Nat}, Reaches env Γ cNat (.const "Nat.shiftRight._f" []) b X → IsNum env Γ a m →
      IsNum env Γ (.app X a) (Nat.shiftRight m n) := by
  induction hb with
  | zero hb => intro X a m hX ha; exact .red (.trans (ERed.app (hX.zero hb) a) (shiftRightF_zero h .refl)) ha
  | @succ b b' n hb _ ih =>
    intro X a m hX ha
    exact .red (.trans (ERed.app (hX.succ _ hb) a) (shiftRightF_succ h .refl)) (.red (binOp_red h.hdiv _ _)
      (hd w env h.toDivOk Γ _ _ _ _ (ih (Reaches.recCall h.toRecOk _ _ _) ha) (litE_num h.toOfNatOk 2)))

theorem shiftRight_num : ShiftRightStatement := fun hd _ _ h _ a b _ _ ha hb =>
  .red (h.sr.red [] rfl [a, b] (by inst_eq [shiftRightV])) (shiftRight_reaches hd h hb (Reaches.brecOn h.toRecOk _ _ _) ha)

end ProvedCore.Numbers
