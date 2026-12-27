/-
SPDX-License-Identifier: MIT OR Apache-2.0
The proof of Statement.lean beside it.
-/
import ProvedCore.Numbers.Pieces.ShiftLeft.Statement

/-!
# `Nat.shiftLeft`

A structural recursion on the second argument, as `Nat.sub`'s (`sub_num`): `m <<< (n + 1) = (2 * m) <<< n`.
-/

namespace ProvedCore.Numbers

open Fragment

variable [Switch]

variable {env : Env} {Γ : List Expr}

theorem shiftLeftF_zero (h : ShiftLeftOk env) {b x a : Expr} (hb : ERed env Γ b cZ) :
    ERed env Γ (app3 (.const "Nat.shiftLeft._f" []) b x a) a := by
  refine .trans (h.slf.red [] rfl [b, x, a] (by inst_eq [shiftLeftFV])) ?_
  refine .trans (ERed.app (h.shm.red [L1] rfl [_, _, _, _, _] (by inst_eq [shiftMatchV, shiftMatchPs])) _) ?_
  refine .trans (ERed.app (casesOn_zero h.toCasesOk hb) _) ?_
  exact ered_beta [_, _] _ (by inst_simp [])

theorem shiftLeftF_succ (h : ShiftLeftOk env) {b b' x a : Expr} (hb : ERed env Γ b (cS b')) :
    ERed env Γ (app3 (.const "Nat.shiftLeft._f" []) b x a) (.app (recCall cNat b' x) (binOp mulN (litE 2) a)) := by
  refine .trans (h.slf.red [] rfl [b, x, a] (by inst_eq [shiftLeftFV])) ?_
  refine .trans (ERed.app (h.shm.red [L1] rfl [_, _, _, _, _] (by inst_eq [shiftMatchV, shiftMatchPs])) _) ?_
  refine .trans (ERed.app (casesOn_succ h.toCasesOk hb) _) ?_
  refine .trans (ERed.app (ered_beta [_] _ (by inst_eq [])) _) ?_
  exact ered_beta [_, _, _] _ (by inst_simp [mulN, succChain])

theorem shiftLeft_reaches (h : ShiftLeftOk env) {b : Expr} {n : Nat} (hb : IsNum env Γ b n) :
    ∀ {X a : Expr} {m : Nat}, Reaches env Γ cNat (.const "Nat.shiftLeft._f" []) b X → IsNum env Γ a m →
      IsNum env Γ (.app X a) (Nat.shiftLeft m n) := by
  induction hb with
  | zero hb => intro X a m hX ha; exact .red (.trans (ERed.app (hX.zero hb) a) (shiftLeftF_zero h .refl)) ha
  | @succ b b' n hb _ ih =>
    intro X a m hX ha
    exact .red (.trans (ERed.app (hX.succ _ hb) a) (shiftLeftF_succ h .refl)) (ih (Reaches.recCall h.toRecOk _ _ _)
      (.red (binOp_red h.hmul _ _) (mul_num h.toMulOk (litE_num h.toOfNatOk 2) ha)))

theorem shiftLeft_num : ShiftLeftStatement := fun _ h _ a b _ _ ha hb =>
  .red (h.sl.red [] rfl [a, b] (by inst_eq [shiftLeftV])) (shiftLeft_reaches h hb (Reaches.brecOn h.toRecOk _ _ _) ha)

end ProvedCore.Numbers
