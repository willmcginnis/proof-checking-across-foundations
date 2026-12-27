/-
SPDX-License-Identifier: MIT OR Apache-2.0
Shared by the files on eight operations on numbers, `Nat.div` to `Nat.xor`.
-/
import ProvedCore.Numbers.Pieces.Div.Proof
import ProvedCore.Numbers.Pieces.Mod.Proof
import ProvedCore.Numbers.Pieces.Gcd.Proof
import ProvedCore.Numbers.Pieces.ShiftLeft.Proof
import ProvedCore.Numbers.Pieces.ShiftRight.Proof
import ProvedCore.Numbers.Pieces.Land.Proof
import ProvedCore.Numbers.Pieces.Lor.Proof
import ProvedCore.Numbers.Pieces.Xor.Proof
import ProvedCore.Numbers.Pieces.Bitwise.Proof

/-!
# The eight operations, with no assumption left

The theorems put together: what one assumes of another is filled in, and the result has the shape of `add_num`,
`sub_num`, `mul_num`, `pow_num` (Ops.lean), which the core reads through `NumOp` (Eval.lean). KernelOps.lean uses them.
-/

namespace ProvedCore.Numbers

open Fragment

variable [Switch]

variable {w : LeansVersion} {env : Env} {Γ : List Expr} {a b : Expr} {m n : Nat}

theorem natDiv_num (h : DivOk w env) (ha : IsNum env Γ a m) (hb : IsNum env Γ b n) :
    IsNum env Γ (app2 (.const "Nat.div" []) a b) (m / n) := div_num w env h Γ a b m n ha hb
theorem natMod_num (h : ModOk w env) (ha : IsNum env Γ a m) (hb : IsNum env Γ b n) :
    IsNum env Γ (app2 (.const "Nat.mod" []) a b) (m % n) := mod_num w env h Γ a b m n ha hb
theorem natGcd_num (h : GcdOk w env) (ha : IsNum env Γ a m) (hb : IsNum env Γ b n) :
    IsNum env Γ (app2 (.const "Nat.gcd" []) a b) (Nat.gcd m n) := gcd_num mod_num w env h Γ a b m n ha hb
theorem natShiftLeft_num (h : ShiftLeftOk env) (ha : IsNum env Γ a m) (hb : IsNum env Γ b n) :
    IsNum env Γ (app2 (.const "Nat.shiftLeft" []) a b) (Nat.shiftLeft m n) := shiftLeft_num env h Γ a b m n ha hb
theorem natShiftRight_num (h : ShiftRightOk w env) (ha : IsNum env Γ a m) (hb : IsNum env Γ b n) :
    IsNum env Γ (app2 (.const "Nat.shiftRight" []) a b) (Nat.shiftRight m n) := shiftRight_num div_num w env h Γ a b m n ha hb
theorem natLand_num (h : LandOk w env) (ha : IsNum env Γ a m) (hb : IsNum env Γ b n) :
    IsNum env Γ (app2 (.const "Nat.land" []) a b) (Nat.land m n) := land_num div_num mod_num bitwise_num w env h Γ a b m n ha hb
theorem natLor_num (h : LorOk w env) (ha : IsNum env Γ a m) (hb : IsNum env Γ b n) :
    IsNum env Γ (app2 (.const "Nat.lor" []) a b) (Nat.lor m n) := lor_num div_num mod_num bitwise_num w env h Γ a b m n ha hb
theorem natXor_num (h : XorOk w env) (ha : IsNum env Γ a m) (hb : IsNum env Γ b n) :
    IsNum env Γ (app2 (.const "Nat.xor" []) a b) (Nat.xor m n) := xor_num div_num mod_num bitwise_num w env h Γ a b m n ha hb

end ProvedCore.Numbers
