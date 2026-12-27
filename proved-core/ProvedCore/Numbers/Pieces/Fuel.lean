/-
SPDX-License-Identifier: MIT OR Apache-2.0
Shared by the files on eight operations on numbers, `Nat.div` to `Nat.xor`.
-/
import ProvedCore.Numbers.Chars

/-!
# Recursion on fuel, as `Nat.div.go` and `Nat.modCore.go` are compiled

Both are structural recursions on a number `fuel`, with the motive `fun fuel => (x : Nat) → x < fuel → Nat`. The steps are those
of Rec.lean (`goR_succ`, `brecOn_succ`), at this motive.
-/

namespace ProvedCore.Numbers

open Fragment

variable [Switch]

/-- The motive of the recursion on fuel. -/
abbrev fuelM : Expr := .lam cNat (.pi cNat (.pi (ltE (.bvar 0) (.bvar 1)) cNat))
/-- The recursive call, as the compiled definition writes it. -/
abbrev fuelCall (a R : Expr) : Expr :=
  pprodRec (.imax L1 (.imax .zero L1)) L1 Lm (.app fuelM a) (belowR fuelM a)
    (.lam (pprod (.app fuelM a) (belowR fuelM a)) (.app fuelM (a.liftN 1)))
    (.lam (.app fuelM a) (.lam (belowR fuelM (a.liftN 1)) (.bvar 1))) R

end ProvedCore.Numbers
