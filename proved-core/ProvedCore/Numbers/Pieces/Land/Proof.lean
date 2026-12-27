/-
SPDX-License-Identifier: MIT OR Apache-2.0
The proof of Statement.lean beside it.
-/
import ProvedCore.Numbers.Pieces.Land.Statement

/-!
# `Nat.land`: `Nat.bitwise` at `Bool.and`
-/

namespace ProvedCore.Numbers

open Fragment

variable [Switch]

variable {env : Env} {Γ : List Expr}

theorem land_num : LandStatement := by
  intro hd hm hb w env h Γ a b m n ha hb'
  refine .red (h.land.red [] rfl [a, b] (r := app3 (.const "Nat.bitwise" []) (.const "Bool.and" []) a b) (by inst_eq [landV])) ?_
  refine hb hd hm w env h.toBitwiseOk Γ _ Bool.and ?_ a b m n ha hb'
  intro x y u v hx hy
  refine .trans (h.band.red [] rfl [x, y] (by inst_eq [boolAndV])) ?_
  refine .trans (boolRec_red h.decide.eq.ite.le.bool hx) ?_
  cases u
  · exact .refl
  · exact hy

end ProvedCore.Numbers
