/-
SPDX-License-Identifier: MIT OR Apache-2.0
The proof of Statement.lean beside it.
-/
import ProvedCore.Numbers.Pieces.Lor.Statement

/-!
# `Nat.lor`: `Nat.bitwise` at `Bool.or`
-/

namespace ProvedCore.Numbers

open Fragment

variable [Switch]

variable {env : Env} {Γ : List Expr}

theorem lor_num : LorStatement := by
  intro hd hm hb w env h Γ a b m n ha hb'
  refine .red (h.lor.red [] rfl [a, b] (r := app3 (.const "Nat.bitwise" []) (.const "Bool.or" []) a b) (by inst_eq [lorV])) ?_
  refine hb hd hm w env h.toBitwiseOk Γ _ Bool.or ?_ a b m n ha hb'
  intro x y u v hx hy
  refine .trans (h.bor.red [] rfl [x, y] (by inst_eq [boolOrV])) ?_
  refine .trans (boolRec_red h.decide.eq.ite.le.bool hx) ?_
  cases u
  · exact hy
  · exact .refl

end ProvedCore.Numbers
