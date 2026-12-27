/-
SPDX-License-Identifier: MIT OR Apache-2.0
The statement. The proof is in Proof.lean beside it.
-/
import ProvedCore.Numbers.Pieces.Classes

/-!
# `Nat.shiftLeft` computes the shift, by con-leche's rules

**In every environment that stores for `Nat.shiftLeft` the terms of Stored.lean, `Nat.shiftLeft a b` stands for `Nat.shiftLeft m n` (`m * 2 ^ n`)
whenever `a` stands for `m` and `b` for `n`.** Nothing is decided here, so Lean 4.34.1 and 4.36.0 store the same terms.

What the words mean. `env` is a table of declarations as con-leche's rules read it. `ShiftLeftOk` says which constants it
stores: `IsDef env c ps v`, a definition `c` with level parameters `ps` and value `v`, the value written out in
Numbers/Stored.lean and Numbers/Pieces/Stored.lean from Lean's library. Listed is what computing unfolds; a constant that only a type or a
proof names is not. `IsNum env Γ t k`: the term `t` head-reduces, by con-leche's rules (`Fragment.Red`), to `Nat.succ` of a
term that does so in turn, `k` times, and then to `Nat.zero`; so `t` stands for the number `k`. Every number of a file with a
yes is such a term (`succChain_num`, `numLit_num` in Numbers/Chars.lean). `Γ` is the context: the types of the free variables.

-/

namespace ProvedCore.Numbers

open Fragment

variable [Switch]

/-- What the environment stores: `Nat.shiftLeft`, a structural recursion on its second argument, and `2 * n` on `Nat`. -/
structure ShiftLeftOk (env : Env) : Prop extends MulOk env where
  hmul : OpOk mulN env
  shm : IsDef env "Nat.shiftLeft.match_1" shiftMatchPs shiftMatchV
  slf : IsDef env "Nat.shiftLeft._f" shiftLeftFPs shiftLeftFV
  sl : IsDef env "Nat.shiftLeft" shiftLeftPs shiftLeftV

def ShiftLeftStatement : Prop :=
  ∀ (env : Env), ShiftLeftOk env →
    ∀ (Γ : List Expr) (a b : Expr) (m n : Nat), IsNum env Γ a m → IsNum env Γ b n →
      IsNum env Γ (app2 (.const "Nat.shiftLeft" []) a b) (Nat.shiftLeft m n)

end ProvedCore.Numbers
