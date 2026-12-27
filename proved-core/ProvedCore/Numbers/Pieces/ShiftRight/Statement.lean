/-
SPDX-License-Identifier: MIT OR Apache-2.0
The statement. The proof is in Proof.lean beside it.
-/
import ProvedCore.Numbers.Pieces.Div.Statement

/-!
# `Nat.shiftRight` computes the shift, by con-leche's rules

**In every environment that stores for `Nat.shiftRight` the terms of Stored.lean, `Nat.shiftRight a b` stands for `Nat.shiftRight m n`
(`m / 2 ^ n`) whenever `a` stands for `m` and `b` for `n`**, given `DivStatement`, which this statement
assumes: one step halves by `Nat.div`.

What the words mean. `env` is a table of declarations as con-leche's rules read it. `ShiftRightOk` says which constants it
stores: `IsDef env c ps v`, a definition `c` with level parameters `ps` and value `v`, the value written out in
Numbers/Stored.lean and Numbers/Pieces/Stored.lean from Lean's library. Listed is what computing unfolds; a constant that only a type or a
proof names is not. `IsNum env Γ t k`: the term `t` head-reduces, by con-leche's rules (`Fragment.Red`), to `Nat.succ` of a
term that does so in turn, `k` times, and then to `Nat.zero`; so `t` stands for the number `k`. Every number of a file with a
yes is such a term (`succChain_num`, `numLit_num` in Numbers/Chars.lean). `Γ` is the context: the types of the free variables.

`w` is the version of Lean's library, 4.34.1 or 4.36.0: the operation and all its helpers are the same terms in both, and only
what `≤`, `<` and `=` are decided with differs (Pieces/Decide.lean, `LeOk`). The statement is about both.
-/

namespace ProvedCore.Numbers

open Fragment

variable [Switch]

/-- What the environment stores: `Nat.shiftRight`, a structural recursion on its second argument, and `n / 2` on `Nat`. The match
is `Nat.shiftLeft`'s, which Lean shares. -/
structure ShiftRightOk (w : LeansVersion) (env : Env) : Prop extends DivOk w env where
  hdiv : OpOk divN env
  shm : IsDef env "Nat.shiftLeft.match_1" shiftMatchPs shiftMatchV
  srf : IsDef env "Nat.shiftRight._f" shiftRightFPs shiftRightFV
  sr : IsDef env "Nat.shiftRight" shiftRightPs shiftRightV

def ShiftRightStatement : Prop :=
  DivStatement → ∀ (w : LeansVersion) (env : Env), ShiftRightOk w env →
    ∀ (Γ : List Expr) (a b : Expr) (m n : Nat), IsNum env Γ a m → IsNum env Γ b n →
      IsNum env Γ (app2 (.const "Nat.shiftRight" []) a b) (Nat.shiftRight m n)

end ProvedCore.Numbers
