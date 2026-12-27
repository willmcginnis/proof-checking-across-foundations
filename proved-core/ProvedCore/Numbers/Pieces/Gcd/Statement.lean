/-
SPDX-License-Identifier: MIT OR Apache-2.0
The statement. The proof is in Proof.lean beside it.
-/
import ProvedCore.Numbers.Pieces.Fix
import ProvedCore.Numbers.Pieces.Mod.Statement

/-!
# `Nat.gcd` computes the greatest common divisor, by con-leche's rules

**In every environment that stores for `Nat.gcd` the terms of Stored.lean, `Nat.gcd a b` stands for `Nat.gcd m n` whenever `a` stands for `m`
and `b` for `n`**, given `ModStatement`, which this statement assumes: `gcd m n` calls itself at `(n % m, m)`.

`Nat.gcd` is written by well-founded recursion, which Lean compiles to recursion on fuel (Pieces/Fix.lean), so it does compute.

What the words mean. `env` is a table of declarations as con-leche's rules read it. `GcdOk` says which constants it
stores: `IsDef env c ps v`, a definition `c` with level parameters `ps` and value `v`, the value written out in
Numbers/Stored.lean and Numbers/Pieces/Stored.lean from Lean's library. Listed is what computing unfolds; a constant that only a type or a
proof names is not. `IsNum env Γ t k`: the term `t` head-reduces, by con-leche's rules (`Fragment.Red`), to `Nat.succ` of a
term that does so in turn, `k` times, and then to `Nat.zero`; so `t` stands for the number `k`. Every number of a file with a
yes is such a term (`succChain_num`, `numLit_num` in Numbers/Chars.lean). `Γ` is the context: the types of the free variables.

`w` is the version of Lean's library, 4.34.1 or 4.36.0: the operation and all its helpers are the same terms in both, and only
what `≤`, `<` and `=` are decided with differs (Pieces/Decide.lean, `EqOk`). The statement is about both.
-/

namespace ProvedCore.Numbers

open Fragment

variable [Switch]

/-- What the environment stores: `Nat.gcd`, `Nat.gcd._unary` (the same on a pair), `WellFounded.Nat.fix` and what it is made of
(`FixOk`), `%` on `Nat` and its classes. -/
structure GcdOk (w : LeansVersion) (env : Env) : Prop extends ModOk w env, FixOk w env where
  hmod : OpOk modN env
  gu : IsDef env "Nat.gcd._unary" gcdUnaryPs gcdUnaryV
  g : IsDef env "Nat.gcd" gcdPs gcdV

def GcdStatement : Prop :=
  ModStatement → ∀ (w : LeansVersion) (env : Env), GcdOk w env →
    ∀ (Γ : List Expr) (a b : Expr) (m n : Nat), IsNum env Γ a m → IsNum env Γ b n →
      IsNum env Γ (app2 (.const "Nat.gcd" []) a b) (Nat.gcd m n)

end ProvedCore.Numbers
