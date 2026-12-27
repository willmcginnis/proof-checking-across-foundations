/-
SPDX-License-Identifier: MIT OR Apache-2.0
The statement. The proof is in Proof.lean beside it.
-/
import ProvedCore.Numbers.Pieces.Bitwise.Statement

/-!
# `Nat.lor` computes, by con-leche's rules

**In every environment that stores for `Nat.lor` the terms of Stored.lean, `Nat.lor a b` stands for `Nat.lor m n` whenever `a` stands for
`m` and `b` for `n`**, given `BitwiseStatement` and what that assumes (`DivStatement`, `ModStatement`), which this
statement assumes.

What the words mean. `env` is a table of declarations as con-leche's rules read it. `LorOk` says which constants it
stores: `IsDef env c ps v`, a definition `c` with level parameters `ps` and value `v`, the value written out in
Numbers/Stored.lean and Numbers/Pieces/Stored.lean from Lean's library. Listed is what computing unfolds; a constant that only a type or a
proof names is not. `IsNum env Γ t k`: the term `t` head-reduces, by con-leche's rules (`Fragment.Red`), to `Nat.succ` of a
term that does so in turn, `k` times, and then to `Nat.zero`; so `t` stands for the number `k`. Every number of a file with a
yes is such a term (`succChain_num`, `numLit_num` in Numbers/Chars.lean). `Γ` is the context: the types of the free variables.

`w` is the version of Lean's library, 4.34.1 or 4.36.0: the operation and all its helpers are the same terms in both, and only
what `≤`, `<` and `=` are decided with differs (Pieces/Decide.lean, `DecideOk`). The statement is about both.
-/

namespace ProvedCore.Numbers

open Fragment

variable [Switch]

/-- What the environment stores: `Nat.lor`, which is `Nat.bitwise Bool.or`, `Bool.or`, and `Nat.bitwise` with what it is made of. -/
structure LorOk (w : LeansVersion) (env : Env) : Prop extends BitwiseOk w env where
  bor : IsDef env "Bool.or" boolOrPs boolOrV
  lor : IsDef env "Nat.lor" lorPs lorV

def LorStatement : Prop :=
  DivStatement → ModStatement → BitwiseStatement → ∀ (w : LeansVersion) (env : Env), LorOk w env →
    ∀ (Γ : List Expr) (a b : Expr) (m n : Nat), IsNum env Γ a m → IsNum env Γ b n →
      IsNum env Γ (app2 (.const "Nat.lor" []) a b) (Nat.lor m n)

end ProvedCore.Numbers
