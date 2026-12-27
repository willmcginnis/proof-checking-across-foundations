/-
SPDX-License-Identifier: MIT OR Apache-2.0
The statement. The proof is in Proof.lean beside it.
-/
import ProvedCore.Numbers.Pieces.Bitwise.Statement

/-!
# `Nat.xor` computes, by con-leche's rules

**In every environment that stores for `Nat.xor` the terms of Stored.lean, `Nat.xor a b` stands for `Nat.xor m n` whenever `a` stands for
`m` and `b` for `n`**, given `BitwiseStatement` and what that assumes (`DivStatement`, `ModStatement`), which this
statement assumes.

What the words mean. `env` is a table of declarations as con-leche's rules read it. `XorOk` says which constants it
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

/-- What the environment stores: `Nat.xor`, which is `Nat.bitwise bne`, `bne` on `Bool` (`Bool.not` of the `BEq` that comes from `Bool.decEq`), and
`Nat.bitwise` with what it is made of. -/
structure XorOk (w : LeansVersion) (env : Env) : Prop extends BitwiseOk w env where
  beind : IsInd env "BEq" beqCIPs 1 beqCSort
  bemk : IsConst env "BEq.mk" beqCIPs beqCC0T
  berec : IsRec env "BEq.rec" beqCRPs beqCRT 1 1 [("BEq.mk", 1, beqCR0)]
  bebeq : IsDef env "BEq.beq" beqBeqPs beqBeqV
  beinst : IsDef env "instBEqOfDecidableEq" instBEqDecPs instBEqDecV
  bnot : IsDef env "Bool.not" boolNotPs boolNotV
  bne : IsDef env "bne" bnePs bneV
  xor : IsDef env "Nat.xor" xorPs xorV

def XorStatement : Prop :=
  DivStatement → ModStatement → BitwiseStatement → ∀ (w : LeansVersion) (env : Env), XorOk w env →
    ∀ (Γ : List Expr) (a b : Expr) (m n : Nat), IsNum env Γ a m → IsNum env Γ b n →
      IsNum env Γ (app2 (.const "Nat.xor" []) a b) (Nat.xor m n)

end ProvedCore.Numbers
