/-
SPDX-License-Identifier: MIT OR Apache-2.0
The statement. The proof is in Proof.lean beside it.
-/
import ProvedCore.Numbers.Pieces.Decide
import ProvedCore.Numbers.Pieces.Classes

/-!
# `Nat.mod` computes the remainder, by con-leche's rules

**In every environment that stores for `Nat.mod` the terms of Stored.lean, `Nat.mod a b` stands for `m % n` whenever `a` stands for `m` and
`b` for `n`** (`m % 0 = m`, as in Lean).

What the words mean. `env` is a table of declarations as con-leche's rules read it. `ModOk` says which constants it
stores: `IsDef env c ps v`, a definition `c` with level parameters `ps` and value `v`, the value written out in
Numbers/Stored.lean and Numbers/Pieces/Stored.lean from Lean's library. Listed is what computing unfolds; a constant that only a type or a
proof names is not. `IsNum env Γ t k`: the term `t` head-reduces, by con-leche's rules (`Fragment.Red`), to `Nat.succ` of a
term that does so in turn, `k` times, and then to `Nat.zero`; so `t` stands for the number `k`. Every number of a file with a
yes is such a term (`succChain_num`, `numLit_num` in Numbers/Chars.lean). `Γ` is the context: the types of the free variables.

`w` is the version of Lean's library, 4.34.1 or 4.36.0: the operation and all its helpers are the same terms in both, and only
what `≤`, `<` and `=` are decided with differs (Pieces/Decide.lean, `IteOk`). The statement is about both.
-/

namespace ProvedCore.Numbers

open Fragment

variable [Switch]

/-- What the environment stores: `Nat.mod`, `Nat.modCore`, its recursion on fuel, and what they are computed with (`-` on `Nat`
and its classes, the literal 0, `ite` and `dite` on `≤` and `<`). `Nat.div.go.match_1` is the match of both recursions. -/
structure ModOk (w : LeansVersion) (env : Env) : Prop extends SubOk env where
  ite : IteOk w env
  hsub : OpOk subN env
  dgm : IsDef env "Nat.div.go.match_1" divGoMatchPs divGoMatchV
  mm : IsDef env "Nat.mod.match_1" modMatchPs modMatchV
  mgf : IsDef env "Nat.modCore.go._f" modGoFPs modGoFV
  mgo : IsDef env "Nat.modCore.go" modGoPs modGoV
  mcore : IsDef env "Nat.modCore" modCorePs modCoreV
  mod : IsDef env "Nat.mod" modPs modV

def ModStatement : Prop :=
  ∀ (w : LeansVersion) (env : Env), ModOk w env →
    ∀ (Γ : List Expr) (a b : Expr) (m n : Nat), IsNum env Γ a m → IsNum env Γ b n →
      IsNum env Γ (app2 (.const "Nat.mod" []) a b) (m % n)

end ProvedCore.Numbers
