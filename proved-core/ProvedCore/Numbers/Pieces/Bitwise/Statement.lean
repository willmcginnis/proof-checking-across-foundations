/-
SPDX-License-Identifier: MIT OR Apache-2.0
The statement. The proof is in Proof.lean beside it.
-/
import ProvedCore.Numbers.Pieces.Fix
import ProvedCore.Numbers.Pieces.Div.Statement
import ProvedCore.Numbers.Pieces.Mod.Statement

/-!
# `Nat.bitwise` computes any operation on bits, by con-leche's rules

`Nat.land`, `Nat.lor` and `Nat.xor` are `Nat.bitwise f` for three functions `f` on truth values. This is what the three share.

**In every environment that stores for `Nat.bitwise` the terms of Stored.lean: if the term `f` computes the function `g` on truth values, then
`Nat.bitwise f a b` stands for `Nat.bitwise g m n` whenever `a` stands for `m` and `b` for `n`**, given
`DivStatement` and `ModStatement`, which this statement assumes: a step halves both numbers and looks at their last bits.

`Nat.bitwise` is written by well-founded recursion, which Lean compiles to recursion on fuel (Pieces/Fix.lean), so it does compute.

What the words mean. `env` is a table of declarations as con-leche's rules read it. `BitwiseOk` says which constants it
stores: `IsDef env c ps v`, a definition `c` with level parameters `ps` and value `v`, the value written out in
Numbers/Stored.lean and Numbers/Pieces/Stored.lean from Lean's library. Listed is what computing unfolds; a constant that only a type or a
proof names is not. `IsNum env Γ t k`: the term `t` head-reduces, by con-leche's rules (`Fragment.Red`), to `Nat.succ` of a
term that does so in turn, `k` times, and then to `Nat.zero`; so `t` stands for the number `k`. Every number of a file with a
yes is such a term (`succChain_num`, `numLit_num` in Numbers/Chars.lean). `Γ` is the context: the types of the free variables.
`boolE v` is `Bool.true` or `Bool.false`, `ERed` head reduction by con-leche's rules.

`w` is the version of Lean's library, 4.34.1 or 4.36.0: the operation and all its helpers are the same terms in both, and only
what `≤`, `<` and `=` are decided with differs (Pieces/Decide.lean, `DecideOk`). The statement is about both.
-/

namespace ProvedCore.Numbers

open Fragment

variable [Switch]

/-- What the environment stores: `Nat.bitwise`, `Nat.bitwise._unary` (the same on a pair), `WellFounded.Nat.fix` and what it is
made of (`FixOk`), `/` and `%` on `Nat` and their classes, `Decidable.decide`. -/
structure BitwiseOk (w : LeansVersion) (env : Env) : Prop extends DivOk w env, ModOk w env, FixOk w env where
  decide : DecideOk w env
  hdiv : OpOk divN env
  hmod : OpOk modN env
  bwu : IsDef env "Nat.bitwise._unary" bitwiseUnaryPs bitwiseUnaryV
  bw : IsDef env "Nat.bitwise" bitwisePs bitwiseV

/-- The term `f` computes the function `g` on truth values. -/
def ComputesBool (env : Env) (Γ : List Expr) (f : Expr) (g : Bool → Bool → Bool) : Prop :=
  ∀ (x y : Expr) (u v : Bool), ERed env Γ x (boolE u) → ERed env Γ y (boolE v) → ERed env Γ (app2 f x y) (boolE (g u v))

def BitwiseStatement : Prop :=
  DivStatement → ModStatement → ∀ (w : LeansVersion) (env : Env), BitwiseOk w env →
    ∀ (Γ : List Expr) (f : Expr) (g : Bool → Bool → Bool), ComputesBool env Γ f g →
      ∀ (a b : Expr) (m n : Nat), IsNum env Γ a m → IsNum env Γ b n →
        IsNum env Γ (app3 (.const "Nat.bitwise" []) f a b) (Nat.bitwise g m n)

end ProvedCore.Numbers
