/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the small checker, 0.4.0 (2026-12-03): Nat literals read as terms.
-/
import Fragment.Syntax

/-!
# Nat literals, read as constructor terms

The fragment's terms have no literal node, so the reader (`Read.exprTerms`)
reads a Nat literal `n` as a term built from the file's `Nat` constants
(proved-core's
`ProvedCore/NatLit.lean` has the same three definitions, with proofs):

* `n ≤ 256`: `Nat.succ` applied `n` times to `Nat.zero`, which is Lean's
  kernel's own meaning of a literal;
* `n > 256`: `Nat.add (Nat.mul 257 q) r` with `q = n / 257` read the same
  way and `r = n % 257`, `257` and `r` as `succ` chains.

**Outside the trusted path, as the projection rewrite is**: the terms it
produces are checked like any other. What stays a reading obligation is
that the file's `Nat.zero`, `Nat.succ`, `Nat.add`, `Nat.mul` are zero,
successor, addition and multiplication; for `n ≤ 256` only the first two
occur. A literal above 256 in a file that does not declare `Nat.add` and
`Nat.mul` before it is declined before translation (`Read.largeLitGuard`).
Since 0.4.1 a file with any Nat literal is read only when its `Nat` (the
closure of `Nat.zero` and `Nat.succ`) and each Nat operation of the
pinned list (`NatArith.natOpNames`) it declares (`Nat.add` and `Nat.mul` among them), with every
declaration they use, are exactly the definitions the reading is pinned to
(`NatArith.lean`, `NatPin.lean`: Lean 4.34.1's, as they occur in the
String-kept first subject and the swapped slice of all 28 propositions of ✱9); otherwise it is declined
after translation. So the obligation is discharged by identity with those
definitions: what remains is that Lean 4.34.1's `Nat`, `Nat.add` and
`Nat.mul` are the numbers, `+` and `*`, a fact about Lean's library, not
checked here.
-/

namespace Checker.NatLit

open Fragment

/-- The largest literal read as a `succ` chain. -/
def natLitSmall : Nat := 256

/-- `Nat.succ` applied `n` times to `Nat.zero`. -/
def natSuccChain : Nat → Expr
  | 0 => .const "Nat.zero" []
  | n + 1 => .app (.const "Nat.succ" []) (natSuccChain n)

/-- The term a Nat literal is read as (see the module docstring); the
text of proved-core 0.5.0's `ProvedCore.natLitTerm`. -/
def natLitTerm (n : Nat) : Expr :=
  if _h : natLitSmall < n then
    .app (.app (.const "Nat.add" []) (.app (.app (.const "Nat.mul" []) (natSuccChain (natLitSmall + 1)))
      (natLitTerm (n / (natLitSmall + 1))))) (natSuccChain (n % (natLitSmall + 1)))
  else natSuccChain n
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by unfold natLitSmall; omega)

end Checker.NatLit
