/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment. New: test fixture of the patch gate (gate 0.5.0),
untrusted: control Z's module, GateFixture/TgtBelow.lean with its `classFree_succ` a DEFINITION, not a
theorem. The class-free source theorem `GateSrc.classFree_succ` then has a non-theorem namesake outside the
target modules: the WARN of gate 0.5.0 (a theorem namesake of another statement,
as `BoundedFragment.lookup_zip_map` in Census.lean) does not reach it; the gate must read
`DIFFERS GateSrc.classFree_succ … FAIL not listed` and `SHADOW GateTgt.classFree_succ FAIL`.
-/
import BoundedFragmentTests.GateFixture.Src

set_option linter.unusedVariables false

namespace GateTgt

/-- A V-free helper with no upstream namesake (as `BoundedFragment.Below`'s are): not reported. -/
def belowNat (n : Nat) (N : Nat) : Prop := n < N

/-- A theorem sharing the suffix of `GateSrc.valOf_eq` (outside the source modules): `SHADOW … WARN`. -/
theorem valOf_eq (φ : String → Nat) (n : String) : GateSrc.valOf φ n = φ n := rfl

/-- The shadow (control Z): a definition under the suffix of the class-free source theorem. -/
def classFree_succ (n : Nat) : Nat := n + 2

end GateTgt
