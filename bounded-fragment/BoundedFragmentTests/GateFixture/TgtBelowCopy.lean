/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment. New: test fixture of the patch gate (gate 0.4.0),
untrusted: control V's module, GateFixture/TgtBelow.lean plus ONE definition, `GateTgt.Spec.nest`, a copy
of the class-free `GateSrc.Spec.nest` (a source module's) placed outside the target modules. It is
compared (it read IDENTICAL until gate 0.6.0, which reads a def against a projection as DIFFERS), but a
class-free upstream constant must be reused by import, and a copy
outside the target modules is the place a review found unreported: the gate must read
`SHADOW GateTgt.Spec.nest FAIL`.
-/
import BoundedFragmentTests.GateFixture.Src

set_option linter.unusedVariables false

namespace GateTgt

/-- A V-free helper with no upstream namesake (as `BoundedFragment.Below`'s are): not reported. -/
def belowNat (n : Nat) (N : Nat) : Prop := n < N

/-- A theorem sharing the suffix of `GateSrc.valOf_eq` (outside the source modules): `SHADOW … WARN`. -/
theorem valOf_eq (φ : String → Nat) (n : String) : GateSrc.valOf φ n = φ n := rfl

/-- (gate 0.5.0) A theorem namesake of the class-free source theorem `GateSrc.classFree_succ`, with another
statement, outside the target modules (as `BoundedFragment.lookup_zip_map` in Census.lean): `DIFFERS … WARN`
and `SHADOW … WARN`. -/
theorem classFree_succ (n : Nat) : GateSrc.classFree n = 1 + n := by unfold GateSrc.classFree; omega

/-- The copy (control V): upstream's projection's type, outside the target modules. -/
def Spec.nest (S : GateSrc.Spec) : Option Nat := S.nest

end GateTgt
