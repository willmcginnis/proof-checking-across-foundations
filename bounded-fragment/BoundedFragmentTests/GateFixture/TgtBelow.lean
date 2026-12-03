/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment. New: test fixture of the patch gate (gate 0.4.0),
untrusted: a target-prefix module that is NOT a target module of the fixture's config (as
BoundedFragment/Below.lean and Census.lean are not copies), imported by GateFixture/Tgt.lean (the line
marked `CTL:below_import`). Twin: it holds a V-free helper with no upstream namesake and one theorem that
shares an upstream theorem's suffix (a SHADOW WARN); gate 0.5.0 added a second such theorem,
`classFree_succ`, whose namesake lies in a source module (DIFFERS WARN and SHADOW WARN). Controls U and V import
GateFixture/TgtBelowShadow.lean and GateFixture/TgtBelowCopy.lean instead: this file plus one shadowing
definition each; control Z imports GateFixture/TgtBelowShadowDef.lean: this file with `classFree_succ` a
definition (a FAIL).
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

end GateTgt
