/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment. New: test fixture of the patch gate (gate 0.4.0),
untrusted: an "upstream" module that is NOT a source module of the fixture's config (as upstream's
Fragment.Level or Fragment.Expr are not copied), holding class-free helpers. The target must reuse them by
import; a target-prefix constant of the same suffix anywhere (GateFixture/TgtBelowShadow.lean, control U)
is a shadow the gate's name mapping would send them to (the SHADOW check).
-/
set_option linter.unusedVariables false

namespace GateSrc

/-- A class-free helper outside the source modules (stand-in for upstream's `valOf`). -/
def valOf (φ : String → Nat) (n : String) : Nat := φ n

/-- A theorem about it (its target-prefix namesake in GateFixture/TgtBelow.lean is a SHADOW WARN). -/
theorem valOf_eq (φ : String → Nat) (n : String) : valOf φ n = φ n := rfl

end GateSrc
