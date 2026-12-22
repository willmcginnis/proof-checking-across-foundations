/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment. New: test fixture of the patch gate (gate
0.8.0), untrusted: a target-prefix module that NO other module imports, holding a shadow of a class-free
upstream definition (`GateTgt.valOf` of `GateSrc.valOf`, as control U's). Without an inventory the gate cannot see it (the
twin's run); with one the driver imports it and the SHADOW check FAILS (run inv-OR), and a driver that leaves it out is a
GATE-ERROR (run inv-NL).
-/
import BoundedFragmentTests.GateFixture.Src

set_option linter.unusedVariables false

namespace GateTgt

/-- A definition of another value under the suffix of `GateSrc.valOf`. -/
def valOf (φ : String → Nat) (n : String) : Nat := φ n + 1

end GateTgt
