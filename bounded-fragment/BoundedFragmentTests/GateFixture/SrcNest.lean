/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment. Test fixture of the patch gate, untrusted: a second "upstream"
module with no copy at all, dropped by module in GateFixture/dropped-allowed.txt.
-/
import BoundedFragmentTests.GateFixture.Src

set_option linter.unusedVariables false

namespace GateSrc

universe u

open SetLib

variable {V : Type u}

theorem nestLaw [SetLib V] (n : Nat) : Mem (typeU (V := V) n) (typeU (n + 1)) := univ_mem_succ n

end GateSrc
