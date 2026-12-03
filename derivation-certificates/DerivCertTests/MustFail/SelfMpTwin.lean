-- derivation-certificates: TWIN of SelfMp.lean (must compile)
-- a reference to the line itself: an entry with premises p ⊃ p and p and goal p whose line 2 is mp 2 0, itself as the minor premise and the identity implication of line 0 as the major; the assignment [p ⊃ p, p, p] makes every line what its step computes (lib_assign), so resolving the self-reference is all it would take (the twin's line 2 is mp 1 0)
-- EXPECT: proved that the proposition
-- Run with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import DerivCertTests.Mocks
open DerivCert DerivCertTests

def lib : List Entry :=
  [{ name := "test.selfMp", hyps := [Formula.imp (.var 0) (.var 0), .var 0], goal := .var 0,
     steps := [.hyp 0, .hyp 1, .mp 1 0] }]
theorem lib_assign : Mocks.checkAssign [[Formula.imp (.var 0) (.var 0), .var 0, .var 0]] lib = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem lib_checks : check lib = true := by decide +kernel
-- MUST-FAIL-END
