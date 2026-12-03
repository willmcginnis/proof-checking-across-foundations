-- derivation-certificates: TWIN of CorruptAxiom.lean (must compile)
-- a corrupted axiom instance: ✱2·02's add (¬p) q with q changed to p (the twin keeps q); every line computes and only the last line is not the goal, so a checker that did not compare the last line with the goal accepts it (lib_lastAnyGoal)
-- EXPECT: proved that the proposition
-- Run with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import DerivCertTests.Mocks
open DerivCert DerivCertTests

def lib : List Entry := [e_t2_01, { e_t2_02 with steps := [.add (.neg (.var 0)) (.var 1)] }]
theorem lib_lastAnyGoal : Mocks.checkP Mocks.lastAnyGoal lib = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem lib_checks : check lib = true := by decide +kernel
-- MUST-FAIL-END
