-- derivation-certificates: TWIN of WrongGoal.lean (must compile)
-- a wrong goal: ✱2·02 with p and q exchanged in the goal only (the twin's goal is ✱2·02's); only the last-line comparison rejects it (lib_lastAnyGoal)
-- EXPECT: proved that the proposition
-- Run with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import DerivCertTests.Mocks
open DerivCert DerivCertTests

def lib : List Entry := [{ e_t2_02 with goal := Formula.imp (.var 1) (Formula.imp (.var 0) (.var 1)) }]
theorem lib_lastAnyGoal : Mocks.checkP Mocks.lastAnyGoal lib = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem lib_checks : check lib = true := by decide +kernel
-- MUST-FAIL-END
