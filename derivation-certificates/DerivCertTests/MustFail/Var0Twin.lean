-- derivation-certificates: TWIN of Var0.lean (must compile)
-- an entry with no premises claiming var 0 (the twin claims the axiom instance its line proves); only the last-line comparison rejects it (lib_lastAnyGoal)
-- EXPECT: proved that the proposition
-- Run with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import DerivCertTests.Mocks
open DerivCert DerivCertTests

def lib : List Entry := [{ name := "bad", hyps := [], goal := Formula.imp (.or (.var 0) (.var 0)) (.var 0), steps := [.taut (.var 0)] }]
theorem lib_lastAnyGoal : Mocks.checkP Mocks.lastAnyGoal lib = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem lib_checks : check lib = true := by decide +kernel
-- MUST-FAIL-END
