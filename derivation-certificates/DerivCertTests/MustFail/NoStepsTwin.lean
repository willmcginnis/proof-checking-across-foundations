-- derivation-certificates: TWIN of NoSteps.lean (must compile)
-- an empty step list (the twin: ✱2·01's one line); a checker that accepted an entry with no lines accepts it (lib_lastEmptyOk)
-- EXPECT: proved that the proposition
-- Run with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import DerivCertTests.Mocks
open DerivCert DerivCertTests

def lib : List Entry := [{ e_t2_01 with steps := [.taut (.neg (.var 0))] }]
theorem lib_lastEmptyOk : Mocks.checkP Mocks.lastEmptyOk lib = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem lib_checks : check lib = true := by decide +kernel
-- MUST-FAIL-END
