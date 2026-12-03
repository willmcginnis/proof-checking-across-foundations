-- star9-certificates: TWIN of Empty.lean (must compile)
-- an empty certificate: entry 1 with no steps (the twin: its steps); a checker that accepted an entry with no lines accepts it (lib_mock, lastEmptyOk)
-- EXPECT: proved that the proposition
-- Run by this project's unpublished build script with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import Star9CertTests.Mocks
open Star9Cert Star9CertTests

def lib : List Entry9 := [{ e1 with steps := e1.steps }]
theorem lib_mock : Mocks.checkP Mocks.lastEmptyOk DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem lib_checks : check9 DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-END
