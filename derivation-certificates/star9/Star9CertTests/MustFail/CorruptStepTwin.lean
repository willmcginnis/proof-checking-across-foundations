-- star9-certificates: TWIN of CorruptStep.lean (must compile)
-- a corrupted step: entry 0's ex1 at function letter 1 (the twin: letter 0); the line is valid but is not the goal; with the goal comparison off it checks (lib_mock, lastAnyGoal)
-- EXPECT: proved that the proposition
-- Run by this project's unpublished build script with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import Star9CertTests.Mocks
open Star9Cert Star9CertTests

def lib : List Entry9 := [{ e0 with steps := [.ex1 (.el (.ap 0 (.bv 0))) 0] }]
theorem lib_mock : Mocks.checkP Mocks.lastAnyGoal DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem lib_checks : check9 DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-END
