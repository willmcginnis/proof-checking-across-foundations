-- star9-certificates: TWIN of WrongGoal.lean (must compile)
-- a wrong goal: entry 2's certificate with the goal (∃x).φx (the twin: (∃x).(φx ⊃ φx)); with the goal comparison off it checks (lib_mock, lastAnyGoal)
-- EXPECT: proved that the proposition
-- Run by this project's unpublished build script with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import Star9CertTests.Mocks
open Star9Cert Star9CertTests

def lib : List Entry9 := [{ e2 with goal := .ex selfImp }]
theorem lib_mock : Mocks.checkP Mocks.lastAnyGoal DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem lib_checks : check9 DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-END
