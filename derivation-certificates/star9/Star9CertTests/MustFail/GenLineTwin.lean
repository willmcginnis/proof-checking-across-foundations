-- star9-certificates: TWIN of GenLine.lean (must compile)
-- gen whose cited line is not the body at z: line 0 is φ7 ⊃ φ7 and z is 8 (the twin: z 7); with that comparison off it checks (lib_mock, genLineAny)
-- EXPECT: proved that the proposition
-- Run by this project's unpublished build script with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import Star9CertTests.Mocks
open Star9Cert Star9CertTests

def lib : List Entry9 := [{
  name := "genLine", vars := [], goal := .all selfImp,
  steps := [.prop 1 [.ap 0 (.fv 7)], .gen 0 selfImp 7] }]
theorem lib_mock : Mocks.checkP Mocks.genLineAny DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem lib_checks : check9 DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-END
