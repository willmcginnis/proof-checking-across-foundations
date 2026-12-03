-- star9-certificates: TWIN of PropSigma.lean (must compile)
-- a wrong substitution into a cited prop entry: ✱2·08 at φ1 (the twin: φ0); the line is valid, the defect shows at mp 0 1, whose minor premise no longer matches; with that comparison off it checks (lib_mock, mpAny)
-- EXPECT: proved that the proposition
-- Run by this project's unpublished build script with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import Star9CertTests.Mocks
open Star9Cert Star9CertTests

def lib : List Entry9 := [{ name := "propSigma", vars := [0], goal := .ex selfImp, steps := [
  .prop 1 [.ap 0 (.fv 0)],
  .ex1 selfImp 0,
  .mp 0 1 (.ex selfImp)] }]
theorem lib_mock : Mocks.checkP Mocks.mpAny DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem lib_checks : check9 DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-END
