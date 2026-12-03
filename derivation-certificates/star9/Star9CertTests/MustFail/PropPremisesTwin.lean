-- star9-certificates: TWIN of PropPremises.lean (must compile)
-- a prop to an entry with premises: DerivCert.lib entry 17 (PM.andE1h), on a line nothing uses (the twin: entry 1, ✱2·08); with the premise test off it checks (lib_mock, propHypsAny)
-- EXPECT: proved that the proposition
-- Run by this project's unpublished build script with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import Star9CertTests.Mocks
open Star9Cert Star9CertTests

def lib : List Entry9 := [{ name := "propPremises", vars := [0], goal := e0.goal, steps := [
  .prop 1 [.ap 0 (.fv 0), .lt 1],
  .ex1 (.el (.ap 0 (.bv 0))) 0] }]
theorem lib_mock : Mocks.checkP Mocks.propHypsAny DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem lib_checks : check9 DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-END
