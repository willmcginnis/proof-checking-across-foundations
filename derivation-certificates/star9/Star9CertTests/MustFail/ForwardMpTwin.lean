-- star9-certificates: TWIN of ForwardMp.lean (must compile)
-- a forward reference: line 2 is mp 0 3, its major premise the later line 3 (the twin: mp 0 1, the same formula at line 1); resolved from the whole assignment w, every line checks (lib_mock, checkAssign9)
-- EXPECT: proved that the proposition
-- Run by this project's unpublished build script with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import Star9CertTests.Mocks
open Star9Cert Star9CertTests

def lib : List Entry9 := [{ name := "forwardMp", vars := [0], goal := .ex selfImp, steps := [
  .prop 1 [.ap 0 (.fv 0)],
  .ex1 selfImp 0,
  .mp 0 1 (.ex selfImp),
  .ex1 selfImp 0,
  .mp 0 3 (.ex selfImp)] }]
def w : List (Fm × List Nat) := [(.el (selfImpAt 0), []), ((selfImp.inst 0).imp (.ex selfImp), [0]),
  (.ex selfImp, [0]), ((selfImp.inst 0).imp (.ex selfImp), [0]), (.ex selfImp, [0])]
theorem lib_mock : Mocks.checkAssign9 [w] DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem lib_checks : check9 DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-END
