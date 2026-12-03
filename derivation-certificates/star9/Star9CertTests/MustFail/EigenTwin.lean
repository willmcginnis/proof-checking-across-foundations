-- star9-certificates: TWIN of Eigen.lean (must compile)
-- the eigenvariable condition violated: gen at 7 with the body ¬φx ∨ φ7, 7 free in it (the twin's body: ¬φx ∨ φx); the cited line is the body at 7 and the body is lcAt 1, so with the eigenvariable test off it checks (lib_mock, eigenAny)
-- EXPECT: proved that the proposition
-- Run by this project's unpublished build script with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import Star9CertTests.Mocks
open Star9Cert Star9CertTests

def body : Fm := .el (.or (.neg (.ap 0 (.bv 0))) (.ap 0 (.bv 0)))
def lib : List Entry9 := [{
  name := "eigen", vars := [], goal := .all body,
  steps := [.prop 1 [.ap 0 (.fv 7)], .gen 0 body 7] }]
theorem lib_mock : Mocks.checkP Mocks.eigenAny DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem lib_checks : check9 DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-END
