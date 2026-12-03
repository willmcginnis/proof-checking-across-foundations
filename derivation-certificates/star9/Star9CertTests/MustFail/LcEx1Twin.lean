-- star9-certificates: TWIN of LcEx1.lean (must compile)
-- a wrong bound-variable index at ex1: the body φ(bv 1), not lcAt 1 (the twin: φ(bv 0)); the goal is the line, so with the lcAt test off it checks (lib_mock, bodyAny)
-- EXPECT: proved that the proposition
-- Run by this project's unpublished build script with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import Star9CertTests.Mocks
open Star9Cert Star9CertTests

def body : Fm := .el (.ap 0 (.bv 0))
def lib : List Entry9 := [{
  name := "lcEx1", vars := [0], goal := (body.inst 0).imp (.ex body),
  steps := [.ex1 body 0] }]
theorem lib_mock : Mocks.checkP Mocks.bodyAny DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem lib_checks : check9 DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-END
