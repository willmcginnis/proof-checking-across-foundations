-- star9-certificates: TWIN of LcGen.lean (must compile)
-- a wrong bound-variable index at gen: the body ψ(bv 1) ⊃ (φx ∨ ψ(bv 1)), not lcAt 1 (the twin: ψ9 in place of ψ(bv 1)); line 0 (add) is the body at 7 and 7 is not in it, so with the lcAt test off it checks (lib_mock, bodyAny)
-- EXPECT: proved that the proposition
-- Run by this project's unpublished build script with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import Star9CertTests.Mocks
open Star9Cert Star9CertTests

def mm : Mx := .ap 1 (.fv 9)
def body : Fm := .el (.or (.neg mm) (.or (.ap 0 (.bv 0)) mm))
def lib : List Entry9 := [{
  name := "lcGen", vars := [], goal := .all body,
  steps := [.add (.ap 0 (.fv 7)) mm, .gen 0 body 7] }]
theorem lib_mock : Mocks.checkP Mocks.bodyAny DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem lib_checks : check9 DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-END
