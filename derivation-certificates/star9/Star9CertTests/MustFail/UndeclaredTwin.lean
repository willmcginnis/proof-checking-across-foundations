-- star9-certificates: TWIN of Undeclared.lean (must compile)
-- an undeclared real variable: (∃x).φx ∨ ∼φx from ✱2·11 at φ0, ✱9·1 at 0 and mp; every line computes, the last line's context is [0] and the entry declares [] (the twin: [0]); with the context comparison off it checks (lib_mock, lastCtxAny)
-- EXPECT: proved that the proposition
-- Run by this project's unpublished build script with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import Star9CertTests.Mocks
open Star9Cert Star9CertTests

def exMid : Fm := .el (.or (.ap 0 (.bv 0)) (.neg (.ap 0 (.bv 0))))
def lib : List Entry9 := [{
  name := "undeclared", goal := .ex exMid,
  vars := [0],
  steps := [.prop 3 [.ap 0 (.fv 0)], .ex1 exMid 0, .mp 0 1 (.ex exMid)] }]
theorem lib_mock : Mocks.checkP Mocks.lastCtxAny DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem lib_checks : check9 DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-END
