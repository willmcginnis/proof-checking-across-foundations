-- star9-certificates: TWIN of LemSigma.lean (must compile)
-- a wrong substitution into a cited ✱9 entry: entry 0 (✱9·1) under φ ↦ (φx ⊃ φx) and the variable 0 ↦ 1 (the twin: 0 ↦ 0); the line is valid, the defect shows at mp 0 1; with that comparison off it checks (lib_mock, mpAny); vars [0, 1] holds both contexts
-- EXPECT: proved that the proposition
-- Run by this project's unpublished build script with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import Star9CertTests.Mocks
open Star9Cert Star9CertTests

def lib : List Entry9 := [e0, { name := "lemSigma", vars := [0, 1], goal := .ex selfImp, steps := [
  .prop 1 [.ap 0 (.fv 0)],
  .lem 0 ⟨[], [.or (.neg (.ap 0 (.bv 0))) (.ap 0 (.bv 0))], [0]⟩,
  .mp 0 1 (.ex selfImp)] }]
theorem lib_mock : Mocks.checkP Mocks.mpAny DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem lib_checks : check9 DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-END
