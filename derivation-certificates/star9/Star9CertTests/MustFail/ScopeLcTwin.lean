-- star9-certificates: TWIN of ScopeLc.lean (must compile)
-- scope: check9 accepts this entry (lib_checks), a taut step at the matrix φ(bv 0), whose index 0 dangles at level 0 in the step, the line and the goal (the twin: the proposition letter lt 0 in its place); it has no real variable, so with only the bound-index test off the scope test accepts it (lib_mock, Scope.lcAny)
-- EXPECT: proved that the proposition
-- Run by this project's unpublished build script with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import Star9CertTests.Scope
open Star9Cert Star9CertTests

def m : Mx := .lt 0
def lib : List Entry9 := [{
  name := "scopeLc", vars := [], goal := .el (Mx.imp (.or m m) m),
  steps := [.taut m] }]
theorem lib_checks : check9 DerivCert.lib lib = true := by decide +kernel
theorem lib_mock : Scope.libScopedP Scope.lcAny DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem lib_scoped : Scope.libScoped DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-END
