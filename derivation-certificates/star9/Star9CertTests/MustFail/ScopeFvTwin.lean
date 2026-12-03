-- star9-certificates: TWIN of ScopeFv.lean (must compile)
-- scope: check9 accepts this entry (lib_checks), whose goal and lines hold the real variable 9, which is neither in its vars ([]) nor an eigenvariable (the twin: vars := [9]); every bound index is in range, so with only the real-variable test off the scope test accepts it (lib_mock, Scope.fvAny)
-- EXPECT: proved that the proposition
-- Run by this project's unpublished build script with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import Star9CertTests.Scope
open Star9Cert Star9CertTests

def mm : Mx := .ap 1 (.fv 9)
def body : Fm := .el (.or (.neg mm) (.or (.ap 0 (.bv 0)) mm))
def lib : List Entry9 := [{
  name := "scopeFv", vars := [9], goal := .all body,
  steps := [.add (.ap 0 (.fv 7)) mm, .gen 0 body 7] }]
theorem lib_checks : check9 DerivCert.lib lib = true := by decide +kernel
theorem lib_mock : Scope.libScopedP Scope.fvAny DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem lib_scoped : Scope.libScoped DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-END
