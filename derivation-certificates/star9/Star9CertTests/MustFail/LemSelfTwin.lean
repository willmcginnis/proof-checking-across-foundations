-- star9-certificates: TWIN of LemSelf.lean (must compile)
-- lem to the entry itself: entry 2 cites entry 2 (the twin: entry 1); looked up in the whole library it checks (lib_mock, lemAnywhere)
-- EXPECT: proved that the proposition
-- Run by this project's unpublished build script with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import Star9CertTests.Mocks
open Star9Cert Star9CertTests

def lib : List Entry9 := [e0, e1,
  { name := "lemSelf", vars := [], goal := e1.goal, steps := [.lem 1 ⟨[], [], []⟩] }]
theorem lib_mock : Mocks.checkP Mocks.lemAnywhere DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem lib_checks : check9 DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-END
