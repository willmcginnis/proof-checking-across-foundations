-- star9-certificates: TWIN of LemLater.lean (must compile)
-- lem to a later entry: entry 2 cites entry 3, a copy of entry 1 (the twin: entry 1); looked up in the whole library it checks (lib_mock, lemAnywhere)
-- EXPECT: proved that the proposition
-- Run by this project's unpublished build script with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import Star9CertTests.Mocks
open Star9Cert Star9CertTests

def lib : List Entry9 := [e0, e1,
  { name := "lemLater", vars := [], goal := e1.goal, steps := [.lem 1 ⟨[], [], []⟩] },
  { e1 with name := "e1again" }]
theorem lib_mock : Mocks.checkP Mocks.lemAnywhere DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem lib_checks : check9 DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-END
