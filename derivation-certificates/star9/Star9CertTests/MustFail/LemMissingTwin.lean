-- star9-certificates: TWIN of LemMissing.lean (must compile)
-- lem to a missing entry: lem 99 on a line nothing uses (the twin: lem 0); with a lookup past the end giving entry 0 it checks (lib_mock, lemFirst)
-- EXPECT: proved that the proposition
-- Run by this project's unpublished build script with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import Star9CertTests.Mocks
open Star9Cert Star9CertTests

def lib : List Entry9 := [e0, e1, { name := "lemMissing", vars := [], goal := e1.goal, steps := [
  .lem 0 ⟨[], [], []⟩,
  .lem 1 ⟨[], [], []⟩] }]
theorem lib_mock : Mocks.checkP Mocks.lemFirst DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem lib_checks : check9 DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-END
