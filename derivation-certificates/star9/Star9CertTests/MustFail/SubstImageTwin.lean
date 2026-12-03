-- star9-certificates: TWIN of SubstImage.lean (must compile; named CaptureTwin.lean up to 0.2.x)
-- a lem substitution that is not well formed (this is not a capture control): entry 1 under φ ↦ φ(bv 1), a function image with a dangling index 1, so substOk (allLc 1) rejects it (the twin: φ(bv 0)); e1's goal has one binder, so the index stays dangling in the result rather than being captured (substOk is what rules capture out in a goal with more binders); the goal is what the line is, so with the substitution test off it checks (lib_mock, substAny)
-- EXPECT: proved that the proposition
-- Run by this project's unpublished build script with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import Star9CertTests.Mocks
open Star9Cert Star9CertTests

def σc : SubstD := ⟨[], [.ap 0 (.bv 0)], []⟩
def lib : List Entry9 := [e0, e1,
  { name := "substImage", vars := [], goal := e1.goal.subst σc.toSubst, steps := [.lem 1 σc] }]
theorem lib_mock : Mocks.checkP Mocks.substAny DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem lib_checks : check9 DerivCert.lib lib = true := by decide +kernel
-- MUST-FAIL-END
