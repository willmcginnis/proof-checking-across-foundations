-- derivation-certificates: TWIN of ClosedVar0.lean (must compile)
-- a library whose check passes (one entry, ✱1·2) with a closed theorem claiming var 0, Deriv p for every p: it fails at the closed theorem's statement, not at the library check (the twin states ✱1·2); the proof term is the twin's, so only the statement differs
-- EXPECT: type mismatch
-- Run with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import DerivCertTests.Lib
open DerivCert DerivCertTests

def lib : List Entry := [{ name := "bad", hyps := [], goal := Formula.imp (.or (.var 0) (.var 0)) (.var 0), steps := [.taut (.var 0)] }]
theorem lib_checks : check lib = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem c_bad {α : Type} (p : Formula α) : Deriv (Formula.imp (.or p p) p) :=
  check_sound_get lib_checks 0 (by decide) (sigmaOf [p] p) (allDeriv_mem _ _ True.intro)
-- MUST-FAIL-END
