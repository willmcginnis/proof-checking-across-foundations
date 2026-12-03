-- derivation-certificates-fidelity: TWIN, must compile
-- a library that passes check files ✱2·02 under its subject name with the letters permuted (p ⊃ (q ⊃ p) for q ⊃ (p ⊃ q)); re-deriving type_of% PM.t2_02 from it fails at the rfl of the goal equation (the twin files the subject's letter order)
-- EXPECT: type mismatch
-- Run with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import Fidelity.Translate
import DerivCert.Sound
open DerivCert

def badLib : List Entry :=
  [{ name := "PM.t2_02", hyps := [], goal := .imp (.var 1) (.imp (.var 0) (.var 1)), steps := [.add (.neg (.var 0)) (.var 1)] }]

theorem badLib_check : check badLib = true := by decide +kernel

-- MUST-FAIL-BEGIN
theorem Fidelity.PM.t2_02 : type_of% @_root_.PM.t2_02 := by
  intro x0 x1
  exact Fidelity.ofDeriv (DerivCert.check_sound_get badLib_check 0 (by decide)
    (DerivCert.sigmaOf [Fidelity.tr x0, Fidelity.tr x1] (Fidelity.tr x0))
    (DerivCert.allDeriv_mem _ _ True.intro)) rfl
-- MUST-FAIL-END
