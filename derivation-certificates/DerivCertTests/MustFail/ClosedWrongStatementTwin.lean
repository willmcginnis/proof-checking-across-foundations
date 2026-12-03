-- derivation-certificates: TWIN of ClosedWrongStatement.lean (must compile)
-- a closed theorem whose statement is not its entry's goal under the substitution: ✱2·02 with p and q exchanged (the twin states ✱2·02); the proof term is the twin's, so only the statement differs (matched case-insensitively)
-- EXPECT: type mismatch
-- Run with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import DerivCertTests.Lib
open DerivCert DerivCertTests

-- MUST-FAIL-BEGIN
theorem c_t2_02' {α : Type} (p q : Formula α) :
    Deriv (Formula.imp q (Formula.imp p q)) :=
  check_sound_get testLib_check 1 (by decide) (sigmaOf [p, q] p) (allDeriv_mem _ _ True.intro)
-- MUST-FAIL-END
