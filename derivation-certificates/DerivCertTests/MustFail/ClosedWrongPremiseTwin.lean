-- derivation-certificates: TWIN of ClosedWrongPremise.lean (must compile)
-- a closed rule whose premise is not the entry's: syl with the second premise q ⊃ p (the twin: q ⊃ r); the proof term is the twin's, so only that binder's type differs (matched case-insensitively)
-- EXPECT: type mismatch
-- Run with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import DerivCertTests.Lib
open DerivCert DerivCertTests

-- MUST-FAIL-BEGIN
theorem c_syl' {α : Type} (p q r : Formula α)
    (h1 : Deriv (Formula.imp p q)) (h2 : Deriv (Formula.imp q r)) :
    Deriv (Formula.imp p r) :=
  check_sound_get testLib_check 5 (by decide) (sigmaOf [p, q, r] p)
    (allDeriv_mem _ _ (And.intro h1 (And.intro h2 True.intro)))
-- MUST-FAIL-END
