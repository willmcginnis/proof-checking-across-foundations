-- derivation-certificates-fidelity: TWIN, must compile
-- a closed theorem for ✱2·02 whose written-out statement permutes the letters (p ⊃ (q ⊃ p) for q ⊃ (p ⊃ q)): proved from the real library's entry 10 with the letters exchanged, so it compiles; re-deriving type_of% PM.t2_02 through it, as Rederive.lean goes through DerivCert.Closed, fails at the rfl of the goal equation (the twin's closed theorem states ✱2·02 as Closed.lean does)
-- EXPECT: type mismatch
-- Run with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import Fidelity.Translate
import DerivCert.LibraryCheck
open DerivCert

theorem closedLocal_t2_02 {α : Type}
    (p : Formula α)
    (q : Formula α)
    : Deriv (Formula.imp q (Formula.imp p q)) :=
  check_sound_get lib_check 10 (lt_lib_length 10 rfl) (sigmaOf [p, q] p)
    (allDeriv_mem _ _ True.intro)

-- MUST-FAIL-BEGIN
theorem Fidelity.PM.t2_02 : type_of% @_root_.PM.t2_02 := by
  intro x0 x1
  exact Fidelity.ofDeriv
    (closedLocal_t2_02 (Fidelity.tr x0) (Fidelity.tr x1))
    rfl
-- MUST-FAIL-END
