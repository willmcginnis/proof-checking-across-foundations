-- derivation-certificates: TWIN of LemLater.lean (must compile)
-- lem to a later entry: ✱2·06 (index 4) cites ✱2·05 as lem 5, a second copy of ✱2·05 after it; looked up in the whole library it checks (lib_lemAnywhere) (the twin cites lem 3, the copy before it)
-- EXPECT: proved that the proposition
-- Run with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import DerivCertTests.Mocks
open DerivCert DerivCertTests

def lib : List Entry := [e_t2_01, e_t2_02, e_t2_04, e_t2_05,
  { e_t2_06 with steps := [.lem 3 [.var 0, .var 1, .var 2] [],
      .lem 2 [.or (.neg (.var 1)) (.var 2), .or (.neg (.var 0)) (.var 1), .or (.neg (.var 0)) (.var 2)] [],
      .mp 0 1] }, e_t2_05]
theorem lib_lemAnywhere : Mocks.checkP Mocks.lemAnywhere lib = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem lib_checks : check lib = true := by decide +kernel
-- MUST-FAIL-END
