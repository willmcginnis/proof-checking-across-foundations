-- derivation-certificates: TWIN of LemSigma.lean (must compile)
-- lem with a wrong substitution: ✱2·06's first line with p and q exchanged (the twin keeps p, q, r); any substitution gives a valid line, so the defect shows at mp 0 1, whose minor premise no longer matches; with that comparison off it checks (lib_mpAnyMinor)
-- EXPECT: proved that the proposition
-- Run with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import DerivCertTests.Mocks
open DerivCert DerivCertTests

def lib : List Entry := [e_t2_01, e_t2_02, e_t2_04, e_t2_05,
  { e_t2_06 with steps := [.lem 3 [.var 0, .var 1, .var 2] [],
      .lem 2 [.or (.neg (.var 1)) (.var 2), .or (.neg (.var 0)) (.var 1), .or (.neg (.var 0)) (.var 2)] [],
      .mp 0 1] }]
theorem lib_mpAnyMinor : Mocks.checkP Mocks.mpAnyMinor lib = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem lib_checks : check lib = true := by decide +kernel
-- MUST-FAIL-END
