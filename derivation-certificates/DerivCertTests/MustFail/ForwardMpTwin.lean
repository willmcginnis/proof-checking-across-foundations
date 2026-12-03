-- derivation-certificates: TWIN of ForwardMp.lean (must compile)
-- a forward reference: syl's line 3 is mp 0 4, used by nothing; line 5 is mp 0 4 too; resolved, every line checks (lib_fwd) (the twin's line 3 is mp 1 2)
-- EXPECT: proved that the proposition
-- Run with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import DerivCertTests.ForwardMock
open DerivCert DerivCertTests

def lib : List Entry := [e_t2_01, e_t2_02, e_t2_04, e_t2_05,
  { e_syl with steps := [.hyp 0, .hyp 1, .lem 3 [.var 0, .var 1, .var 2] [], .mp 1 2, .mp 1 2, .mp 0 4] }]
theorem lib_fwd : ForwardMock.checkFwd lib = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem lib_checks : check lib = true := by decide +kernel
-- MUST-FAIL-END
