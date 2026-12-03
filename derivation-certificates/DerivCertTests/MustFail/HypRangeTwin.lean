-- derivation-certificates: TWIN of HypRange.lean (must compile)
-- hyp out of range on a line nothing uses: syl (two premises) with an extra line 2, hyp 2, before lines that prove syl's goal without it, so a lookup that gave any premise there accepts (lib_hypFirst: the first) (the twin's line 2 is hyp 1)
-- EXPECT: proved that the proposition
-- Run with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import DerivCertTests.Mocks
open DerivCert DerivCertTests

def lib : List Entry := [e_t2_01, e_t2_02, e_t2_04, e_t2_05,
  { e_syl with steps := [.hyp 0, .hyp 1, .hyp 1, .lem 3 [.var 0, .var 1, .var 2] [], .mp 1 3, .mp 0 4] }]
theorem lib_hypFirst : Mocks.checkP Mocks.hypFirst lib = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem lib_checks : check lib = true := by decide +kernel
-- MUST-FAIL-END
