-- derivation-certificates: TWIN of LemMissing.lean (must compile)
-- lem to a missing index on a line nothing uses: ✱2·06 once more with an extra first line lem 99 before lem 4, which proves the goal, so a lookup that gave any entry there accepts (lib_lemFirst: the first) (the twin's first line is lem 0)
-- EXPECT: proved that the proposition
-- Run with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import DerivCertTests.Mocks
open DerivCert DerivCertTests

def lib : List Entry := [e_t2_01, e_t2_02, e_t2_04, e_t2_05, e_t2_06, { e_t2_06_id with steps := [.lem 0 [] [], .lem 4 [] []] }]
theorem lib_lemFirst : Mocks.checkP Mocks.lemFirst lib = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem lib_checks : check lib = true := by decide +kernel
-- MUST-FAIL-END
