-- derivation-certificates: TWIN of LemSelf.lean (must compile)
-- lem to the entry itself: entry 5, ✱2·06 once more, is lem 5; looked up in the whole library it checks (lib_lemAnywhere) (the twin: lem 4, the ✱2·06 before it)
-- EXPECT: proved that the proposition
-- Run with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import DerivCertTests.Mocks
open DerivCert DerivCertTests

def lib : List Entry := [e_t2_01, e_t2_02, e_t2_04, e_t2_05, e_t2_06, { e_t2_06_id with steps := [.lem 4 [] []] }]
theorem lib_lemAnywhere : Mocks.checkP Mocks.lemAnywhere lib = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem lib_checks : check lib = true := by decide +kernel
-- MUST-FAIL-END
