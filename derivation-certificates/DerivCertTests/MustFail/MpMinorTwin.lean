-- derivation-certificates: TWIN of MpMinor.lean (must compile)
-- mp whose minor premise does not match the antecedent: syl's last line mp 1 3 (the twin: mp 0 3); with that comparison off its consequent is the goal (lib_mpAnyMinor)
-- EXPECT: proved that the proposition
-- Run with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import DerivCertTests.Mocks
open DerivCert DerivCertTests

def lib : List Entry := [e_t2_01, e_t2_02, e_t2_04, e_t2_05,
  { e_syl with steps := [.hyp 0, .hyp 1, .lem 3 [.var 0, .var 1, .var 2] [], .mp 1 2, .mp 0 3] }]
theorem lib_mpAnyMinor : Mocks.checkP Mocks.mpAnyMinor lib = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem lib_checks : check lib = true := by decide +kernel
-- MUST-FAIL-END
