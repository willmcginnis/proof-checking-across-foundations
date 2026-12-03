-- derivation-certificates: TWIN of LemPremsFirst.lean (must compile)
-- lem whose first premise line does not match: sylMid's last line (lem syl) with premise lines [1, 3]; line 1 is z ⊃ x where syl's first premise is a ⊃ (x ⊃ y), and the second premise line is right, so a checker that did not compare the first premise accepts it (lib_premSkip0) (the twin: [0, 3])
-- EXPECT: proved that the proposition
-- Run with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import DerivCertTests.Mocks
open DerivCert DerivCertTests

def lib : List Entry := [e_t2_01, e_t2_02, e_t2_04, e_t2_05, e_t2_06, e_syl,
  { e_sylMid with steps := [.hyp 0, .hyp 1, .lem 4 [.var 3, .var 1, .var 2] [], .mp 1 2,
      .lem 5 [.var 0, Formula.imp (.var 1) (.var 2), Formula.imp (.var 3) (.var 2)] [0, 3]] }]
theorem lib_premSkip0 : Mocks.checkP (Mocks.premSkip 0) lib = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem lib_checks : check lib = true := by decide +kernel
-- MUST-FAIL-END
