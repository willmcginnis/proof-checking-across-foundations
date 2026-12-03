-- derivation-certificates: TWIN of RuleNamesMissing.lean (must compile)
-- the schema/rule gate with a hand list missing a name: expectedRuleNames without its first, PM.andE1h (the twin lists all 22); every name it lists is a rule (names_in), so only the inclusion of the rules in the list fails
-- EXPECT: proved that the proposition
-- Run with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import DerivCert
open DerivCert

def names : List String := expectedRuleNames
-- strAllMem l m: every element of m occurs in l
theorem names_in : strAllMem (ruleNames lib) names = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem names_match :
    (strAllMem (ruleNames lib) names && strAllMem names (ruleNames lib)) = true := by decide +kernel
-- MUST-FAIL-END
