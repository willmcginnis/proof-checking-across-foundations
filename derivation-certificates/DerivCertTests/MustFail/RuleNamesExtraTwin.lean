-- derivation-certificates: TWIN of RuleNamesExtra.lean (must compile)
-- the schema/rule gate with a hand list holding a name no entry has: PM.notARule before the 22 (the twin lists the 22); every rule is in it (rules_in), so only the inclusion of the list in the rules fails
-- EXPECT: proved that the proposition
-- Run with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import DerivCert
open DerivCert

def names : List String := expectedRuleNames
-- strAllMem l m: every element of m occurs in l
theorem rules_in : strAllMem names (ruleNames lib) = true := by decide +kernel
-- MUST-FAIL-BEGIN
theorem names_match :
    (strAllMem (ruleNames lib) names && strAllMem names (ruleNames lib)) = true := by decide +kernel
-- MUST-FAIL-END
