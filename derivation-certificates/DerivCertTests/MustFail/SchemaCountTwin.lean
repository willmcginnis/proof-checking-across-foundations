-- derivation-certificates: TWIN of SchemaCount.lean (must compile)
-- the schema/rule gate with a wrong count: 170 entries without premises asserted (the twin asserts the real 171); the count is the only thing the theorem states
-- EXPECT: proved that the proposition
-- Run with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import DerivCert
open DerivCert

-- MUST-FAIL-BEGIN
set_option maxRecDepth 100000 in
theorem schemas_counted : Nat.beq (countSchemas lib) 171 = true := by decide +kernel
-- MUST-FAIL-END
