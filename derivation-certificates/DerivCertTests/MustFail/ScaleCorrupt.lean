-- derivation-certificates: MUST-FAIL
-- the real library with line 49 of entry 27 (✱2·15) corrupted, asserted to check (the twin applies the identity there and checks); one step of one entry differs
-- EXPECT: proved that the proposition
-- Run with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import DerivCertTests.Scale
open DerivCert DerivCertTests

def libT : List Entry :=
  mapAt scaleEntry (fun e => { e with steps := mapAt scaleLine corruptStep e.steps }) lib
-- MUST-FAIL-BEGIN
theorem libT_checks : check libT = true := by decide +kernel
-- MUST-FAIL-END
