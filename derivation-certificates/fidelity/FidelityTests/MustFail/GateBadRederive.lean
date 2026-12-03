-- derivation-certificates-fidelity: MUST-FAIL
-- the gate's own failure path: Fidelity.Gate.gate, the entry point Fidelity/NoSubjectProof.lean runs, over the 195 real re-derivations with the one for ✱2·06 replaced by FidelityBad.t2_06, which here uses the subject's own proof PM.t2_06 (the twin's goes through the real re-derivation Fidelity.PM.t2_06); the union walk reaches the roots, reaches forbidden subject constants and lacks the closed link, so the gate fails with three kinds of problem, each required below (all five problem reports are required, each printed whole, with the count)
-- EXPECT: NOSUBJ VERDICT FAIL: 5 problems; the first: the union walk reaches the roots #[PM.t2_04, PM.t2_05, PM.t2_06]
-- EXPECT-PRINTED: NOSUBJ PROBLEM the union walk reaches the roots #[PM.t2_04, PM.t2_05, PM.t2_06]
-- EXPECT-PRINTED: NOSUBJ PROBLEM FidelityBad.t2_06 reaches subject theorems #[PM.t2_04, PM.t2_05, PM.t2_06]
-- EXPECT-PRINTED: NOSUBJ PROBLEM the union walk reaches forbidden subject constants #[PM.t2_04, PM.t2_05, PM.t2_06]
-- EXPECT-PRINTED: NOSUBJ PROBLEM FidelityBad.t2_06 reaches forbidden subject constants #[PM.t2_04, PM.t2_05, PM.t2_06]
-- EXPECT-PRINTED: NOSUBJ PROBLEM FidelityBad.t2_06 does not go through DerivCert.Closed.PM.t2_06
-- Run with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import Fidelity
open Lean Elab Command Fidelity.Walk Fidelity.Gate

theorem FidelityBad.t2_06 : type_of% @_root_.PM.t2_06 := fun p q r => _root_.PM.t2_06 p q r

-- MUST-FAIL-BEGIN
run_cmd do
  let env ← getEnv
  let file ← getFileName
  let dir := (System.FilePath.mk file).parent.getD "."
  let roots ← readRoots (dir / ".." / ".." / "roots-star1-5-no-hy-195.txt")
  let (pairs, pre) ← match rederivedOfModule env `Fidelity.Rederive with
    | .ok p => pure p
    | .error e => throwError "cannot list Fidelity.Rederive: {e}"
  let swapped := pairs.map (fun pr => if pr.2 == `PM.t2_06 then (`FidelityBad.t2_06, pr.2) else pr)
  let nswap := (swapped.filter (fun pr => pr.1 == `FidelityBad.t2_06)).size
  if nswap != 1 then throwError "the swap replaced {nswap} pairs, not 1"
  IO.println s!"GATE-MUST-FAIL pairs={swapped.size} swapped={nswap}"
  gate swapped pre roots
-- MUST-FAIL-END
