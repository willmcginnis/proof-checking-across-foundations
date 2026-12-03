-- derivation-certificates-fidelity: MUST-FAIL
-- the gate's failure path for a non-root forbidden constant alone: Fidelity.Gate.gate over the 195 real re-derivations with the one for ✱2·06 replaced by FidelityBad.t2_06, which here still goes through the real re-derivation Fidelity.PM.t2_06 (so the closed link to DerivCert.Closed.PM.t2_06 holds and no root is reached) but also carries the subject theorem PM.sound, which is not a root (the twin's is Fidelity.PM.t2_06 alone); the only problem is a forbidden subject constant (the gate lists every problem it finds, so the exact count, 2, and both reports, the union walk's and FidelityBad.t2_06's, are required: a gate that lost either report, or found a second kind of problem, fails this file)
-- EXPECT: NOSUBJ VERDICT FAIL: 2 problems; the first: the union walk reaches forbidden subject constants #[PM.sound]
-- EXPECT-PRINTED: NOSUBJ PROBLEM the union walk reaches forbidden subject constants #[PM.sound]
-- EXPECT-PRINTED: NOSUBJ PROBLEM FidelityBad.t2_06 reaches forbidden subject constants #[PM.sound]
-- EXPECT-NOT: the union walk reaches the roots
-- EXPECT-NOT: does not go through
-- Run with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import Fidelity
open Lean Elab Command Fidelity.Walk Fidelity.Gate

theorem FidelityBad.t2_06 : type_of% @_root_.PM.t2_06 := (⟨Fidelity.PM.t2_06, @_root_.PM.sound⟩ : (type_of% @_root_.PM.t2_06) ∧ (type_of% @_root_.PM.sound)).1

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
