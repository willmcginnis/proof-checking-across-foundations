-- star9-certificates-fidelity: MUST-FAIL
-- the gate's own failure path, one defect: Star9Fidelity.Gate.gate (the entry point Star9Fidelity/GateRun.lean runs) over the 28 real restatements with the one for ✱9·2 replaced by Star9FidelityBad.f9_2, whose value has the link's shape (so gate (1) and the closed link's shape check hold) but whose context argument Γ is a `let` holding the subject's own proof PM.F9.f9_2 at Reading.printed (the twin's `let` holds 0); only the walk (gate (2)) can catch it, and MockGateWalkRelaxed.lean shows the gate with only the walk relaxed accepts it
-- EXPECT: STAR9FID VERDICT FAIL
-- EXPECT-PRINTED: STAR9FID REACHES-SUBJECT-FORBIDDEN Star9FidelityBad.f9_2
-- EXPECT-PRINTED: STAR9FID closed-link linked=28 skipped=0 of 28
-- EXPECT-PRINTED: STAR9FID statements same=28 of 28
-- EXPECT-NOT: REACHES-SUBJECT-FORBIDDEN Star9Fidelity.PM.F9
-- EXPECT-NOT: SHAPE-WRONG
-- Run by this project's unpublished fidelity build script with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import Star9Fidelity
open PM PM.F9
open Lean Elab Command Star9Fidelity.Gate

theorem Star9FidelityBad.f9_2 {V : Ty → Type} {S : Sys V} {τ : Ty} : type_of% (@_root_.PM.F9.f9_2 V S Reading.printed τ) :=
  fun φ y => @Star9Fidelity.link V S τ (Star9Fidelity.Rho.ofLists [] [φ] [y])
    (let _h := @_root_.PM.F9.f9_2 V S Reading.printed τ φ y; [0]) _ Star9Cert.Closed.PM.F9.f9_2 rfl

-- MUST-FAIL-BEGIN
run_cmd do
  let env ← getEnv
  let (pairs, pre) ← match restatedOfModule env `Star9Fidelity.Rederive with
    | .ok p => pure p
    | .error e => throwError "cannot list Star9Fidelity.Rederive: {e}"
  let swapped := pairs.map (fun pr => if pr.2 == `PM.F9.f9_2 then (`Star9FidelityBad.f9_2, pr.2) else pr)
  let nswap := (swapped.filter (fun pr => pr.1 == `Star9FidelityBad.f9_2)).size
  if nswap != 1 then throwError "the swap replaced {nswap} pairs, not 1"
  IO.println s!"GATE-MUST-FAIL pairs={swapped.size} swapped={nswap}"
  gate {} swapped pre
-- MUST-FAIL-END
