-- star9-certificates-fidelity: MUST-FAIL
-- the gate's closed-link shape check, one defect: Star9Fidelity.Gate.gate (the entry point Star9Fidelity/GateRun.lean runs) over the 28 real restatements with the one for ✱9·2 replaced by Star9FidelityBad.f9_2, whose value holds a dead `have` of Star9Cert.Closed.PM.F9.f9_2 (so that closed theorem is reachable from it) and returns the link through Star9FidelityBad.alt_f9_2, a copy of that closed theorem's proof under another name (the twin, without the `have`, links through Star9Cert.Closed.PM.F9.f9_2 itself); gate (1) and the walk pass it, only the shape check can catch it (first by its comparison [head]: the value is a let; under the let the link goes through another constant, which [derivation] would catch: ShapeIsolation.lean), and MockGateShapeRelaxed.lean shows the gate with only that check, as a whole, relaxed accepts it, so the pair isolates the shape check, not one comparison
-- EXPECT: STAR9FID VERDICT FAIL
-- EXPECT-PRINTED: STAR9FID SHAPE-WRONG Star9FidelityBad.f9_2
-- EXPECT-PRINTED: STAR9FID statements same=28 of 28
-- EXPECT-PRINTED: STAR9FID subject-walk forbidden-reached=0
-- EXPECT-PRINTED: STAR9FID closed-link linked=27 skipped=0 of 28
-- EXPECT-NOT: REACHES-SUBJECT-FORBIDDEN
-- Run by this project's unpublished fidelity build script with `lake env lean --json` (the error must be inside the MUST-FAIL-BEGIN/END span); in no library.
import Star9Fidelity
open PM PM.F9
open Lean Elab Command Star9Fidelity.Gate

/-- a copy of the proof of `Star9Cert.Closed.PM.F9.f9_2` (entry 0 of the library), under another name -/
theorem Star9FidelityBad.alt_f9_2 : type_of% @Star9Cert.Closed.PM.F9.f9_2 :=
  Star9Cert.Entry9.closed (Star9Cert.check9_sound_get Star9Cert.libP_check Star9Cert.lib9_check 0 (by decide))

theorem Star9FidelityBad.f9_2 {V : Ty → Type} {S : Sys V} {τ : Ty} : type_of% (@_root_.PM.F9.f9_2 V S Reading.printed τ) :=
  fun φ y => have _c := Star9Cert.Closed.PM.F9.f9_2; Star9Fidelity.link S (Star9Fidelity.Rho.ofLists [] [φ] [y]) Star9FidelityBad.alt_f9_2 rfl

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
