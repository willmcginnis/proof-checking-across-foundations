-- star9-certificates-fidelity: MOCK, must compile. Run by
-- this project's unpublished fidelity build script with `lake env lean`; in no library.
-- The mock checker for MustFail/ShapeDeadHave.lean (each must-fail fixture has a mock that accepts it):
-- the same fixture (Star9FidelityBad.f9_2: a dead `have` of Star9Cert.Closed.PM.F9.f9_2, the link
-- through a copy of its proof) through Star9Fidelity.Gate.gate with ONLY the closed link's shape
-- check relaxed (`mockRelaxShape := true`: its findings printed, not counted). The gate then
-- accepts it, so the shape check is the one check the must-fail file exercises.
import Star9Fidelity
open PM PM.F9
open Lean Elab Command Star9Fidelity.Gate

/-- a copy of the proof of `Star9Cert.Closed.PM.F9.f9_2` (entry 0 of the library), under another name -/
theorem Star9FidelityBad.alt_f9_2 : type_of% @Star9Cert.Closed.PM.F9.f9_2 :=
  Star9Cert.Entry9.closed (Star9Cert.check9_sound_get Star9Cert.libP_check Star9Cert.lib9_check 0 (by decide))

theorem Star9FidelityBad.f9_2 {V : Ty → Type} {S : Sys V} {τ : Ty} : type_of% (@_root_.PM.F9.f9_2 V S Reading.printed τ) :=
  fun φ y => have _c := Star9Cert.Closed.PM.F9.f9_2; Star9Fidelity.link S (Star9Fidelity.Rho.ofLists [] [φ] [y]) Star9FidelityBad.alt_f9_2 rfl

run_cmd do
  let env ← getEnv
  let (pairs, pre) ← match restatedOfModule env `Star9Fidelity.Rederive with
    | .ok p => pure p
    | .error e => throwError "cannot list Star9Fidelity.Rederive: {e}"
  let swapped := pairs.map (fun pr => if pr.2 == `PM.F9.f9_2 then (`Star9FidelityBad.f9_2, pr.2) else pr)
  let nswap := (swapped.filter (fun pr => pr.1 == `Star9FidelityBad.f9_2)).size
  if nswap != 1 then throwError "the swap replaced {nswap} pairs, not 1"
  IO.println s!"GATE-MOCK pairs={swapped.size} swapped={nswap}"
  gate { mockRelaxShape := true } swapped pre
