-- star9-certificates-fidelity: MOCK, must compile. Run by
-- this project's unpublished fidelity build script with `lake env lean`; in no library.
-- The mock checker for MustFail/GateThroughSubject.lean (each must-fail fixture has a mock that accepts it): the same
-- fixture (Star9FidelityBad.f9_2: the link's shape, with the subject's own proof PM.F9.f9_2 in a
-- `let` in its context argument) through Star9Fidelity.Gate.gate with ONLY gate (2), the walk,
-- relaxed (`mockRelaxWalk := true`: its findings printed, not counted). The gate then accepts it,
-- so the walk is the one check the must-fail file exercises.
import Star9Fidelity
open PM PM.F9
open Lean Elab Command Star9Fidelity.Gate

theorem Star9FidelityBad.f9_2 {V : Ty → Type} {S : Sys V} {τ : Ty} : type_of% (@_root_.PM.F9.f9_2 V S Reading.printed τ) :=
  fun φ y => @Star9Fidelity.link V S τ (Star9Fidelity.Rho.ofLists [] [φ] [y])
    (let _h := @_root_.PM.F9.f9_2 V S Reading.printed τ φ y; [0]) _ Star9Cert.Closed.PM.F9.f9_2 rfl

run_cmd do
  let env ← getEnv
  let (pairs, pre) ← match restatedOfModule env `Star9Fidelity.Rederive with
    | .ok p => pure p
    | .error e => throwError "cannot list Star9Fidelity.Rederive: {e}"
  let swapped := pairs.map (fun pr => if pr.2 == `PM.F9.f9_2 then (`Star9FidelityBad.f9_2, pr.2) else pr)
  let nswap := (swapped.filter (fun pr => pr.1 == `Star9FidelityBad.f9_2)).size
  if nswap != 1 then throwError "the swap replaced {nswap} pairs, not 1"
  IO.println s!"GATE-MOCK pairs={swapped.size} swapped={nswap}"
  gate { mockRelaxWalk := true } swapped pre
