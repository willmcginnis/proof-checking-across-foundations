import Star9Fidelity

/-!
# Star9Fidelity/GateRun.lean (star9-certificates-fidelity)

The fidelity gates (Star9Fidelity/Gate.lean) on the real restatements of `Star9Fidelity.Rederive`.
Not in any library: run by this project's unpublished fidelity build script with `lake env lean` after
`lake build`. It fails (an error, non-zero exit) unless every check of `Star9Fidelity.Gate.gate`
holds. Lines for the script start with `STAR9FID`.

The controls declared here:
- `Star9FidelityControl.bad_f9_2`: a "restatement" of ✱9·2 that is the subject's own proof
  (`PM.F9.f9_2` at `Reading.printed`). Gate (1) accepts its statement (it is the right one); the
  walk must catch it.
- `Star9FidelityControl.deadHave_f9_2` (0.1.1): a restatement of ✱9·2 whose
  value holds a dead `have` of `Star9Cert.Closed.PM.F9.f9_2` and links through
  `Star9FidelityControl.alt_f9_2`, a copy of that closed theorem's proof under another name. The
  closed theorem is reachable from its value (what the gate checked before 0.1.1); the shape
  check must catch it.
- the reading control (0.1.1) on ✱9·21: its restatement's type is told apart from, and is not
  definitionally equal to, the subject's declared type at `Reading.convention` and
  `Reading.withSwitch`. The difference is in `Thm9 S R`'s reading parameter: the formulas themselves
  coincide definitionally at both readings (for all 27 statements with a reading binder, the survey
  in Star9FidelityTests/GateControls.lean), which the control prints; its positive control is
  ✱9·22, whose formula differs from ✱9·21's.
- 0.1.2: five declared restatements of ✱9·2, each differing
  from the real one in one argument of the link (another closed theorem; the closed theorem under
  `id`; a binder listed twice; rfl under `id`; rfl at another term), each caught by the shape
  comparison it targets; and the gate's mutation controls (`shapeMutationControls`), for changes
  that do not elaborate (a binder missing, binders swapped), on changed values of real
  restatements.
-/

open PM PM.F9

/-- Control: a restatement through the subject's own theorem (must be caught by gate (2)). -/
theorem Star9FidelityControl.bad_f9_2 {V : Ty → Type} {S : Sys V} {τ : Ty} :
    type_of% (@_root_.PM.F9.f9_2 V S Reading.printed τ) :=
  @_root_.PM.F9.f9_2 V S Reading.printed τ

/-- a copy of the proof of `Star9Cert.Closed.PM.F9.f9_2` (entry 0 of the library), under another name -/
theorem Star9FidelityControl.alt_f9_2 : type_of% @Star9Cert.Closed.PM.F9.f9_2 :=
  Star9Cert.Entry9.closed (Star9Cert.check9_sound_get Star9Cert.libP_check Star9Cert.lib9_check 0 (by decide))

/-- Control: the closed theorem reachable through a dead `have`, the link through a copy (must be
caught by the shape check). -/
theorem Star9FidelityControl.deadHave_f9_2 {V : Ty → Type} {S : Sys V} {τ : Ty} :
    type_of% (@_root_.PM.F9.f9_2 V S Reading.printed τ) :=
  fun φ y =>
    have _c := Star9Cert.Closed.PM.F9.f9_2
    Star9Fidelity.link S (Star9Fidelity.Rho.ofLists [] [φ] [y]) Star9FidelityControl.alt_f9_2 rfl

/-! restatements of ✱9·2 that gate (1) passes and that differ from the real
one (`fun φ y => link S (Rho.ofLists [] [φ] [y]) Star9Cert.Closed.PM.F9.f9_2 rfl`) in one argument
of the link; the shape check must catch each by the comparison it targets. Changes that do not
elaborate (a binder missing, binders swapped) are covered by the gate's mutation controls instead
(`Star9Fidelity.Gate.shapeMutations`), on changed values of real restatements. -/

/-- the link through another closed theorem (a copy of ✱9·2's, under another name) -/
theorem Star9FidelityControl.otherClosed_f9_2 {V : Ty → Type} {S : Sys V} {τ : Ty} :
    type_of% (@_root_.PM.F9.f9_2 V S Reading.printed τ) :=
  fun φ y => Star9Fidelity.link S (Star9Fidelity.Rho.ofLists [] [φ] [y]) Star9FidelityControl.alt_f9_2 rfl

/-- the derivation not a constant (the right closed theorem under `id`) -/
theorem Star9FidelityControl.wrappedClosed_f9_2 {V : Ty → Type} {S : Sys V} {τ : Ty} :
    type_of% (@_root_.PM.F9.f9_2 V S Reading.printed τ) :=
  fun φ y => Star9Fidelity.link S (Star9Fidelity.Rho.ofLists [] [φ] [y]) (id Star9Cert.Closed.PM.F9.f9_2) rfl

/-- a binder listed twice in Rho.ofLists's lists -/
theorem Star9FidelityControl.rhoTwice_f9_2 {V : Ty → Type} {S : Sys V} {τ : Ty} :
    type_of% (@_root_.PM.F9.f9_2 V S Reading.printed τ) :=
  fun φ y => Star9Fidelity.link S (Star9Fidelity.Rho.ofLists [] [φ] [y, y]) Star9Cert.Closed.PM.F9.f9_2 rfl

/-- the last argument not rfl (rfl under `id`) -/
theorem Star9FidelityControl.rflWrapped_f9_2 {V : Ty → Type} {S : Sys V} {τ : Ty} :
    type_of% (@_root_.PM.F9.f9_2 V S Reading.printed τ) :=
  fun φ y => Star9Fidelity.link S (Star9Fidelity.Rho.ofLists [] [φ] [y]) Star9Cert.Closed.PM.F9.f9_2 (id rfl)

/-- the last argument rfl at another term -/
theorem Star9FidelityControl.rflOther_f9_2 {V : Ty → Type} {S : Sys V} {τ : Ty} :
    type_of% (@_root_.PM.F9.f9_2 V S Reading.printed τ) :=
  fun φ y => Star9Fidelity.link S (Star9Fidelity.Rho.ofLists [] [φ] [y]) Star9Cert.Closed.PM.F9.f9_2 (@rfl Bool (true && true))

open Lean Elab Command Star9Fidelity.Gate

run_cmd do
  let env ← getEnv
  let (pairs, pre) ← match restatedOfModule env `Star9Fidelity.Rederive with
    | .ok p => pure p
    | .error e => throwError "STAR9FID cannot list Star9Fidelity.Rederive: {e}"
  gate { badControl := some `Star9FidelityControl.bad_f9_2,
         shapeControl := some (`Star9FidelityControl.deadHave_f9_2, `PM.F9.f9_2),
         readingControl := some (`PM.F9.f9_21, `PM.F9.f9_22),
         shapeMutationControls := true,
         shapeDeclared := #[
           (`Star9FidelityControl.otherClosed_f9_2, `PM.F9.f9_2, "derivation"),
           (`Star9FidelityControl.wrappedClosed_f9_2, `PM.F9.f9_2, "derivation"),
           (`Star9FidelityControl.rhoTwice_f9_2, `PM.F9.f9_2, "rho-twice"),
           (`Star9FidelityControl.rflWrapped_f9_2, `PM.F9.f9_2, "rfl-head"),
           (`Star9FidelityControl.rflOther_f9_2, `PM.F9.f9_2, "rfl-term")] } pairs pre
