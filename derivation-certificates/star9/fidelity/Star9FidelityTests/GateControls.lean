import Star9Fidelity

/-!
# Star9FidelityTests/GateControls.lean (star9-certificates-fidelity)

Controls on the fidelity gate's classifier.
Not in any library: run by
this project's unpublished fidelity build script with `lake env lean`. It fails (an error) unless every
control holds; lines for the script start with `STAR9FID`.

- Negative: two theorems declared here under the subject's namespace whose last name components
  are those of auto-generated constructor lemmas, `PM.F9.f9_2.inj` (under a subject theorem) and
  `PM.F9.Reading.printed.sizeOf_spec` (under a subject definition); neither is auto-generated, so
  gate (2)'s `classify` must forbid both.
- Positive: every constant of the subject's modules whose last component is `injEq`, `inj`,
  `noConfusion` or `sizeOf_spec` and whose prefix is an inductive type or constructor of the
  subject (the auto-generated ones); `classify` must allow each, and there must be at least one.
-/

open PM PM.F9

/-- not auto-generated: a theorem under the subject's theorem `PM.F9.f9_2` -/
theorem PM.F9.f9_2.inj : True := trivial
/-- not auto-generated: a theorem under the subject's definition `PM.F9.Reading.printed` -/
theorem PM.F9.Reading.printed.sizeOf_spec : True := trivial

open Lean Elab Command Meta Star9Fidelity.Gate

/-- `inductive type` or `constructor` for those kinds, `none` otherwise -/
def Star9FidelityGateControls.typeOrCtor : ConstantInfo → Option String
  | .inductInfo _ => some "inductive type"
  | .ctorInfo _ => some "constructor"
  | .defnInfo _ => none
  | .thmInfo _ => none
  | .opaqueInfo _ => none
  | .axiomInfo _ => none
  | .quotInfo _ => none
  | .recInfo _ => none

run_cmd do
  let env ← getEnv
  let mut problems : Array String := #[]
  -- negatives
  let mut caught : Nat := 0
  let negs : Array Name := #[`PM.F9.f9_2.inj, `PM.F9.Reading.printed.sizeOf_spec]
  for n in negs do
    match env.find? n with
    | none => problems := problems.push s!"control constant {n} not declared"
    | some ci =>
      let (why, auto) ← liftTermElabM (classify n ci)
      match why with
      | some w =>
        caught := caught + 1
        IO.println s!"STAR9FID control auto-name {n}: forbidden ({w}) caught pass"
      | none =>
        IO.println s!"STAR9FID control auto-name {n}: allowed{if auto then " by the auto-generated list" else ""} NOT caught FAIL"
        problems := problems.push s!"{n} is allowed"
  IO.println s!"STAR9FID control auto-name negatives caught={caught} of {negs.size}"
  -- positives: the subject's auto-generated constructor lemmas
  let mut npos : Nat := 0
  let mut allowed : Nat := 0
  let mut sample : Array Name := #[]
  for m in subjectModules env do
    match moduleConstsAll env m with
    | .error e => problems := problems.push e
    | .ok cs =>
      for n in cs do
        match n with
        | .str p s =>
          if autoSuffixes.contains s then
            match env.find? p with
            | some pci =>
              match Star9FidelityGateControls.typeOrCtor pci with
              | some _ =>
                match env.find? n with
                | some ci =>
                  npos := npos + 1
                  let (why, _) ← liftTermElabM (classify n ci)
                  match why with
                  | none =>
                    allowed := allowed + 1
                    if sample.size < 6 then sample := sample.push n
                  | some w => problems := problems.push s!"the auto-generated {n} is forbidden ({w})"
                | none => pure ()
              | none => pure ()
            | none => pure ()
        | _ => pure ()
  IO.println s!"STAR9FID control auto-name positives allowed={allowed} of {npos} (e.g. {sample})"
  if npos == 0 then problems := problems.push "no auto-generated subject lemma found (the positive control is vacuous)"
  for p in problems do IO.println s!"STAR9FID PROBLEM {p}"
  if problems.size == 0 then
    IO.println s!"STAR9FID GATE-CONTROLS pass negatives-caught={caught} positives-allowed={allowed}"
  else
    throwError "STAR9FID GATE-CONTROLS FAIL: {problems.size} problems; the first: {problems[0]!}"

/-! the classifier on names Lean never generates, given as a name list (not
declared; each must be absent from the environment, so none is a real lemma): `noConfusion` under a
Prop inductive (`PM.F9.Thm9`, `PM.F9.Merge`), `inj`/`injEq`/`sizeOf_spec` under a constructor of a
Prop inductive (`PM.F9.Thm9.taut`, one field), `inj`/`injEq` under a nullary constructor
(`PM.F9.Defs.printed`). Lean 4.34.1 generates `inj`/`injEq` only for a constructor with a field of a
non-predicate inductive (src/Lean/Meta/Injective.lean, `mkInjectiveTheorems`), `sizeOf_spec` for
every constructor of a non-predicate inductive, nullary ones included (src/Lean/Meta/SizeOf.lean,
`mkSizeOfSpecTheorems`), and `noConfusion` only for a non-Prop inductive, tagged
(src/Lean/Meta/Constructions/NoConfusion.lean, `markNoConfusion`). `isAutoLemma` must refuse each.
Then a census of the subject's real ones by kind, measured: inductive types Prop or not (by
`forallTelescopeReducing`, apart from the gate's own test), constructors with fields or none, and
which auto-generated names exist; every existing one must be allowed (the positive control above
counts them too). -/

/-- the inductive type's values are proofs: its type ends, under its binders, in `Prop` -/
def Star9FidelityGateControls.inductIsPropM (iv : InductiveVal) : MetaM Bool :=
  forallTelescopeReducing iv.type fun _ b => pure (b == .sort .zero)

run_cmd do
  let env ← getEnv
  let mut problems : Array String := #[]
  let negs : Array (Name × String) := #[
    (`PM.F9.Thm9.noConfusion, "noConfusion under a Prop inductive"),
    (`PM.F9.Merge.noConfusion, "noConfusion under a Prop inductive"),
    (`PM.F9.Thm9.taut.inj, "inj under a constructor of a Prop inductive"),
    (`PM.F9.Thm9.taut.injEq, "injEq under a constructor of a Prop inductive"),
    (`PM.F9.Thm9.taut.sizeOf_spec, "sizeOf_spec under a constructor of a Prop inductive"),
    (`PM.F9.Defs.printed.inj, "inj under a nullary constructor"),
    (`PM.F9.Defs.printed.injEq, "injEq under a nullary constructor")]
  let mut caught : Nat := 0
  for (n, why) in negs do
    if env.contains n then
      IO.println s!"STAR9FID control auto-name-list {n} ({why}): IN the environment, not a control FAIL"
      problems := problems.push s!"the control name {n} exists"
    else if isAutoLemma env n then
      IO.println s!"STAR9FID control auto-name-list {n} ({why}): allowed by isAutoLemma NOT caught FAIL"
      problems := problems.push s!"{n} ({why}) is allowed by isAutoLemma"
    else
      caught := caught + 1
      IO.println s!"STAR9FID control auto-name-list {n} ({why}): refused by isAutoLemma caught pass"
  IO.println s!"STAR9FID control auto-name-list caught={caught} of {negs.size}"
  -- the census
  let mut cells : Array (String × Nat × Nat) := #[]
  let bump := fun (cs : Array (String × Nat × Nat)) (k : String) (present : Bool) =>
    match cs.findIdx? (fun c => c.1 == k) with
    | some i => cs.modify i (fun c => (c.1, c.2.1 + (if present then 1 else 0), c.2.2 + 1))
    | none => cs.push (k, (if present then 1 else 0), 1)
  let mut existing : Array Name := #[]
  let mut refusedReal : Array Name := #[]
  for m in subjectModules env do
    match moduleConstsAll env m with
    | .error e => problems := problems.push e
    | .ok cs =>
      for n in cs do
        match env.find? n with
        | some (.inductInfo iv) =>
          let isP ← liftTermElabM (Star9FidelityGateControls.inductIsPropM iv)
          let kT := if isP then "Prop inductive" else "non-Prop inductive"
          let nc := n ++ `noConfusion
          cells := bump cells s!"{kT}: noConfusion" (env.contains nc)
          if env.contains nc then
            existing := existing.push nc
            if !isAutoLemma env nc then refusedReal := refusedReal.push nc
          for c in iv.ctors do
            match env.find? c with
            | some (.ctorInfo cv) =>
              let kC := if cv.numFields == 0 then "nullary constructor" else "constructor with fields"
              for s in #["inj", "injEq", "sizeOf_spec"] do
                let ln := Name.str c s
                cells := bump cells s!"{kC} of a {kT}: {s}" (env.contains ln)
                if env.contains ln then
                  existing := existing.push ln
                  if !isAutoLemma env ln then refusedReal := refusedReal.push ln
            | _ => problems := problems.push s!"constructor {c} of {n} is not a constructor"
        | _ => pure ()
  for (k, h, t) in cells do
    IO.println s!"STAR9FID auto-name census {k}: exist {h} of {t}"
  IO.println s!"STAR9FID auto-name census existing={existing.size} refused-by-isAutoLemma={refusedReal.size} {refusedReal}"
  IO.println s!"STAR9FID auto-name census Lean core, nullary constructors: Bool.false.sizeOf_spec {env.contains `Bool.false.sizeOf_spec}, Option.none.sizeOf_spec {env.contains `Option.none.sizeOf_spec}, List.nil.sizeOf_spec {env.contains `List.nil.sizeOf_spec}"
  if refusedReal.size > 0 then problems := problems.push s!"real auto-generated names refused: {refusedReal}"
  if existing.size == 0 then problems := problems.push "the census found no auto-generated subject name (vacuous)"
  for p in problems do IO.println s!"STAR9FID PROBLEM {p}"
  if problems.size == 0 then
    IO.println s!"STAR9FID AUTO-NAME-LIST pass caught={caught} of {negs.size} census-existing={existing.size}"
  else
    throwError "STAR9FID AUTO-NAME-LIST FAIL: {problems.size} problems; the first: {problems[0]!}"

/-! The reading survey (informational: it fails on no finding; the gate's own
reading control, in Star9Fidelity/GateRun.lean, is the check). For each of the 27 restatements
whose subject statement has a reading binder, against the subject's declared type at
`Reading.convention` and at `Reading.withSwitch`: is the type `Expr`-different, not definitionally
equal (always, through `Thm9 S R`'s reading parameter), and is `Thm9`'s formula argument not
definitionally equal (the readings really differ in the formula)? -/

run_cmd do
  let env ← getEnv
  let (pairs, _) ← match restatedOfModule env `Star9Fidelity.Rederive with
    | .ok p => pure p
    | .error e => throwError "cannot list Star9Fidelity.Rederive: {e}"
  for rd in #[`PM.F9.Reading.convention, `PM.F9.Reading.withSwitch] do
    let mut exprDiff : Nat := 0
    let mut typeDiff : Nat := 0
    let mut fDiff : Array Name := #[]
    let mut fSame : Array Name := #[]
    let mut unread : Array Name := #[]
    let mut n : Nat := 0
    for (r, s) in pairs do
      if s == Star9Fidelity.Gate.noReading then continue
      match env.find? r, env.find? s with
      | some cr, some cs =>
        match expectedTypeAt s.toString cs.type true (.const rd []) with
        | .ok other =>
          n := n + 1
          if !(cr.type == other) then exprDiff := exprDiff + 1
          let same ← liftTermElabM <| try withTransparency .default (isDefEq cr.type other) catch _ => pure true
          if !same then typeDiff := typeDiff + 1
          match (← liftTermElabM <| formulaDiffers cr.type other) with
          | some true => fDiff := fDiff.push s
          | some false => fSame := fSame.push s
          | none => unread := unread.push s
        | .error _ => unread := unread.push s
      | _, _ => unread := unread.push s
    IO.println s!"STAR9FID reading-survey {rd}: of {n}, types Expr-different {exprDiff}, not definitionally equal {typeDiff}; formulas not definitionally equal {fDiff.size} {fDiff}; formulas definitionally equal {fSame.size} {fSame}; no reading {unread}"
