import Fidelity.NoSubjectWalk
import Fidelity.Translate

/-!
# FidelityTests/NoSubjectControl.lean (derivation-certificates-fidelity)

The positive controls of the no-subject-proof gate, for both of its walks:

- deliberately bad "re-derivations" of ✱2·06 that use the subject's own proof, one directly and
  one through a helper theorem (so only a transitive walk sees it): the roots walk must name
  `PM.t2_06`, and so must the subject walk;
- (0.2.0) theorems that use a subject theorem which is NOT a root,
  `PM.sound` (PM/Basic.lean), directly and through a helper: the roots walk reaches no root (so
  that walk alone would let them pass), and the subject walk must name `PM.sound`;
- (0.2.1) a proof stored as a DEFINITION under `PM` (so the
  walk counts it as a subject constant): `PM.FidelityControlPropDef`, a `def` whose type is the
  proposition `PM.Thm ((p ∨ p) ⊃ p)`, proved from the constructor `PM.Thm.taut` alone, and a
  theorem `FidelityControl.viaPropDef` that uses it. The roots walk reaches no root; the subject
  walk must name `PM.FidelityControlPropDef`, for the reason "definition whose type is a
  proposition" (the 0.2.0 split by kind would have listed it as allowed: the control prints that
  it is not a theorem, and fails unless it is a `def`). No subject module declares such a
  constant, so this control plants one; the classifier is also applied to `PM.sound`'s own type
  presented as a definition (`ConstantInfo.defnInfo`) and must say forbidden;
- the classifier's exceptions, which must stay allowed: a constructor of `PM.Thm` (`PM.Thm.taut`),
  its recursor `PM.Thm.rec`, a statement definition (`PM.s2_06`), and `PM.F.imp`; and `PM.sound`
  itself must be forbidden as a theorem;
- (0.2.2) the exceptions stay narrow: another inductive
  predicate planted under `PM`, `PM.FidelityControlPred : PM.F → Prop` with one constructor
  `mk (p q : PM.F)`, must have its constructor and its recursor `PM.FidelityControlPred.rec`
  classified forbidden ("constructor/recursor whose type is a proposition"; the field `q` does not
  occur in the index, so the predicate eliminates only into `Prop` and its recursor's type is a
  proposition; the control checks first that the two are a constructor and a recursor of that
  predicate); and a propositional auxiliary of `PM.Thm` that is neither one of its constructors
  nor `PM.Thm.rec` (`PM.Thm.casesOn`, or `PM.Thm.recOn` if `casesOn` is absent; the line names
  which) must be classified forbidden;
- a clean theorem (`Fidelity.thm_iff_deriv`) must reach no root and no forbidden subject constant.

Run with `lake env lean`; it fails (an error,
non-zero exit) unless every case comes out as wanted. Lines for the script start with
`NOSUBJ-CONTROL`.
-/

theorem FidelityControl.direct : type_of% @_root_.PM.t2_06 := fun p q r => _root_.PM.t2_06 p q r

theorem FidelityControl.helper (p q r : PM.F) : PM.Thm (PM.s2_06 p q r) := _root_.PM.t2_06 p q r

theorem FidelityControl.indirect : type_of% @_root_.PM.t2_06 := fun p q r => FidelityControl.helper p q r

theorem FidelityControl.viaSound {p : PM.F} (h : PM.Thm p) (v : String → Bool) :
    PM.F.eval v p = true := _root_.PM.sound h v

theorem FidelityControl.soundHelper {p : PM.F} (h : PM.Thm p) (v : String → Bool) :
    PM.F.eval v p = true := _root_.PM.sound h v

theorem FidelityControl.viaSoundIndirect {p : PM.F} (h : PM.Thm p) (v : String → Bool) :
    PM.F.eval v p = true := FidelityControl.soundHelper h v

-- The linter's advice (use `theorem`) is exactly the defect this control plants on purpose.
set_option linter.defProp false in
/-- A proof stored as a definition, named under `PM` so the walk counts it as the subject's. -/
def PM.FidelityControlPropDef (p : PM.F) : PM.Thm (PM.F.imp (PM.F.or p p) p) := PM.Thm.taut p

theorem FidelityControl.viaPropDef (p : PM.F) : PM.Thm (PM.F.imp (PM.F.or p p) p) :=
  PM.FidelityControlPropDef p

/-- An inductive predicate other than `PM.Thm`, named under `PM` (0.2.2): the classifier's
exceptions must not reach its constructor or its recursor. The field `q` does not occur in the
index, so this predicate eliminates only into `Prop`. -/
inductive PM.FidelityControlPred : PM.F → Prop
  | mk (p q : PM.F) : PM.FidelityControlPred p

open Lean Elab Command Fidelity.Walk

/-- How a case must come out: `rootWanted` a root the roots walk must reach (or `none`: it must
reach no root); `subjWanted` a forbidden subject constant the subject walk must reach, with a word
its reason must contain (or `none`: it must reach none). -/
structure FidelityControlCase where
  name : Name
  rootWanted : Option Name
  subjWanted : Option (Name × String)

run_cmd do
  let env ← getEnv
  let file ← getFileName
  let dir := (System.FilePath.mk file).parent.getD "."
  let roots ← readRoots (dir / ".." / "roots-star1-5-no-hy-195.txt")
  let subj ← match subjectConsts env with
    | .ok p => pure p.1
    | .error e => throwError "NOSUBJ-CONTROL cannot list the subject's constants: {e}"
  let cases : Array FidelityControlCase := #[
    { name := `FidelityControl.direct, rootWanted := some `PM.t2_06, subjWanted := some (`PM.t2_06, "theorem") },
    { name := `FidelityControl.indirect, rootWanted := some `PM.t2_06, subjWanted := some (`PM.t2_06, "theorem") },
    { name := `FidelityControl.viaSound, rootWanted := none, subjWanted := some (`PM.sound, "theorem") },
    { name := `FidelityControl.viaSoundIndirect, rootWanted := none, subjWanted := some (`PM.sound, "theorem") },
    { name := `FidelityControl.viaPropDef, rootWanted := none,
      subjWanted := some (`PM.FidelityControlPropDef, "definition whose type is a proposition") },
    { name := `Fidelity.thm_iff_deriv, rootWanted := none, subjWanted := none }]
  let mut bad : Nat := 0
  for c in cases do
    match closureOrdered env #[c.name] with
    | .ok (s, o) =>
      let h := hits s roots
      let st := (← liftTermElabM <| subjectReached env subj o).1
      let okRoots := match c.rootWanted with
        | some r => h.contains r
        | none => h.size == 0
      let okSubj := match c.subjWanted with
        | some (t, why) => st.any (fun p => p.1 == t && (p.2.splitOn why).length > 1)
        | none => st.size == 0
      let ok := okRoots && okSubj
      let wantR := match c.rootWanted with | some r => s!"reach root {r}" | none => "no root"
      let wantS := match c.subjWanted with
        | some (t, why) => s!"reach forbidden subject constant {t} ({why})"
        | none => "no forbidden subject constant"
      IO.println s!"NOSUBJ-CONTROL {c.name} roots-reached={h} subject-forbidden-reached={st} want=({wantR}; {wantS}) {if ok then "pass" else "FAIL"}"
      if !ok then bad := bad + 1
    | .error e =>
      IO.println s!"NOSUBJ-CONTROL {c.name} walk failed: {e} FAIL"
      bad := bad + 1
  -- the planted propositional definition: a definition (not a theorem), so only the 0.2.1 rule
  -- (its type is a proposition) can forbid it
  let pdKindOk := match env.find? `PM.FidelityControlPropDef with
    | some ci@(.defnInfo _) => !isTheorem ci
    | _ => false
  IO.println s!"NOSUBJ-CONTROL PM.FidelityControlPropDef is a definition and not a theorem (so the 0.2.0 split by kind allowed it): {pdKindOk} {if pdKindOk then "pass" else "FAIL"}"
  if !pdKindOk then bad := bad + 1
  -- the classifier on single constants
  let soundAsDef ← match env.find? `PM.sound with
    | some ci => pure (ConstantInfo.defnInfo
        { name := `PM.sound, levelParams := ci.levelParams, type := ci.type,
          value := mkConst `PM.sound (ci.levelParams.map mkLevelParam), hints := .abbrev, safety := .safe })
    | none => throwError "NOSUBJ-CONTROL no PM.sound"
  let reasonOf : Name → CommandElabM (Option String) := fun n => do
    match env.find? n with
    | some ci => liftTermElabM <| forbiddenReason ci
    | none => throwError "NOSUBJ-CONTROL no {n}"
  -- (0.2.2) the planted inductive predicate: its constructor and recursor really are a
  -- constructor and the recursor of PM.FidelityControlPred (so the classifier lines below test
  -- the exceptions' narrowness, not some other rule)
  let predKindOk := match env.find? `PM.FidelityControlPred.mk, env.find? `PM.FidelityControlPred.rec with
    | some (.ctorInfo c), some (.recInfo r) =>
      c.induct == `PM.FidelityControlPred && r.name == `PM.FidelityControlPred.rec
    | _, _ => false
  IO.println s!"NOSUBJ-CONTROL PM.FidelityControlPred.mk is a constructor and PM.FidelityControlPred.rec the recursor of PM.FidelityControlPred: {predKindOk} {if predKindOk then "pass" else "FAIL"}"
  if !predKindOk then bad := bad + 1
  -- (0.2.2) a propositional auxiliary of PM.Thm that is neither a constructor nor PM.Thm.rec
  let auxName ← match [`PM.Thm.casesOn, `PM.Thm.recOn].find? env.contains with
    | some n => pure n
    | none => throwError "NOSUBJ-CONTROL neither PM.Thm.casesOn nor PM.Thm.recOn is in the environment"
  let auxKind := match env.find? auxName with
    | some ci => kindName ci
    | none => "absent"
  -- (what, reason, want forbidden, a text the reason must contain or "")
  let classified : Array (String × Option String × Bool × String) := #[
    ("PM.sound presented as a definition", ← liftTermElabM <| forbiddenReason soundAsDef, true, ""),
    ("PM.sound", ← reasonOf `PM.sound, true, ""),
    ("PM.Thm.taut", ← reasonOf `PM.Thm.taut, false, ""),
    ("PM.Thm.rec", ← reasonOf `PM.Thm.rec, false, ""),
    ("PM.s2_06", ← reasonOf `PM.s2_06, false, ""),
    ("PM.F.imp", ← reasonOf `PM.F.imp, false, ""),
    ("PM.FidelityControlPred.mk (constructor of another inductive predicate)",
      ← reasonOf `PM.FidelityControlPred.mk, true, "constructor whose type is a proposition"),
    ("PM.FidelityControlPred.rec (recursor of another inductive predicate)",
      ← reasonOf `PM.FidelityControlPred.rec, true, "recursor whose type is a proposition"),
    (s!"{auxName} ({auxKind}; an auxiliary of PM.Thm, not a constructor or PM.Thm.rec)",
      ← reasonOf auxName, true, "")]
  for (what, r, wantForbidden, word) in classified do
    let wordOk := word == "" || (match r with | some why => (why.splitOn word).length > 1 | none => false)
    let ok := r.isSome == wantForbidden && wordOk
    let got := match r with | some why => s!"forbidden ({why})" | none => "allowed"
    let wantW := if word == "" then "" else s!" ({word})"
    IO.println s!"NOSUBJ-CONTROL classify {what}: {got} want {if wantForbidden then "forbidden" else "allowed"}{wantW} {if ok then "pass" else "FAIL"}"
    if !ok then bad := bad + 1
  let total := cases.size + 2 + classified.size
  if bad == 0 then
    IO.println s!"NOSUBJ-CONTROL VERDICT pass cases={cases.size} checks={total}"
  else
    throwError "NOSUBJ-CONTROL VERDICT FAIL: {bad} of {total} checks"
