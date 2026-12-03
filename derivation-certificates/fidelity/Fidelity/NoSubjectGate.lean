import Lean
import Fidelity.NoSubjectWalk

/-!
# Fidelity.NoSubjectGate (derivation-certificates-fidelity)

The no-subject-proof gate's decision code, moved out of
Fidelity/NoSubjectProof.lean in 0.2.1 so that one entry point,
`Fidelity.Gate.gate`, runs both on the real re-derivations (NoSubjectProof.lean) and on a list
holding one deliberately bad re-derivation (FidelityTests/MustFail/GateBadRederive.lean, which
must fail; its twin must pass): the gate's own failure path is exercised end to end.

Given pairs (re-derived theorem, subject theorem it re-derives) and the roots list, `gate` prints
`NOSUBJ` lines and fails (an error) unless all of these hold:

- count: the pairs' subject names are exactly the roots, with no duplicate;
- every root is in the environment, and each re-derived theorem has the very type of its subject
  theorem (`Expr` equality);
- the roots walk: the transitive closure of the constants the re-derived theorems reach contains
  none of the roots. Since 0.2.1 a union closure that reaches a root is itself a problem (before,
  only the per-theorem loop that names which theorem recorded one);
- the subject walk: the same closure reaches no forbidden subject constant (a theorem of the
  subject, or since 0.2.1 any subject constant whose type is a proposition other than the
  constructors and recursor of `PM.Thm`: Fidelity.NoSubjectWalk.forbiddenReason); again the union
  result is itself a problem, and each theorem is then walked alone to name which; the allowed
  subject constants are printed on one `NOSUBJ subject-allowed` line;
- (0.2.1) the closed link: for each pair, the closure of the re-derived theorem's VALUE
  contains the closed theorem it should go through: `DerivCert.Closed.<X>` for a library theorem
  `<X>`, `DerivCert.deriv_dist` for `PM.Pf.dist` and `DerivCert.deriv_self_ctx` for
  `PM.Pf.self_ctx` (`expectedLink`), which must exist as a theorem;
- controls in the same environment: the closure reaches the landmarks `Fidelity.thm_iff_deriv`,
  `DerivCert.lib_check`, `DerivCert.check_sound`, `DerivCert.Closed.PM.t2_02`; the walk of the
  subject's own `PM.t2_06` reaches the roots `PM.t2_05` and `PM.t2_04`; the walk of
  `Fidelity.thm_iff_deriv` reaches no root and no forbidden subject constant; the subject modules
  include `PM.Basic` and `PM.Replay2`; every root is a theorem of a subject module; (0.2.1) the
  closed-link check says no to a wrong pair, `Fidelity.PM.t2_06` against
  `DerivCert.Closed.PM.t2_05`, and yes to the right one, against `DerivCert.Closed.PM.t2_06`.

Untrusted tooling: nothing here is a premise of any theorem.
-/

namespace Fidelity.Gate
open Lean Elab Command Fidelity.Walk

/-- The theorems module `mod` declares, as pairs (`Fidelity.<X>`, `<X>`), and the problems with
the rest of what it declares (a non-theorem, a theorem outside the `Fidelity` namespace). -/
def rederivedOfModule (env : Environment) (mod : Name) :
    Except String (Array (Name × Name) × Array String) := do
  let declared ← moduleConsts env mod
  let mut pairs : Array (Name × Name) := #[]
  let mut problems : Array String := #[]
  for n in declared do
    match env.find? n with
    | some (.thmInfo _) =>
      if (`Fidelity).isPrefixOf n then pairs := pairs.push (n, n.replacePrefix `Fidelity .anonymous)
      else problems := problems.push s!"theorem outside the Fidelity namespace: {n}"
    | _ => problems := problems.push s!"declared but not a theorem: {n}"
  return (pairs, problems)

/-- The closed theorem the re-derivation of subject theorem `x` must go through. -/
def expectedLink (x : Name) : Name :=
  if x == `PM.Pf.dist then `DerivCert.deriv_dist
  else if x == `PM.Pf.self_ctx then `DerivCert.deriv_self_ctx
  else Name.append `DerivCert.Closed x

/-- Whether the closure of the value of theorem `t` contains theorem `c` (and `c` exists as a
theorem); an error names what is missing. -/
def linkHolds (env : Environment) (t c : Name) : Except String Bool := do
  match env.find? c with
  | some (.thmInfo _) => pure ()
  | _ => throw s!"no theorem {c}"
  match env.find? t with
  | some ci =>
    match valueOf ci with
    | some v =>
      let s ← closure env v.getUsedConstants
      return s.contains c
    | none => throw s!"{t} has no value"
  | none => throw s!"unknown constant {t}"

/-- Run the gate on `pairs` (re-derived theorem, subject theorem), starting from the problems
`pre`; print `NOSUBJ` lines; succeed with the verdict line, or fail with an error naming how many
problems and the first. -/
def gate (pairs : Array (Name × Name)) (pre : Array String) (roots : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let mut problems : Array String := pre
  let thms := pairs.map (·.1)
  let named := pairs.map (·.2)
  -- count gate
  let missing := roots.filter (fun r => !named.contains r)
  let extra := named.filter (fun r => !roots.contains r)
  for r in missing do problems := problems.push s!"root not re-derived: {r}"
  for r in extra do problems := problems.push s!"re-derived but not a root: {r}"
  let mut dupNamed : Nat := 0
  for i in [0:named.size] do
    if (named.extract 0 i).contains named[i]! then dupNamed := dupNamed + 1
  if dupNamed > 0 then problems := problems.push s!"{dupNamed} subject names re-derived more than once"
  IO.println s!"NOSUBJ count rederived={thms.size} pre-problems={pre.size} roots={roots.size} missing={missing.size} extra={extra.size} duplicates={dupNamed}"
  -- every root is a subject constant; same type
  let mut absent : Nat := 0
  let mut typeDiffer : Nat := 0
  for (n, s) in pairs do
    match env.find? s, env.find? n with
    | some cs, some cn =>
      if !(cs.type == cn.type) then
        typeDiffer := typeDiffer + 1
        problems := problems.push s!"type differs from the subject's: {n}"
    | _, _ =>
      absent := absent + 1
      problems := problems.push s!"no subject constant for {n}, or {n} itself missing"
  for r in roots do
    if !env.contains r then problems := problems.push s!"root not in the environment: {r}"
  IO.println s!"NOSUBJ types same={thms.size - typeDiffer - absent} differ={typeDiffer} subject-absent={absent}"
  -- the roots walk, all at once
  let (union, order) ← match closureOrdered env thms with
    | .ok p => pure p
    | .error e => throwError "NOSUBJ walk failed: {e}"
  let reached := hits union roots
  let landmarks : Array Name :=
    #[`Fidelity.thm_iff_deriv, `DerivCert.lib_check, `DerivCert.check_sound, `DerivCert.Closed.PM.t2_02]
  let seenMarks := hits union landmarks
  IO.println s!"NOSUBJ walk theorems={thms.size} closure-constants={order.size} roots-reached={reached.size} landmarks-reached={seenMarks.size}/{landmarks.size}"
  if seenMarks.size != landmarks.size then
    problems := problems.push s!"the walk did not reach {landmarks.filter (fun m => !seenMarks.contains m)}"
  if reached.size > 0 then
    problems := problems.push s!"the union walk reaches the roots {reached}"
    for n in thms do
      match closure env #[n] with
      | .ok s =>
        let h := hits s roots
        if h.size > 0 then
          IO.println s!"NOSUBJ REACHES {n} -> {h}"
          problems := problems.push s!"{n} reaches subject theorems {h}"
      | .error e => problems := problems.push s!"walk of {n} failed: {e}"
  -- the subject walk: no forbidden subject constant (a theorem, or a propositional constant)
  let smods := subjectModules env
  let (subj, nsubj, nsubjThm) ← match subjectConsts env with
    | .ok p => pure p
    | .error e => throwError "NOSUBJ cannot list the subject's constants: {e}"
  IO.println s!"NOSUBJ subject modules={smods.size} {smods} constants={nsubj} theorems={nsubjThm}"
  let wantMods : Array Name := #[`PM.Basic, `PM.Replay2]
  if !(wantMods.all smods.contains) then
    problems := problems.push s!"control: the subject modules {smods} lack one of {wantMods}"
  let rootsCounted := roots.filter (fun r => match env.find? r with
    | some ci => subj.contains r && isTheorem ci
    | none => false)
  IO.println s!"NOSUBJ control roots-counted-as-subject-theorems={rootsCounted.size}/{roots.size} {if rootsCounted.size == roots.size && roots.size > 0 then "pass" else "FAIL"}"
  if !(rootsCounted.size == roots.size && roots.size > 0) then
    problems := problems.push s!"control: only {rootsCounted.size} of {roots.size} roots are theorems of a subject module"
  let (sForb, sAllowed) ← liftTermElabM <| subjectReached env subj order
  IO.println s!"NOSUBJ subject-walk forbidden-reached={sForb.size} allowed-reached={sAllowed.size}"
  IO.println s!"NOSUBJ subject-allowed {sAllowed}"
  if sForb.size > 0 then
    IO.println s!"NOSUBJ subject-forbidden-reached {sForb}"
    problems := problems.push s!"the union walk reaches forbidden subject constants {sForb.map (·.1)}"
    for n in thms do
      match closureOrdered env #[n] with
      | .ok (_, o) =>
        let h := (← liftTermElabM <| subjectReached env subj o).1
        if h.size > 0 then
          IO.println s!"NOSUBJ REACHES-SUBJECT-FORBIDDEN {n} -> {h}"
          problems := problems.push s!"{n} reaches forbidden subject constants {h.map (·.1)}"
      | .error e => problems := problems.push s!"walk of {n} failed: {e}"
  -- the closed link (0.2.1): each re-derivation goes through its own closed theorem
  let mut linked : Nat := 0
  let mut nLib : Nat := 0
  let mut nCtx : Nat := 0
  for (n, s) in pairs do
    let c := expectedLink s
    if c == `DerivCert.deriv_dist || c == `DerivCert.deriv_self_ctx then nCtx := nCtx + 1 else nLib := nLib + 1
    match linkHolds env n c with
    | .ok true => linked := linked + 1
    | .ok false =>
      IO.println s!"NOSUBJ UNLINKED {n}: the closure of its value lacks {c}"
      problems := problems.push s!"{n} does not go through {c}"
    | .error e => problems := problems.push s!"closed link of {n}: {e}"
  IO.println s!"NOSUBJ closed-link linked={linked} of {pairs.size} (library {nLib}, context-general {nCtx}; want {roots.size} of {roots.size})"
  -- controls in this environment
  match closure env #[`PM.t2_06] with
  | .ok s =>
    let h := hits s roots
    let want : Array Name := #[`PM.t2_05, `PM.t2_04]
    let ok := want.all h.contains
    IO.println s!"NOSUBJ control subject-PM.t2_06 roots-reached={h} wanted={want} {if ok then "pass" else "FAIL"}"
    if !ok then problems := problems.push "control: the walk of PM.t2_06 did not reach PM.t2_05 and PM.t2_04"
  | .error e => problems := problems.push s!"control walk failed: {e}"
  match closureOrdered env #[`Fidelity.thm_iff_deriv] with
  | .ok (s, o) =>
    let h := hits s roots
    let st := (← liftTermElabM <| subjectReached env subj o).1
    let ok := h.size == 0 && st.size == 0
    IO.println s!"NOSUBJ control clean-Fidelity.thm_iff_deriv roots-reached={h.size} subject-forbidden-reached={st.size} {if ok then "pass" else "FAIL"}"
    if !ok then problems := problems.push s!"control: thm_iff_deriv reaches {h} {st}"
  | .error e => problems := problems.push s!"control walk failed: {e}"
  let wrong := linkHolds env `Fidelity.PM.t2_06 `DerivCert.Closed.PM.t2_05
  let right := linkHolds env `Fidelity.PM.t2_06 `DerivCert.Closed.PM.t2_06
  let linkCtlOk := match wrong, right with
    | .ok false, .ok true => true
    | _, _ => false
  let showR := fun (r : Except String Bool) => match r with
    | .ok b => toString b
    | .error e => s!"no reading ({e})"
  IO.println s!"NOSUBJ control closed-link wrong-pair(Fidelity.PM.t2_06, DerivCert.Closed.PM.t2_05)={showR wrong} (want false) right-pair(Fidelity.PM.t2_06, DerivCert.Closed.PM.t2_06)={showR right} (want true) {if linkCtlOk then "pass" else "FAIL"}"
  if !linkCtlOk then problems := problems.push "control: the closed-link check did not tell the wrong pair from the right one"
  for p in problems do IO.println s!"NOSUBJ PROBLEM {p}"
  if problems.size == 0 then
    IO.println s!"NOSUBJ VERDICT pass rederived={thms.size} roots-reached=0 subject-forbidden-reached=0 closed-linked={linked}"
  else
    throwError "NOSUBJ VERDICT FAIL: {problems.size} problems; the first: {problems[0]!}"

end Fidelity.Gate
