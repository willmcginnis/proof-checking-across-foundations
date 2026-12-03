-- star9-certificates-fidelity: CONTROLS, must compile. Run by
-- this project's unpublished fidelity build script with `lake env lean`; in no library.
-- The shape check (Star9Fidelity.Gate.shapeOfValue) runs its
-- comparisons in order and reports the first that fails, so "caught by [tag]" (gate-shape-controls,
-- the Shape* must-fail pairs) names the first comparison, and does not show that no later one would
-- catch the same value. Here, for each comparison, a value changed from a real restatement is caught
-- by that comparison and PASSES the shape check with only that comparison turned off
-- (`shapeOfValueR (· == tag)`, a mock): that comparison alone catches it, for eleven of the twelve
-- comparisons. The twelfth cannot be isolated: a binder listed twice ([rho-twice]) always also fails
-- [rho-missing], one of two ways: its length test, when the copy is added so the lists hold more
-- entries than there are binders, or its missing-binder test, when the copy takes another binder's
-- place so the length still equals the number of binders. So with [rho-twice] off it is still
-- caught, by [rho-missing]; that is required here (the case below adds the copy). Then, informational and checked: for the seven changed values
-- of gate-shape-controls and the six declared must-fail fixtures, the list of comparisons each
-- violates (turning off the reported one, again and again, until the check passes or stops).
import Star9Fidelity
open PM PM.F9
open Lean Elab Command Star9Fidelity.Gate

/-- a copy of the proof of `Star9Cert.Closed.PM.F9.f9_2` (entry 0 of the library), under another name -/
theorem Star9FidelityIso.alt_f9_2 : type_of% @Star9Cert.Closed.PM.F9.f9_2 :=
  Star9Cert.Entry9.closed (Star9Cert.check9_sound_get Star9Cert.libP_check Star9Cert.lib9_check 0 (by decide))

-- the declared values of the six must-fail fixtures (each the same line as in its MustFail/ file)
theorem Star9FidelityIso.deadHave_f9_2 {V : Ty → Type} {S : Sys V} {τ : Ty} : type_of% (@_root_.PM.F9.f9_2 V S Reading.printed τ) :=
  fun φ y => have _c := Star9Cert.Closed.PM.F9.f9_2; Star9Fidelity.link S (Star9Fidelity.Rho.ofLists [] [φ] [y]) Star9FidelityIso.alt_f9_2 rfl
theorem Star9FidelityIso.otherClosed_f9_2 {V : Ty → Type} {S : Sys V} {τ : Ty} : type_of% (@_root_.PM.F9.f9_2 V S Reading.printed τ) :=
  fun φ y => Star9Fidelity.link S (Star9Fidelity.Rho.ofLists [] [φ] [y]) Star9FidelityIso.alt_f9_2 rfl
theorem Star9FidelityIso.wrappedClosed_f9_2 {V : Ty → Type} {S : Sys V} {τ : Ty} : type_of% (@_root_.PM.F9.f9_2 V S Reading.printed τ) :=
  fun φ y => Star9Fidelity.link S (Star9Fidelity.Rho.ofLists [] [φ] [y]) (id Star9Cert.Closed.PM.F9.f9_2) rfl
theorem Star9FidelityIso.rhoTwice_f9_2 {V : Ty → Type} {S : Sys V} {τ : Ty} : type_of% (@_root_.PM.F9.f9_2 V S Reading.printed τ) :=
  fun φ y => Star9Fidelity.link S (Star9Fidelity.Rho.ofLists [] [φ] [y, y]) Star9Cert.Closed.PM.F9.f9_2 rfl
theorem Star9FidelityIso.rflWrapped_f9_2 {V : Ty → Type} {S : Sys V} {τ : Ty} : type_of% (@_root_.PM.F9.f9_2 V S Reading.printed τ) :=
  fun φ y => Star9Fidelity.link S (Star9Fidelity.Rho.ofLists [] [φ] [y]) Star9Cert.Closed.PM.F9.f9_2 (id rfl)
theorem Star9FidelityIso.rflOther_f9_2 {V : Ty → Type} {S : Sys V} {τ : Ty} : type_of% (@_root_.PM.F9.f9_2 V S Reading.printed τ) :=
  fun φ y => Star9Fidelity.link S (Star9Fidelity.Rho.ofLists [] [φ] [y]) Star9Cert.Closed.PM.F9.f9_2 (@rfl Bool (true && true))

namespace Star9FidelityIso

/-- every comparison's tag, in the order the check runs them -/
def allTags : Array String := #["lambdas", "head", "vst", "rho-head", "rho-vt", "rho-elem", "rho-twice",
  "rho-missing", "rho-order", "derivation", "rfl-head", "rfl-term"]

/-- the tag of problem text `p`: the first tag it names, if any -/
def tagOf (p : String) : Option String := allTags.find? (fun tg => taggedWith p tg)

/-- `Rho.ofLists`'s argument `r` changed by `g`, and the copy of it in the last argument (the
elaborated rfl) changed alike, so only the targeted comparison sees a change -/
def changeRho (g : Expr → Option Expr) (a : Array Expr) : Option (Array Expr) :=
  if a.size != 8 then none
  else
    let r := a[3]!.consumeMData
    match g r with
    | none => none
    | some r2 =>
      let h2 := (a[7]!).replace fun e => if e.consumeMData == r then some r2 else none
      (replaceArg a 3 r2).bind fun a2 => replaceArg a2 7 h2

/-- `Rho.ofLists`'s five arguments changed by `f` -/
def rhoArgs (f : Array Expr → Option (Array Expr)) (r : Expr) : Option Expr :=
  let ra := r.getAppArgs
  if !(r.getAppFn.isConstOf `Star9Fidelity.Rho.ofLists) || ra.size != 5 then none
  else (f ra).map fun ra2 => mkAppN r.getAppFn ra2

/-- `Rho.ofLists`'s head constant renamed `n` (same levels and arguments) -/
def rhoRename (n : Name) (r : Expr) : Option Expr :=
  match r.getAppFn with
  | .const m us => if m == `Star9Fidelity.Rho.ofLists then some (mkAppN (.const n us) r.getAppArgs) else none
  | _ => none

/-- the value with the head constant `Star9Fidelity.link` renamed `n` (same levels, same 8 arguments) -/
def headRename (n : Name) (v : Expr) : Option Expr :=
  let (bs, body) := peelLams v
  match body.getAppFn with
  | .const m us => if m == `Star9Fidelity.link then some (wrapLams bs (mkAppN (.const n us) body.getAppArgs)) else none
  | _ => none

/-- the value with `Rho.ofLists`'s three lists emptied and the inner lambdas (the statement's letters)
dropped: `fun V S τ => link V S τ (Rho.ofLists V τ [] [] []) Γ φ c h`; `none` if the body still used
an inner variable -/
def dropInner (v : Expr) : Option Expr :=
  let (bs, body) := peelLams v
  if bs.size < 4 then none
  else
    let k := bs.size - 3
    let empties : Array Expr → Option (Array Expr) := fun ra => do
      let p ← relist ra[2]! #[]
      let f ← relist ra[3]! #[]
      let x ← relist ra[4]! #[]
      some #[ra[0]!, ra[1]!, p, f, x]
    match changeRho (rhoArgs empties) (body.getAppArgs.map (·.consumeMData)) with
    | none => none
    | some a2 =>
      let body2 := mkAppN body.getAppFn a2
      if (List.range k).any (fun i => body2.hasLooseBVar i) then none
      else some (wrapLams (bs.extract 0 3) (body2.lowerLooseBVars k k))

/-- the last argument's head constant (`rfl`) renamed `n`, same levels and arguments -/
def rflRename (n : Name) (a : Array Expr) : Option (Array Expr) :=
  if a.size != 8 then none
  else match a[7]!.getAppFn with
    | .const _ us => replaceArg a 7 (mkAppN (.const n us) a[7]!.getAppArgs)
    | _ => none

/-- ✱9·2's restatement (binders V S τ φ y, so k = 2 and `.bvar 2` is τ) and ✱9·4's (two proposition
letters, for the order) -/
def base1 : Name × Name := mutBase1
def base2 : Name × Name := mutBase2

/-- one isolation control: `change` makes a value of `base`'s restatement that the comparison `tag`
catches; with only `tag` off the check must pass it (`still = none`) or, for [rho-twice], still
catch it by `still` -/
structure Iso where
  label : String
  base : Name × Name
  tag : String
  change : Expr → Option Expr
  still : Option String := none

def isos : Array Iso := #[
  { label := "lambdas: no letters (three lambdas, the lists empty)", base := base1, tag := "lambdas",
    change := dropInner },
  { label := "head: link's constant renamed", base := base1, tag := "head",
    change := headRename `Star9Fidelity.linkRenamed },
  { label := "vst: V and S swapped", base := base1, tag := "vst",
    change := fun v => mutateValue v fun a => (replaceArg a 0 (a.getD 1 (.bvar 0))).bind fun a2 => replaceArg a2 1 (a.getD 0 (.bvar 0)) },
  { label := "rho-head: Rho.ofLists's constant renamed (the assignment-head comparison)", base := base1, tag := "rho-head",
    change := fun v => mutateValue v (changeRho (rhoRename `Star9Fidelity.Rho.ofListsRenamed)) },
  { label := "rho-vt: Rho.ofLists's V and τ swapped", base := base1, tag := "rho-vt",
    change := fun v => mutateValue v (changeRho (rhoArgs fun ra => some #[ra[1]!, ra[0]!, ra[2]!, ra[3]!, ra[4]!])) },
  { label := "rho-elem: the proposition list not a list literal", base := base1, tag := "rho-elem",
    change := fun v => mutateValue v (changeRho (rhoArgs fun ra => some #[ra[0]!, ra[1]!, .const `Star9Fidelity.notAListLiteral [], ra[3]!, ra[4]!])) },
  { label := "rho-elem: an extra element that is not a variable", base := base1, tag := "rho-elem",
    change := fun v => mutateValue v (changeRhoList 2 fun es => es.push (.const ``Bool.true [])) },
  { label := "rho-elem: an extra element that is an outer variable (τ)", base := base1, tag := "rho-elem",
    change := fun v => mutateValue v (changeRhoList 2 fun es => es.push (.bvar 2)) },
  { label := "rho-twice: a binder listed twice", base := base1, tag := "rho-twice",
    change := fun v => mutateValue v (changeRhoList 2 fun es => es ++ es), still := some "rho-missing" },
  { label := "rho-missing: a binder missing", base := base1, tag := "rho-missing",
    change := fun v => mutateValue v (changeRhoList 2 fun _ => #[]) },
  { label := "rho-order: two binders swapped", base := base2, tag := "rho-order",
    change := fun v => mutateValue v (changeRhoList 0 fun es => es.reverse) },
  { label := "derivation: another closed theorem", base := base1, tag := "derivation",
    change := fun v => mutateValue v fun a => replaceArg a 6 (.const `Star9Cert.Closed.PM.F9.f9_21 []) },
  { label := "rfl-head: rfl's constant renamed", base := base1, tag := "rfl-head",
    change := fun v => mutateValue v (rflRename `Star9Fidelity.notRfl) },
  { label := "rfl-term: rfl at false", base := base1, tag := "rfl-term",
    change := fun v => mutateValue v fun a => replaceArg a 7 (mkAppN (.const ``rfl [.succ .zero]) #[.const ``Bool [], .const ``Bool.false []]) }]

/-- the comparisons value `v` violates: turn off the reported one and run again, until the check
passes (`true`) or reports a comparison already off or untagged (`false`: it stops there) -/
def violations (t c : Name) (v : Expr) : Array String × Bool := Id.run do
  let mut off : Array String := #[]
  for _ in [0:20] do
    match shapeOfValueR (fun s => off.contains s) t c v with
    | none => return (off, true)
    | some p =>
      match tagOf p with
      | none => return (off, false)
      | some tg =>
        if off.contains tg then return (off, false)
        off := off.push tg
  return (off, false)

def showTags (ts : Array String) : String := " ".intercalate (ts.toList.map fun t => s!"[{t}]")

end Star9FidelityIso

open Star9FidelityIso in
run_cmd do
  let env ← getEnv
  let mut problems : Array String := #[]
  let valOf : Name → Option Expr := fun n => (env.find? n).bind valueOf
  -- the bases pass the check, and pass it with any one comparison off
  let mut basesOk : Nat := 0
  for (b, c) in #[base1, base2] do
    match valOf b with
    | none => problems := problems.push s!"no base {b}"
    | some v =>
      let allPass := allTags.all fun tg => (shapeOfValueR (· == tg) b c v).isNone
      if (shapeOfValue b c v).isNone && allPass then
        basesOk := basesOk + 1
        IO.println s!"STAR9FID shape-isolation base {b}: passes, and passes with each one comparison off pass"
      else
        problems := problems.push s!"base {b} does not pass"
        IO.println s!"STAR9FID shape-isolation base {b}: does not pass FAIL"
  -- one isolation control per comparison
  let mut isolated : Nat := 0
  let mut subsumed : Nat := 0
  let mut tagsIsolated : Array String := #[]
  for m in isos do
    match (valOf m.base.1).bind m.change with
    | none =>
      problems := problems.push s!"isolation {m.label}: the change could not be made"
      IO.println s!"STAR9FID shape-isolation {m.label}: the change could not be made FAIL"
    | some v =>
      let real := shapeOfValue m.base.1 m.base.2 v
      let relaxed := shapeOfValueR (· == m.tag) m.base.1 m.base.2 v
      let realOk := match real with | some p => taggedWith p m.tag | none => false
      let relaxedOk := match m.still, relaxed with
        | none, none => true
        | some st, some p => taggedWith p st
        | _, _ => false
      let realTxt := match real with | some p => p | none => "passes"
      let relaxedTxt := match relaxed with | some p => p | none => "passes"
      let ok := realOk && relaxedOk
      if ok then
        match m.still with
        | none =>
          isolated := isolated + 1
          if !tagsIsolated.contains m.tag then tagsIsolated := tagsIsolated.push m.tag
        | some _ => subsumed := subsumed + 1
      else problems := problems.push s!"isolation {m.label}"
      let want := match m.still with | none => "passes" | some st => s!"still caught, by [{st}]"
      IO.println s!"STAR9FID shape-isolation [{m.tag}] {m.label}: the check: {realTxt}; with only [{m.tag}] off: {relaxedTxt} (want {want}) {if ok then "pass" else "FAIL"}"
  -- which comparisons each earlier control violates (the first is the one its tag names)
  let expected : Array (String × Name × Name × Option (Expr → Option Expr) × Array String × Bool) := #[
    ("gate-shape-controls derivation-another-closed-theorem", base1.1, base1.2, some fun v => mutateValue v fun a => replaceArg a 6 (.const `Star9Cert.Closed.PM.F9.f9_21 []), #["derivation"], true),
    ("gate-shape-controls derivation-not-a-constant", base1.1, base1.2, some fun v => mutateValue v fun a => replaceArg a 6 (mkAppN (.const ``id [.succ .zero]) #[.sort .zero, a.getD 6 (.bvar 0)]), #["derivation"], true),
    ("gate-shape-controls rho-binder-missing", base1.1, base1.2, some fun v => mutateValue v (changeRhoList 2 fun _ => #[]), #["rho-missing"], true),
    ("gate-shape-controls rho-binder-twice", base1.1, base1.2, some fun v => mutateValue v (changeRhoList 2 fun es => es ++ es), #["rho-twice", "rho-missing", "rho-order"], true),
    ("gate-shape-controls rho-binders-swapped", base2.1, base2.2, some fun v => mutateValue v (changeRhoList 0 fun es => es.reverse), #["rho-order"], true),
    ("gate-shape-controls last-argument-not-rfl", base1.1, base1.2, some fun v => mutateValue v fun a => replaceArg a 7 (mkAppN (.const ``id [.zero]) #[.sort .zero, a.getD 7 (.bvar 0)]), #["rfl-head", "rfl-term"], true),
    ("gate-shape-controls rfl-at-another-term", base1.1, base1.2, some fun v => mutateValue v fun a => replaceArg a 7 (mkAppN (.const ``rfl [.succ .zero]) #[.const ``Bool [], .const ``Bool.false []]), #["rfl-term"], true),
    ("MustFail/ShapeDeadHave", `Star9FidelityIso.deadHave_f9_2, base1.2, none, #["head"], false),
    ("MustFail/ShapeOtherClosed", `Star9FidelityIso.otherClosed_f9_2, base1.2, none, #["derivation"], true),
    ("MustFail/ShapeWrappedClosed", `Star9FidelityIso.wrappedClosed_f9_2, base1.2, none, #["derivation"], true),
    ("MustFail/ShapeRhoTwice", `Star9FidelityIso.rhoTwice_f9_2, base1.2, none, #["rho-twice", "rho-missing", "rho-order"], true),
    ("MustFail/ShapeRflWrapped", `Star9FidelityIso.rflWrapped_f9_2, base1.2, none, #["rfl-head", "rfl-term"], true),
    ("MustFail/ShapeRflOther", `Star9FidelityIso.rflOther_f9_2, base1.2, none, #["rfl-term"], true)]
  let mut asExpected : Nat := 0
  for (label, b, c, ch?, want, wantPass) in expected do
    let v? : Option Expr := match ch? with
      | some ch => (valOf b).bind ch
      | none => valOf b
    match v? with
    | none =>
      problems := problems.push s!"violations {label}: no value"
      IO.println s!"STAR9FID shape-violations {label}: no value FAIL"
    | some v =>
      let (got, passes) := violations b c v
      let ok := got == want && passes == wantPass
      if ok then asExpected := asExpected + 1 else problems := problems.push s!"violations {label}"
      let ending := if passes then "then the check passes" else "then it stops (that comparison cannot be turned off for this value)"
      IO.println s!"STAR9FID shape-violations {label}: {showTags got}, {ending} (want {showTags want}, {if wantPass then "passing" else "stopping"}) {if ok then "pass" else "FAIL"}"
  let ok := problems.isEmpty
  IO.println s!"STAR9FID shape-isolation isolated={isolated} of 13 comparisons-isolated={tagsIsolated.size} of 11 subsumed={subsumed} of 1 violations-as-expected={asExpected} of {expected.size} bases-passing={basesOk} of 2 {if ok then "pass" else "FAIL"}"
  unless ok do throwError "shape isolation controls failed: {problems}"
