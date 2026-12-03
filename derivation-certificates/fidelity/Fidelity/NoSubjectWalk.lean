import Lean

/-!
# Fidelity.NoSubjectWalk (derivation-certificates-fidelity)

Functions for the no-subject-proof gate: the transitive closure of
the constants a declaration reaches, through the types of every constant reached and the values
of every definition, theorem and opaque constant reached (so through `tr`, `back`,
`thm_iff_deriv`, the core, the certificates, and any subject constant). A re-derived theorem
passes the roots check when its closure contains none of the subject's 195 listed theorems; the
subject check described next also rejects every other theorem of the subject, at any depth.

0.2.0: the gate also fails on ANY theorem of the subject in the closure,
roots or not (`PM.sound`, `PM.Pf.ofThm`, a `check_…` lemma): a theorem constant declared by a
module of the subject (an imported module named `PM` or `PM.…`), or a theorem whose name is under
`PM` wherever it is declared. The subject constants the closure may reach are its definitions,
inductive types, constructors and recursors (`PM.F`, `PM.Thm`, the statement definitions `s…`,
`PM.ctx`, `PM.Pf`, `PM.F.imp`/`and`/`iff`, matchers); `subjectReached` lists them so a reader
sees them.

0.2.1: a subject constant is also forbidden when its TYPE is a
proposition (`Meta.isProp`), whatever its kind: a proof stored as a `def` or `opaque`, an axiom, a
constructor or recursor of some other inductive predicate. The only exceptions are the
constructors of `PM.Thm` (the subject's six rules, which `Deriv` mirrors constructor for
constructor) and its recursor `PM.Thm.rec` (its induction principle, which `thm_iff_deriv`'s
induction uses); neither holds a proof of anything but what the inductive declaration itself
states. Before 0.2.1 the split was by kind only (`isTheorem`), so such a constant would have been
listed as allowed. `forbiddenReason` gives the reason; `subjectReached` is now in `MetaM`.

Untrusted tooling: nothing here is a premise of any theorem. Run by Fidelity/NoSubjectProof.lean
(the gate) and FidelityTests/NoSubjectControl.lean (its positive controls).

Not followed: from an inductive type to its constructors or recursor (a constant reached through
them is reached only where an expression names it; an inductive type holds no proof).
-/

namespace Fidelity.Walk
open Lean

/-- The value of a definition, theorem or opaque constant; `none` for the other kinds. -/
def valueOf : ConstantInfo → Option Expr
  | .defnInfo v => some v.value
  | .thmInfo v => some v.value
  | .opaqueInfo v => some v.value
  | .axiomInfo _ => none
  | .quotInfo _ => none
  | .inductInfo _ => none
  | .ctorInfo _ => none
  | .recInfo _ => none

/-- Whether a constant is a theorem. -/
def isTheorem : ConstantInfo → Bool
  | .thmInfo _ => true
  | .defnInfo _ => false
  | .opaqueInfo _ => false
  | .axiomInfo _ => false
  | .quotInfo _ => false
  | .inductInfo _ => false
  | .ctorInfo _ => false
  | .recInfo _ => false

/-- The constants named in a declaration's type and value. -/
def deps (ci : ConstantInfo) : Array Name :=
  match valueOf ci with
  | some v => ci.type.getUsedConstants ++ v.getUsedConstants
  | none => ci.type.getUsedConstants

/-- Every constant reachable from `starts` (the starts included), and the same constants in the
order the walk met them; an error naming the first constant not in the environment, or if the
fuel (steps) runs out. -/
def closureOrdered (env : Environment) (starts : Array Name) (fuel : Nat := 100000000) :
    Except String (NameSet × Array Name) := Id.run do
  let mut seen : NameSet := {}
  let mut order : Array Name := #[]
  let mut todo := starts
  for _ in [0:fuel] do
    match todo.back? with
    | none => return .ok (seen, order)
    | some n =>
      todo := todo.pop
      if !seen.contains n then
        seen := seen.insert n
        order := order.push n
        match env.find? n with
        | none => return .error s!"unknown constant {n}"
        | some ci => todo := todo ++ deps ci
  return .error s!"fuel of {fuel} steps exhausted"

/-- Every constant reachable from `starts` (the starts included), and how many. -/
def closureCount (env : Environment) (starts : Array Name) : Except String (NameSet × Nat) :=
  match closureOrdered env starts with
  | .ok p => .ok (p.1, p.2.size)
  | .error e => .error e

/-- Every constant reachable from `starts` (the starts included). -/
def closure (env : Environment) (starts : Array Name) : Except String NameSet :=
  match closureOrdered env starts with
  | .ok p => .ok p.1
  | .error e => .error e

/-- The names in `names` that `seen` contains, in order. -/
def hits (seen : NameSet) (names : Array Name) : Array Name :=
  names.filter seen.contains

/-- The roots list: one subject theorem name per non-empty line. -/
def readRoots (path : System.FilePath) : IO (Array Name) := do
  let s ← IO.FS.readFile path
  let lines := (s.splitOn "\n").filter (fun l => l ≠ "")
  return (lines.map String.toName).toArray

/-- Every constant declared by module `mod`, in declaration order, auxiliary (internal) names
included. -/
def moduleConstsAll (env : Environment) (mod : Name) : Except String (Array Name) :=
  match (env.header.moduleNames.toList.zip env.header.moduleData.toList).find? (fun p => p.1 == mod) with
  | none => .error s!"module {mod} is not imported"
  | some p => .ok p.2.constNames

/-- The constants declared by module `mod`, in declaration order, without internal names
(auxiliary declarations Lean adds). -/
def moduleConsts (env : Environment) (mod : Name) : Except String (Array Name) :=
  match moduleConstsAll env mod with
  | .ok a => .ok (a.filter (fun n => !n.isInternal))
  | .error e => .error e

/-- The subject's modules: every imported module named `PM` or `PM.…`. -/
def subjectModules (env : Environment) : Array Name :=
  env.header.moduleNames.filter (fun m => (`PM).isPrefixOf m)

/-- Every constant the subject's modules declare (internal names included), as a set; how many;
and how many of them are theorems. -/
def subjectConsts (env : Environment) : Except String (NameSet × Nat × Nat) := do
  let mut acc : NameSet := {}
  let mut count : Nat := 0
  let mut nthm : Nat := 0
  for m in subjectModules env do
    let cs ← moduleConstsAll env m
    for n in cs do
      acc := acc.insert n
      count := count + 1
      match env.find? n with
      | some ci => if isTheorem ci then nthm := nthm + 1
      | none => pure ()
  return (acc, count, nthm)

/-- Whether `n` is a constant of the subject: declared by a subject module, or named under `PM`. -/
def isSubjectConst (subj : NameSet) (n : Name) : Bool :=
  subj.contains n || (`PM).isPrefixOf n

/-- The kind of a constant, as a word. -/
def kindName : ConstantInfo → String
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaqueInfo constant"
  | .axiomInfo _ => "axiomInfo constant"
  | .quotInfo _ => "quotient constant"
  | .inductInfo _ => "inductive type"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

/-- The constructors and the recursor of the subject's `PM.Thm` (0.2.1): the only subject
constants with a propositional type the walk allows. -/
def isThmRuleOrRec : ConstantInfo → Bool
  | .ctorInfo v => v.induct == `PM.Thm
  | .recInfo v => v.name == `PM.Thm.rec
  | .defnInfo _ => false
  | .thmInfo _ => false
  | .opaqueInfo _ => false
  | .axiomInfo _ => false
  | .quotInfo _ => false
  | .inductInfo _ => false

/-- Why a subject constant is forbidden, or `none` when it is allowed (0.2.1): a theorem is
forbidden; so is any other constant whose type is a proposition (`Meta.isProp`), except the
constructors and the recursor of `PM.Thm`; a type that cannot be classified is forbidden too
(fail closed). -/
def forbiddenReason (ci : ConstantInfo) : Meta.MetaM (Option String) := do
  if isTheorem ci then return some "theorem"
  if isThmRuleOrRec ci then return none
  try
    if (← Meta.isProp ci.type) then
      return some s!"{kindName ci} whose type is a proposition"
    else
      return none
  catch _ =>
    return some s!"{kindName ci} whose type could not be classified"

/-- The subject constants among `order` (a closure in walk order), split into the forbidden ones
(theorems, and since 0.2.1 any other constant whose type is a proposition, except the
constructors and recursor of `PM.Thm`; each with its reason) and the rest (allowed), each sorted
by name. -/
def subjectReached (env : Environment) (subj : NameSet) (order : Array Name) :
    Meta.MetaM (Array (Name × String) × Array Name) := do
  let mut bad : Array (Name × String) := #[]
  let mut ok : Array Name := #[]
  for n in order do
    if isSubjectConst subj n then
      match env.find? n with
      | some ci =>
        match (← forbiddenReason ci) with
        | some why => bad := bad.push (n, why)
        | none => ok := ok.push n
      | none => bad := bad.push (n, "not in the environment")
  let byName := fun (a b : Name) => decide (a.toString < b.toString)
  return (bad.qsort (fun a b => byName a.1 b.1), ok.qsort byName)

end Fidelity.Walk
