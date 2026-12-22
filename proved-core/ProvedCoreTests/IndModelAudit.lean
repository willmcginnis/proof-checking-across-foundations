/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.4.0. Test tooling, not part of the core. Run with
`lake env lean ProvedCoreTests/IndModelAudit.lean` after `lake build` (this project's check
`indmodel-audit` does, and reads what it prints).
-/
import Lean
import ProvedCore.IndModel.EndToEnd

/-!
# Which set-theoretic laws each field of the composed library reaches

For every one of the 54 fields of the composed library `@indLibOfUnivLib V (univLibOfSetTheory V)`
(the 28 `SetLib` and 18 `UnivLib` fields of `univLibOfSetTheory`, the 8 `IndLib` fields of
`indLibOfUnivLib`), this file prints one line

`FIELD <Class>.<field> laws=… axioms=… ops=… principles=… regularity-only-via-empty=…`

* `laws`: the law projections of `ConLeche.SetTheory` the field's term reaches, transitively
  (`ext`, `mem_upair`, `mem_sUnion`, `mem_power`, `regularity`, `mem_image`, `univChain_mem`,
  `univChain_tg`); `ops`: its data projections reached (`Mem`, `upair`, `sUnion`, `power`,
  `image`, `univChain`); `axioms`: Lean's axioms reached.
* "Reaches" is `Lean.collectAxioms`'s walk, extended: from the field's term, every constant it
  names, then each constant's type and value (definitions and theorems both: theorem proofs are
  unfolded), an inductive type's constructors, until nothing new turns up. A projection is seen
  both as a projection function constant (`ConLeche.SetTheory.mem_upair`) and as a primitive
  projection node (`Expr.proj`). One deviation: the constructors of the four classes themselves
  (`ConLeche.SetTheory`, `Fragment.SetLib`, `Fragment.UnivLib`, `Fragment.IndLib`) are not walked:
  a constructor's type names the class's other projections (as the shape of a hypothesis), which
  is not a use of them. Other inductives' constructors are walked, as `collectAxioms` does.
  A recursor's rules are walked too (each rule's right-hand side, beside its type).
* An eliminator of one of the four classes (its `.rec`, `.casesOn` or `.recOn`) reached by the walk
  counts as reaching every field of that class, and through a subobject field (`toSetLib`,
  `toUnivLib`) every field of the parent class: a term that destructures an instance can use any
  field, so this is the conservative reading, in line with "reached is an upper bound".
* A constant the walk reaches but cannot find in the environment is printed as
  `AUDIT-MISSING-CONST <name>` (once), and this project's check fails on it.

* The walk is bounded by a fuel: the number of constants in the environment (each constant is
  queued at most once, so the walk cannot need more steps). If it ever runs out the line
  `FUEL-EXHAUSTED <field>` is printed and this project's check fails.
* `regularity-only-via-empty`: when `regularity` is reached, the walk is run again with
  con-leche's empty set (`ConLeche.SetTheory.empty`) and its existence proof (`empty_exists`)
  not expanded; `yes` means regularity is then no longer reached (every use goes through the
  empty set), `no` that some other path reaches it, `-` that it is not reached at all.
* For the 8 `IndLib` fields, whose terms are generic in the given `UnivLib` (`indLibOfUnivLib` is
  written against the interface), the line also has `via=`: the `Fragment.SetLib` and
  `Fragment.UnivLib` projections the term reaches. Their `laws`, `ops`, `axioms` are the
  COMPOSED sets: the field's own (`own-laws`, `own-axioms`) joined with the rows, in this same
  table, of every field in `via`. This is what the composed term reaches: in
  `@indLibOfUnivLib V (univLibOfSetTheory V)` each such projection reduces to that field's term
  in `univLibOfSetTheory`.

How the field terms are obtained: each definition's value is opened under its lambdas (the
`V` and the instance); the body is expected to be the class constructor applied to its
parameters and fields (`Fragment.UnivLib.mk` with a nested `Fragment.SetLib.mk` for the subobject
`toSetLib`; `Fragment.IndLib.mk` whose subobject `toUnivLib` is the instance variable itself, not
audited as a field). The argument in each field's position is that field's term (an argument
abstracted by Lean into an auxiliary `…proof_n` theorem is walked through it). If a body is not a
constructor application, each field is read as a primitive projection of it, which walks all of
the body for every field (an over-report); the `HOW` lines say which case held.

A positive control precedes the table: three small local definitions whose reach is known
(`controlPair` reaches exactly `mem_upair`; `controlExt` exactly `ext`; `controlEmpty`, which is
con-leche's empty set, reaches `regularity`, the chain and `Classical.choice`, and with the empty
set not expanded reaches no `regularity`), and a check that `ConLeche.SetTheory` has exactly the
fourteen fields above. Two more controls: `controlCases` destructures a
`ConLeche.SetTheory` instance by `cases` (so by `casesOn`) and must be reported as reaching all
eight laws and all six data fields; `controlViaPair` is written against the generic
`Fragment.UnivLib` interface, as `indLibOfUnivLib` is, and goes through the same composition as the
`IndLib` rows: its `via` must be exactly `SetLib.Mem`, `UnivLib.mem_upair`, `UnivLib.upair`, and its
composed laws exactly `mem_upair` (the laws of the `UnivLib.mem_upair` row; the other two rows have
none), ops exactly `Mem`, `upair`, axioms none. `CONTROL pass` only if all hold.
-/

open Lean Meta

namespace ProvedCoreTests.IndModelAudit

universe u

/-! ## Controls: terms whose reach is known -/

theorem controlPair {V : Type u} [ConLeche.SetTheory V] (a : V) :
    ConLeche.SetTheory.Mem a (ConLeche.SetTheory.upair a a) :=
  ConLeche.SetTheory.mem_upair.mpr (Or.inl rfl)

theorem controlExt {V : Type u} [ConLeche.SetTheory V] (x : V) : x = x :=
  ConLeche.SetTheory.ext fun _ => Iff.rfl

noncomputable def controlEmpty (V : Type u) [ConLeche.SetTheory V] : V :=
  ConLeche.SetTheory.empty

/-- Destructures the instance: reported as reaching every field of `ConLeche.SetTheory`. -/
theorem controlCases {V : Type u} (inst : ConLeche.SetTheory V) : True := by
  cases inst
  exact trivial

/-- Generic in the fragment's `UnivLib`: reaches `SetLib.Mem`, `UnivLib.upair`,
`UnivLib.mem_upair` only. -/
theorem controlViaPair {V : Type u} [Fragment.UnivLib V] (a : V) :
    Fragment.SetLib.Mem a (Fragment.UnivLib.upair a a) :=
  Fragment.UnivLib.mem_upair.mpr (Or.inl rfl)

/-! ## The walk -/

def lawNames : List String :=
  ["ext", "mem_upair", "mem_sUnion", "mem_power", "regularity", "mem_image", "univChain_mem",
    "univChain_tg"]

def opNames : List String := ["Mem", "upair", "sUnion", "power", "image", "univChain"]

def principleOf : String → String
  | "ext" => "extensionality"
  | "mem_upair" => "pairing"
  | "mem_sUnion" => "union"
  | "mem_power" => "power-set"
  | "regularity" => "foundation"
  | "mem_image" => "replacement"
  | "univChain_mem" => "universe-chain"
  | "univChain_tg" => "universe-chain"
  | s => "UNKNOWN-LAW:" ++ s

/-- What one walk found. -/
structure Found where
  /-- fields of `ConLeche.SetTheory` reached (laws and data) -/
  cl : Array String := #[]
  /-- fields of the fragment's classes reached, as `SetLib.Mem`, `UnivLib.upair` -/
  frag : Array String := #[]
  /-- Lean axioms reached -/
  axs : Array String := #[]
  /-- `ConLeche.SetTheory.omega` reached -/
  omega : Bool := false
  steps : Nat := 0
  exhausted : Bool := false

def addU (a : Array String) (s : String) : Array String := if a.contains s then a else a.push s

def unionU (a b : Array String) : Array String := b.foldl addU a

def sortU (a : Array String) : Array String := a.insertionSort fun x y => decide (x < y)

def showL (a : Array String) : String :=
  if a.isEmpty then "none" else String.intercalate "," (sortU a).toList

/-- The four classes whose projections are tracked, with the short name printed. -/
def trackedStructs : List (Name × String) :=
  [(``ConLeche.SetTheory, "SetTheory"), (``Fragment.SetLib, "SetLib"),
    (``Fragment.UnivLib, "UnivLib"), (``Fragment.IndLib, "IndLib")]

structure Tracked where
  /-- projection function name ↦ (class short name, field) -/
  projFn : Std.HashMap Name (String × String) := {}
  /-- class name ↦ (short name, its fields in order), for primitive projections -/
  fields : Std.HashMap Name (String × Array Name) := {}

def mkTracked (env : Environment) : Tracked := Id.run do
  let mut t : Tracked := {}
  for (s, short) in trackedStructs do
    let fs := getStructureFields env s
    t := { t with fields := t.fields.insert s (short, fs) }
    for f in fs do
      t := { t with projFn := t.projFn.insert (s ++ f) (short, f.toString) }
  return t

/-- Record a reached field. The subobject fields (`toSetLib`, `toUnivLib`) are only the way to a
parent's fields, not fields of their own. -/
def noteField (f : Found) (short field : String) : Found :=
  if field == "toSetLib" || field == "toUnivLib" then f
  else if short == "SetTheory" then { f with cl := addU f.cl field }
  else { f with frag := addU f.frag (short ++ "." ++ field) }

/-- Every field of the tracked class `s`, and through a subobject field every field of the parent
class (`k` bounds the nesting; the classes nest two deep). -/
def noteAllFields (t : Tracked) (f : Found) (s : Name) : Nat → Found
  | 0 => f
  | k + 1 =>
    match t.fields.get? s with
    | none => f
    | some (short, fs) => fs.foldl (fun f fn =>
        let f := noteField f short fn.toString
        if fn.toString == "toSetLib" then noteAllFields t f ``Fragment.SetLib k
        else if fn.toString == "toUnivLib" then noteAllFields t f ``Fragment.UnivLib k
        else f) f

/-- The class whose eliminator (`rec`, `casesOn`, `recOn`) `n` is, if it is one of the four. -/
def elimOf? (n : Name) : Option Name :=
  match n with
  | .str s last =>
    if (last == "rec" || last == "casesOn" || last == "recOn") && (trackedStructs.map (·.1)).contains s
    then some s else none
  | _ => none

def noteConst (t : Tracked) (f : Found) (n : Name) : Found :=
  let f := match t.projFn.get? n with
    | some (short, field) => noteField f short field
    | none => f
  let f := match elimOf? n with
    | some s => noteAllFields t f s 4
    | none => f
  if n == ``ConLeche.SetTheory.omega then { f with omega := true } else f

def noteProj (t : Tracked) (f : Found) (p : Name × Nat) : Found :=
  match t.fields.get? p.1 with
  | some (short, fs) =>
    match fs[p.2]? with
    | some fn => noteField f short fn.toString
    | none => f
  | none => f

/-- The constants and the primitive projections occurring in an expression. -/
def scanExpr (e : Expr) : MetaM (Array Name × Array (Name × Nat)) := do
  let r ← IO.mkRef ((#[] : Array Name), (#[] : Array (Name × Nat)))
  e.forEachWhere (fun x => x.isConst || x.isProj) fun x => do
    match x with
    | .const n _ => r.modify fun p => (p.1.push n, p.2)
    | .proj s i _ => r.modify fun p => (p.1, p.2.push (s, i))
    | _ => pure ()
  r.get

/-- Per constant (cached across walks): what its type, value and (for an inductive other than the
four classes) constructors name, its primitive projections, and whether it is a Lean axiom. -/
abbrev ScanCache := IO.Ref (Std.HashMap Name (Array Name × Array (Name × Nat) × Bool))

def constScan (cache : ScanCache) (n : Name) : MetaM (Array Name × Array (Name × Nat) × Bool) := do
  if let some r := (← cache.get).get? n then return r
  let env ← getEnv
  let r ← match env.find? n with
    | none => do
      IO.println s!"AUDIT-MISSING-CONST {n}"
      pure (#[], #[], false)
    | some ci => do
      let (c1, p1) ← scanExpr ci.type
      let mut cs := c1
      let mut ps := p1
      let val? : Option Expr := match ci with
        | .defnInfo v => some v.value
        | .thmInfo v => some v.value
        | .opaqueInfo v => some v.value
        | _ => none
      if let some v := val? then
        let (c2, p2) ← scanExpr v
        cs := cs ++ c2
        ps := ps ++ p2
      if let .recInfo v := ci then
        for rule in v.rules do
          let (c3, p3) ← scanExpr rule.rhs
          cs := cs ++ c3
          ps := ps ++ p3
      if let .inductInfo v := ci then
        unless (trackedStructs.map (·.1)).contains n do
          cs := cs ++ v.ctors.toArray
      let isAx := match ci with
        | .axiomInfo _ => true
        | _ => false
      pure (cs, ps, isAx)
  cache.modify fun m => m.insert n r
  return r

/-- The transitive walk from `roots`, not expanding the constants in `stops` (they are still
recorded as reached). At most `fuel` constants are expanded. -/
def walk (cache : ScanCache) (t : Tracked) (stops : List Name) (fuel : Nat) (roots : Array Expr) :
    MetaM Found := do
  let mut found : Found := {}
  let mut seen : NameHashSet := {}
  let mut work : Array Name := #[]
  for e in roots do
    let (cs, ps) ← scanExpr e
    for p in ps do
      found := noteProj t found p
    for c in cs do
      unless seen.contains c do
        seen := seen.insert c
        found := noteConst t found c
        work := work.push c
  for _ in [0:fuel] do
    match work.back? with
    | none => break
    | some n =>
      work := work.pop
      found := { found with steps := found.steps + 1 }
      let (cs, ps, isAx) ← constScan cache n
      if isAx then
        found := { found with axs := addU found.axs n.toString }
      unless stops.contains n do
        for p in ps do
          found := noteProj t found p
        for c in cs do
          unless seen.contains c do
            seen := seen.insert c
            found := noteConst t found c
            work := work.push c
  return { found with exhausted := !work.isEmpty }

/-! ## The field terms -/

/-- The field arguments of `e` if it is a full application of the constructor of `s`. -/
def ctorFields? (s : Name) (e : Expr) : MetaM (Option (Array Expr)) := do
  let ctor := getStructureCtor (← getEnv) s
  let e := e.consumeMData
  if e.isAppOfArity ctor.name (ctor.numParams + ctor.numFields) then
    return some (e.getAppArgs.extract ctor.numParams (ctor.numParams + ctor.numFields))
  return none

/-- The fields of a structure value `e` of class `s` (short name `short`), as `(key, term)`; a
`toSetLib` subobject is expanded into the `SetLib` fields, a `toUnivLib` subobject is reported in
`how` and skipped. -/
def fieldsOfValue (decl s : Name) (short : String) (e : Expr) :
    MetaM (Array (String × Expr) × Array String) := do
  let env ← getEnv
  let fs := getStructureFields env s
  let mut out : Array (String × Expr) := #[]
  let mut how : Array String := #[]
  let mut args : Array Expr := #[]
  match ← ctorFields? s e with
  | some a =>
    how := how.push s!"HOW {decl}: {short} constructor application, {a.size} field arguments"
    args := a
  | none =>
    how := how.push s!"HOW {decl}: NOT a {short} constructor application; each field read as a primitive projection of the whole value (over-reports)"
    args := (List.range fs.size).toArray.map fun i => Expr.proj s i e
  for (f, a) in fs.zip args do
    let fname := f.toString
    if fname == "toSetLib" then
      let sfs := getStructureFields env ``Fragment.SetLib
      match ← ctorFields? ``Fragment.SetLib a with
      | some sargs =>
        how := how.push s!"HOW {decl}: toSetLib is a SetLib constructor application, {sargs.size} field arguments"
        for (g, b) in sfs.zip sargs do
          out := out.push ("SetLib." ++ g.toString, b)
      | none =>
        how := how.push s!"HOW {decl}: toSetLib is NOT a constructor application; its fields read as primitive projections of it (over-reports)"
        for i in [0:sfs.size] do
          out := out.push ("SetLib." ++ (sfs[i]!).toString, Expr.proj ``Fragment.SetLib i a)
    else if fname == "toUnivLib" then
      how := how.push s!"HOW {decl}: toUnivLib is {← ppExpr a} (the given UnivLib), not audited as a field"
    else
      out := out.push (short ++ "." ++ fname, a)
  return (out, how)

def termsOf (decl s : Name) (short : String) : MetaM (Array (String × Expr) × Array String) := do
  let ci ← getConstInfo decl
  let some v := ci.value? | throwError "{decl} has no value"
  lambdaTelescope v fun _ body => fieldsOfValue decl s short body

/-! ## The table -/

def lawsOf (cl : Array String) : Array String := cl.filter fun x => lawNames.contains x

def opsOf (cl : Array String) : Array String := cl.filter fun x => opNames.contains x

def principlesOf (laws : Array String) (omega : Bool) (axs : Array String) : Array String :=
  let p := laws.foldl (fun acc l => addU acc (principleOf l)) #[]
  let p := if omega then addU p "infinity-via-chain" else p
  if axs.contains "Classical.choice" then addU p "choice-reached" else p

/-- One audited row: the composed reach, and whether regularity is reached outside the empty set. -/
structure Row where
  key : String
  cl : Array String
  axs : Array String
  omega : Bool
  regOut : Bool
  extra : String := ""

def lineOf (r : Row) : String :=
  let laws := lawsOf r.cl
  let reg := if laws.contains "regularity" then (if r.regOut then "no" else "yes") else "-"
  s!"FIELD {r.key} laws={showL laws} axioms={showL r.axs} ops={showL (opsOf r.cl)} principles={showL (principlesOf laws r.omega r.axs)} regularity-only-via-empty={reg}{r.extra}"

/-- A term written against the fragment's interface, composed with the rows of the fields it
reaches through it (`own.frag`): what the term reaches once each such projection is the row's term. -/
structure Composed where
  cl : Array String
  axs : Array String
  omega : Bool
  regOut : Bool
  /-- reached interface fields with no row -/
  missing : Array String

def compose (rows : Array Row) (own ownCut : Found) : Composed := Id.run do
  let mut cl := own.cl
  let mut axs := own.axs
  let mut omega := own.omega
  let mut regOut := (lawsOf ownCut.cl).contains "regularity"
  let mut missing : Array String := #[]
  for v in own.frag do
    match rows.find? (·.key == v) with
    | some r =>
      cl := unionU cl r.cl
      axs := unionU axs r.axs
      omega := omega || r.omega
      regOut := regOut || r.regOut
    | none => missing := addU missing v
  return { cl := cl, axs := axs, omega := omega, regOut := regOut, missing := missing }

#eval show MetaM Unit from do
  let env ← getEnv
  let nconst := env.constants.fold (fun n _ _ => n + 1) 0
  let fuel := nconst + 1
  let t := mkTracked env
  let cache : ScanCache ← IO.mkRef {}
  let stopsEmpty := [``ConLeche.SetTheory.empty, ``ConLeche.SetTheory.empty_exists]
  let full := walk cache t [] fuel
  let cut := walk cache t stopsEmpty fuel
  let mut exhausted : Array String := #[]
  -- the 46 fields of univLibOfSetTheory
  let (r2, how2) ← termsOf ``ProvedCore.IndModel.univLibOfSetTheory ``Fragment.UnivLib "UnivLib"
  let (r1, how1) ← termsOf ``ProvedCore.IndModel.indLibOfUnivLib ``Fragment.IndLib "IndLib"
  let mut rows : Array Row := #[]
  for (key, e) in r2 do
    let a ← full #[e]
    let b ← cut #[e]
    if a.exhausted || b.exhausted then exhausted := exhausted.push key
    rows := rows.push { key := key, cl := a.cl, axs := a.axs, omega := a.omega,
                        regOut := (lawsOf b.cl).contains "regularity" }
  -- the class has exactly the fourteen fields named above
  let clFields := (getStructureFields env ``ConLeche.SetTheory).toList.map (·.toString)
  let known := lawNames ++ opNames
  let fieldsOk := clFields.length == known.length && clFields.all known.contains &&
    known.all clFields.contains
  -- the controls
  let c1 ← full #[.const ``controlPair []]
  let c2 ← full #[.const ``controlExt []]
  let c3 ← full #[.const ``controlEmpty []]
  let c3cut ← cut #[.const ``controlEmpty []]
  let c4 ← full #[.const ``controlCases []]
  let c5 ← full #[.const ``controlViaPair []]
  let c5cut ← cut #[.const ``controlViaPair []]
  let c5c := compose rows c5 c5cut
  let ok1 := lawsOf c1.cl == #["mem_upair"] && c1.axs.isEmpty
  let ok2 := lawsOf c2.cl == #["ext"] && c2.axs.isEmpty
  let l3 := lawsOf c3.cl
  let ok3 := l3.contains "regularity" && l3.contains "univChain_mem" && l3.contains "univChain_tg" &&
    c3.axs.contains "Classical.choice" && !(lawsOf c3cut.cl).contains "regularity"
  let ok4 := sortU (lawsOf c4.cl) == sortU lawNames.toArray && sortU (opsOf c4.cl) == sortU opNames.toArray
  let ok5 := sortU c5.frag == #["SetLib.Mem", "UnivLib.mem_upair", "UnivLib.upair"] &&
    c5c.missing.isEmpty && sortU (lawsOf c5c.cl) == #["mem_upair"] &&
    sortU (opsOf c5c.cl) == #["Mem", "upair"] && c5c.axs.isEmpty && lawsOf c5.cl == #[]
  let okF := !(c1.exhausted || c2.exhausted || c3.exhausted || c3cut.exhausted || c4.exhausted ||
    c5.exhausted || c5cut.exhausted)
  let ctl := if fieldsOk && ok1 && ok2 && ok3 && ok4 && ok5 && okF then "pass" else "FAIL"
  IO.println s!"CONTROL {ctl} SetTheory-fields={showL clFields.toArray} (want the 14 of the legend: {fieldsOk}); controlPair laws={showL (lawsOf c1.cl)} axioms={showL c1.axs} (want mem_upair, none: {ok1}); controlExt laws={showL (lawsOf c2.cl)} axioms={showL c2.axs} (want ext, none: {ok2}); controlEmpty laws={showL l3} axioms={showL c3.axs}, with the empty set not expanded laws={showL (lawsOf c3cut.cl)} (want regularity, univChain_mem, univChain_tg and Classical.choice, then no regularity: {ok3}); controlCases laws={showL (lawsOf c4.cl)} ops={showL (opsOf c4.cl)} (want all 8 laws and all 6 ops: {ok4}); controlViaPair via={showL c5.frag} own-laws={showL (lawsOf c5.cl)} composed laws={showL (lawsOf c5c.cl)} ops={showL (opsOf c5c.cl)} axioms={showL c5c.axs} missing={showL c5c.missing} (want via SetLib.Mem,UnivLib.mem_upair,UnivLib.upair, own-laws none, composed laws mem_upair, ops Mem,upair, axioms none, missing none: {ok5}); fuel not exhausted: {okF}"
  IO.println "LEGEND laws to principles: ext=extensionality mem_upair=pairing mem_sUnion=union mem_power=power-set regularity=foundation mem_image=replacement univChain_mem,univChain_tg=universe-chain (an omega-chain of Grothendieck universes: the inaccessibles)"
  IO.println "LEGEND infinity is not a field of ConLeche.SetTheory: con-leche derives omega from univChain 1, so a field reaching ConLeche.SetTheory.omega is marked infinity-via-chain"
  IO.println "LEGEND choice-reached: Lean's Classical.choice is reached; necessity was not tested (classical tactics, by_cases and Classical.choose reach it with no set-level choice)"
  IO.println "LEGEND laws and ops are reached transitively through types and values (theorem proofs unfolded, recursor rules walked); an eliminator (rec, casesOn, recOn) of one of the four classes counts as reaching all its fields; reached is an upper bound on what a field depends on"
  for h in how2 ++ how1 do
    IO.println h
  -- the 8 fields of indLibOfUnivLib, composed with the rows above
  let mut missing : Array String := #[]
  let mut irows : Array Row := #[]
  for (key, e) in r1 do
    let own ← full #[e]
    let ownCut ← cut #[e]
    if own.exhausted || ownCut.exhausted then exhausted := exhausted.push key
    let c := compose rows own ownCut
    for v in c.missing do
      missing := addU missing (key ++ ":" ++ v)
    let extra := s!" via={showL own.frag} own-laws={showL (lawsOf own.cl)} own-axioms={showL own.axs}"
    irows := irows.push { key := key, cl := c.cl, axs := c.axs, omega := c.omega, regOut := c.regOut, extra := extra }
  let all := rows ++ irows
  for r in all do
    IO.println (lineOf r)
  for k in exhausted do
    IO.println s!"FUEL-EXHAUSTED {k}"
  for m in missing do
    IO.println s!"COMPOSE-MISSING {m}"
  let count (p : Row → Bool) := (all.filter p).size
  let nS := (all.filter (·.key.startsWith "SetLib.")).size
  let nU := (all.filter (·.key.startsWith "UnivLib.")).size
  let nI := (all.filter (·.key.startsWith "IndLib.")).size
  let nReg := count fun r => (lawsOf r.cl).contains "regularity"
  let nRegOnly := count fun r => (lawsOf r.cl).contains "regularity" && !r.regOut
  let nChain := count fun r => (lawsOf r.cl).contains "univChain_tg" || (lawsOf r.cl).contains "univChain_mem"
  let nInf := count (·.omega)
  let nChoice := count fun r => r.axs.contains "Classical.choice"
  let nNone := count fun r => (lawsOf r.cl).isEmpty
  let axAll := all.foldl (fun acc r => unionU acc r.axs) #[]
  IO.println s!"AUDIT fields={all.size} setlib={nS} univlib={nU} indlib={nI} no-law={nNone} with-regularity={nReg} regularity-only-via-empty={nRegOnly} with-chain={nChain} infinity-via-chain={nInf} choice-reached={nChoice} axioms-reached={showL axAll} fuel-exhausted={exhausted.size} compose-missing={missing.size} constants-in-environment={nconst}"
  IO.println "AUDIT-END"

end ProvedCoreTests.IndModelAudit
