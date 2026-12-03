/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-chain. Test
tooling, untrusted: nothing here is a premise of any theorem. The per-field axioms audit of
the design record (not published), in the style of
proved-core/ProvedCoreTests/IndModelAudit.lean. Run with `lake env lean BoundedChainTests/Audit.lean`
by this project's unpublished build script (full mode, check `audit`), which reads only what that prints.
-/
import Lean
import BoundedChain.ZF.Instance

/-!
# Which of Lean's axioms each field of the instances reaches

For the two instances `BoundedChain.instIndLibB3` and `BoundedChain.instIndLibB4`, each at
`u = 0` (`IndLibB 3 ZFSet.{3}` and `IndLibB 4 ZFSet.{4}`), this file prints one line per field,

`FIELD <Class>.<field> axioms=[<a>, …] in=<instance>.{0}`

for the 54 fields (28 of `SetLibB`, 18 of `UnivLibB`, 8 of `IndLibB`), then

`AUDIT-SUMMARY instance=<instance>.{0} bound=<N> fields=<n> failed=<k> carrier=<carrier> : <its type>`.

The instance's type must be `IndLibB N V` with `N` evaluating (by `whnf`) to the numeral expected
(3, 4), `V` the constant `ZFSet` at the level `N` and of type `Type (N + 1)`; otherwise
`AUDIT-FAIL`. (`bound=` and its check since build script 0.2.1.)

**How a field's term is found.** The instance's value, at `u = 0`, is opened to a constructor
application by unfolding head constants (each a definition: its value with the level parameters
instantiated, applied to the arguments by β): `instIndLibB3` is `indLibBOfUnivLibB 3 ZFSet
instUnivLibB3`, which opens to `IndLibB.mk …`; its `toUnivLibB` argument, `instUnivLibB3`, opens
through `zfUnivLibB 3 chain3 isChain_chain3` to `UnivLibB.mk …`, whose `toSetLibB` argument is
`SetLibB.mk …`. The argument in each field's position is that field's term. Each step is printed
as a `HOW` line. A value that does not open to the constructor (within 8 unfoldings) is an
`AUDIT-FAIL`, as is a field count other than 28, 18, 8.

**What is reported.** `axioms` is the union of `Lean.collectAxioms c` over the constants `c` the
field's term names (`Expr.getUsedConstants`); `collectAxioms` walks each constant's type and value
(definitions and theorems, so the auxiliary `…proof_n` theorems Lean abstracts out of a definition
are walked like any other constant) and an inductive type's constructors. Beside it, a walk of our
own over the same graph (`ownWalk`) must find the same axioms and every constant it meets must be in
the environment (`collectAxioms` skips a missing constant silently); it is bounded by a fuel of the
number of constants in the environment plus one. `AUDIT-FAIL` on: a constant missing, the two walks
disagreeing, the fuel running out, an axiom other than `propext`, `Classical.choice`, `Quot.sound`,
a term with free or meta variables, or loose bound variables.

**What is measured, and what is not.** (Reworded in bounded-chain 0.1.1, after a review:
up to 0.1.0 this paragraph and the LEGEND line claimed an upper bound on the universes the
instance reaches, which nothing here computes.) Measured, per instance at `u = 0`: its type is
`IndLibB N ZFSet.{N}` with the numeral `N` (so it takes no hypothesis and no class argument), and its
carrier `ZFSet.{3}` inhabits `Type 4` (`ZFSet.{4}`: `Type 5`), the carrier's type only (the
`AUDIT-SUMMARY` line); and, for each field, the axioms its term reaches (`Lean.collectAxioms`, checked
against an own walk), each within `propext`, `Classical.choice`, `Quot.sound`. Reached is an upper
bound on the axioms: a field's term that names the given `UnivLibB` instance (the 8 `IndLibB` fields
do: `indLibBOfUnivLibB` is written against the interface) reaches every axiom of every field of it,
used or not; never read it as a field "needing" an axiom. Not measured: the universe levels of the
constants a field's term reaches (no bound on them is claimed), and anything about Mathlib's
construction of `ZFSet` beyond the axioms reached through it.

**What this does not see.** Lean's kernel and the elaborator that produced the terms (the audit
reads terms the kernel accepted); the `noncomputable` code (there is none to run); anything about
the instance other than its axioms (whether its data is the intended data is the controls' and the
reviewers' job); and a field whose term would reach an axiom only through a declaration added after
this file's imports (none can: the imports fix the environment).

A control precedes the table (`CONTROL pass|FAIL …`): `controlNone` reaches no axiom; `controlChoice`
(`Classical.em`) reaches `Classical.choice` and only standard axioms; the first axiom of the
environment by name other than the three (a core axiom, such as `sorryAx`) is reported as outside the
three; a planted name that is not a constant is reported missing by `ownWalk`; a value that is
not a constructor application does not open; and `instIndLibB3`'s bound reads 3, so a planted
expectation of 4 is a mismatch, while a type that is not `IndLibB N V` (`Nat`) has no bound.
-/

open Lean Meta

namespace BoundedChainTests.Audit

/-! ## Controls: terms whose axioms are known -/

theorem controlNone : True := trivial

theorem controlChoice (p : Prop) : p ∨ ¬ p := Classical.em p

/-! ## The walk -/

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def sortN (a : Array Name) : Array Name := a.insertionSort fun x y => decide (x.toString < y.toString)

def dedupN (a : Array Name) : Array Name := a.foldl (fun acc n => if acc.contains n then acc else acc.push n) #[]

def showAx (a : Array Name) : String := String.intercalate ", " ((sortN (dedupN a)).toList.map toString)

def outsideStandard (a : Array Name) : Array Name := a.filter fun n => !standardAxioms.contains n

def levelStr (l : Level) : String :=
  match l.toNat with
  | some k => toString k
  | none => "?"

/-- The union of `Lean.collectAxioms` over the given constants (each must be in the environment;
the missing ones are skipped here and reported by `ownWalk`). -/
def collectAll (cs : Array Name) : MetaM (Array Name) := do
  let env ← getEnv
  let mut out : Array Name := #[]
  for c in cs do
    if env.contains c then
      for a in ← collectAxioms c do
        unless out.contains a do
          out := out.push a
  return out

/-- A walk of our own over what `collectAxioms` walks (type; value of a definition, theorem or
opaque constant; an inductive type's constructors), from `roots`: the axioms met, the constants
missing from the environment, and whether the fuel ran out. -/
def ownWalk (roots : Array Name) (fuel : Nat) : MetaM (Array Name × Array Name × Bool) := do
  let env ← getEnv
  let mut seen : NameHashSet := {}
  let mut work : Array Name := #[]
  let mut axs : Array Name := #[]
  let mut missing : Array Name := #[]
  for r in roots do
    unless seen.contains r do
      seen := seen.insert r
      work := work.push r
  for _ in [0:fuel] do
    match work.back? with
    | none => break
    | some n =>
      work := work.pop
      match env.find? n with
      | none => missing := missing.push n
      | some ci =>
        let mut es : Array Expr := #[ci.type]
        let mut cs : Array Name := #[]
        match ci with
        | .axiomInfo _ => axs := axs.push n
        | .defnInfo v => es := es.push v.value
        | .thmInfo v => es := es.push v.value
        | .opaqueInfo v => es := es.push v.value
        | .inductInfo v => cs := cs ++ v.ctors.toArray
        | _ => pure ()
        for e in es do
          cs := cs ++ e.getUsedConstants
        for c in cs do
          unless seen.contains c do
            seen := seen.insert c
            work := work.push c
  return (axs, missing, !work.isEmpty)

/-! ## The field terms -/

/-- The field arguments of `e` if it is a full application of the constructor of `s`. -/
def ctorFields? (s : Name) (e : Expr) : MetaM (Option (Array Expr)) := do
  let ctor := getStructureCtor (← getEnv) s
  let e := e.consumeMData
  if e.isAppOfArity ctor.name (ctor.numParams + ctor.numFields) then
    return some (e.getAppArgs.extract ctor.numParams (ctor.numParams + ctor.numFields))
  return none

/-- Open `e` to a constructor application of `s` by unfolding head definitions (at most `k`
times); the steps are appended to `how`. -/
def openTo (s : Name) (e : Expr) (how : Array String) : Nat → MetaM (Option (Array Expr) × Array String)
  | 0 => return (none, how.push s!"{s}: not a constructor application after 8 unfoldings")
  | k + 1 => do
    if let some a ← ctorFields? s e then
      return (some a, how.push s!"{s}: constructor application, {a.size} field arguments")
    let e := e.consumeMData
    match e.getAppFn with
    | .const c us =>
      match (← getEnv).find? c with
      | some ci =>
        match ci with
        | .defnInfo _ =>
          let v := ci.instantiateValueLevelParams! us
          openTo s (v.beta e.getAppArgs) (how.push s!"{s}: unfolded {c}") k
        | _ => return (none, how.push s!"{s}: the head {c} is not a definition")
      | none => return (none, how.push s!"{s}: the head {c} is not in the environment")
    | _ => return (none, how.push s!"{s}: the head is not a constant")

/-- The 54 field terms of an `IndLibB` value, as `(Class.field, term)`, with the `HOW` lines and
the problems found. -/
def fieldTerms (e : Expr) : MetaM (Array (String × Expr) × Array String × Array String) := do
  let env ← getEnv
  let mut out : Array (String × Expr) := #[]
  let mut how : Array String := #[]
  let mut probs : Array String := #[]
  let (ia?, h1) ← openTo ``BoundedChain.IndLibB e #[] 8
  how := how ++ h1
  let some ia := ia? | return (out, how, probs.push "the value does not open to IndLibB.mk")
  let ifs := getStructureFields env ``BoundedChain.IndLibB
  for (f, a) in ifs.zip ia do
    if f == `toUnivLibB then
      let (ua?, h2) ← openTo ``BoundedChain.UnivLibB a #[] 8
      how := how ++ h2
      match ua? with
      | none => probs := probs.push "toUnivLibB does not open to UnivLibB.mk"
      | some ua =>
        let ufs := getStructureFields env ``BoundedChain.UnivLibB
        for (g, b) in ufs.zip ua do
          if g == `toSetLibB then
            let (sa?, h3) ← openTo ``BoundedChain.SetLibB b #[] 8
            how := how ++ h3
            match sa? with
            | none => probs := probs.push "toSetLibB does not open to SetLibB.mk"
            | some sa =>
              let sfs := getStructureFields env ``BoundedChain.SetLibB
              for (h, c) in sfs.zip sa do
                out := out.push ("SetLibB." ++ h.toString, c)
          else
            out := out.push ("UnivLibB." ++ g.toString, b)
    else
      out := out.push ("IndLibB." ++ f.toString, a)
  let nS := (out.filter (·.1.startsWith "SetLibB.")).size
  let nU := (out.filter (·.1.startsWith "UnivLibB.")).size
  let nI := (out.filter (·.1.startsWith "IndLibB.")).size
  unless nS == 28 && nU == 18 && nI == 8 do
    probs := probs.push s!"field counts SetLibB={nS} UnivLibB={nU} IndLibB={nI} (want 28, 18, 8)"
  return (out, how, probs)

/-! ## One instance -/

/-- The bound argument `N` of a type `IndLibB N V`, evaluated by `whnf` to a numeral; `none` when
the type is not of that form or the argument does not evaluate to a literal. -/
def boundOf? (ty : Expr) : MetaM (Option Nat) := do
  unless ty.isAppOfArity ``BoundedChain.IndLibB 2 do return none
  match ← whnf (ty.getArg! 0) with
  | .lit (.natVal k) => return some k
  | _ => return none

/-- Audit `inst` at `u = 0`; `n` is its bound. Prints its lines; returns the number of failures. -/
def auditInstance (inst : Name) (n : Nat) (fuel : Nat) : MetaM Nat := do
  let tag := s!"{inst}.\{0}"
  let ci ← getConstInfo inst
  let mut failed := 0
  unless ci.levelParams.length == 1 do
    IO.println s!"AUDIT-FAIL {tag}: level parameters {ci.levelParams} (want one, u)"
    return 1
  let ty := ci.instantiateTypeLevelParams [Level.zero]
  -- the bound argument must be the numeral `n` (since build script 0.2.1;
  -- up to 0.2.0 only the carrier was checked)
  let bnd? ← boundOf? ty
  let bndStr := match bnd? with
    | some k => toString k
    | none => "NOT-A-NUMERAL"
  unless bnd? == some n do
    IO.println s!"AUDIT-FAIL {tag}: its bound argument is {bndStr} (want the numeral {n}; type {← ppExpr ty})"
    failed := failed + 1
  let carrier := ty.getAppArgs.getD 1 (mkConst `none)
  let carrierTy ← inferType carrier
  let carrierStr := match carrier with
    | .const c [l] => s!"{c}.\{{levelStr l}}"
    | _ => s!"NOT-A-CONSTANT {carrier}"
  let carrierLevelOk := match carrier with
    | .const c [l] => c == ``ZFSet && l.toNat == some n
    | _ => false
  let tyStr ← ppExpr carrierTy
  let tyLevelOk := match carrierTy with
    | .sort l => l.toNat == some (n + 2)
    | _ => false
  unless ty.isAppOfArity ``BoundedChain.IndLibB 2 && carrierLevelOk && tyLevelOk do
    IO.println s!"AUDIT-FAIL {tag}: its type is {← ppExpr ty} (want IndLibB {n} ZFSet.\{{n}}, carrier of type Type {n + 1})"
    failed := failed + 1
  let v := ci.instantiateValueLevelParams! [Level.zero]
  let (terms, how, probs) ← fieldTerms v
  for h in how do
    IO.println s!"HOW {tag}: {h}"
  for p in probs do
    IO.println s!"AUDIT-FAIL {tag}: {p}"
    failed := failed + 1
  for (key, t) in terms do
    let cs := dedupN t.getUsedConstants
    let axs ← collectAll cs
    let (axs2, missing, exhausted) ← ownWalk cs fuel
    let bad := outsideStandard axs
    let mut why : Array String := #[]
    unless missing.isEmpty do why := why.push s!"constants missing from the environment: {missing.toList}"
    if exhausted then why := why.push "the walk's fuel ran out"
    unless sortN (dedupN axs) == sortN (dedupN axs2) do
      why := why.push s!"collectAxioms gave [{showAx axs}], the own walk [{showAx axs2}]"
    unless bad.isEmpty do why := why.push s!"axioms outside propext, Classical.choice, Quot.sound: {bad.toList}"
    if t.hasFVar || t.hasMVar || t.hasLooseBVars then
      why := why.push "the term has free, meta or loose bound variables"
    for m in missing do
      IO.println s!"AUDIT-MISSING-CONST {m} (field {key} in {tag})"
    IO.println s!"FIELD {key} axioms=[{showAx axs}] in={tag}"
    unless why.isEmpty do
      IO.println s!"AUDIT-FAIL {key} in={tag}: {String.intercalate "; " why.toList}"
      failed := failed + 1
  IO.println s!"AUDIT-SUMMARY instance={tag} bound={bndStr} fields={terms.size} failed={failed} carrier={carrierStr} : {tyStr}"
  return failed

#eval show MetaM Unit from do
  let env ← getEnv
  let nconst := env.constants.fold (fun k _ _ => k + 1) 0
  let fuel := nconst + 1
  -- the controls
  let c1 ← collectAll #[``controlNone]
  let (c1w, c1m, c1x) ← ownWalk #[``controlNone] fuel
  let c2 ← collectAll #[``controlChoice]
  let (c2w, _, c2x) ← ownWalk #[``controlChoice] fuel
  -- an axiom of the environment outside the three (the first by name): whatever it is, the audit's
  -- classification must flag it
  let otherAx? : Option Name := env.constants.fold (fun acc nm ci =>
    match ci with
    | .axiomInfo _ =>
      if standardAxioms.contains nm then acc
      else match acc with
        | none => some nm
        | some m => if nm.toString < m.toString then some nm else some m
    | _ => acc) none
  let c3 ← match otherAx? with
    | some a => collectAll #[a]
    | none => pure #[]
  let planted := `BoundedChainTests.Audit.noSuchConstantPlanted
  let (_, c4m, _) ← ownWalk #[planted] fuel
  let (c5, _) ← openTo ``BoundedChain.SetLibB (mkConst ``Nat.zero) #[] 8
  -- the bound check: instIndLibB3's bound reads 3, so a planted expectation of 4 is a mismatch;
  -- a type that is not `IndLibB N V` has no bound
  let ty3 := (← getConstInfo ``BoundedChain.instIndLibB3).instantiateTypeLevelParams [Level.zero]
  let c6 ← boundOf? ty3
  let c6planted := c6 == some 4
  let c6none ← boundOf? (mkConst ``Nat)
  let ok1 := c1.isEmpty && c1w.isEmpty && c1m.isEmpty && !c1x
  let ok2 := c2.contains ``Classical.choice && (outsideStandard c2).isEmpty &&
    sortN (dedupN c2) == sortN (dedupN c2w) && !c2x
  let ok3 := match otherAx? with
    | some a => c3 == #[a] && outsideStandard c3 == #[a]
    | none => false
  let ok4 := c4m == #[planted]
  let ok5 := c5.isNone
  let ok6 := c6 == some 3 && !c6planted && c6none.isNone
  let ctl := if ok1 && ok2 && ok3 && ok4 && ok5 && ok6 then "pass" else "FAIL"
  IO.println s!"CONTROL {ctl} controlNone axioms=[{showAx c1}] own=[{showAx c1w}] (want none: {ok1}); controlChoice axioms=[{showAx c2}] own=[{showAx c2w}] (want Classical.choice among standard ones, walks agree: {ok2}); the axiom {otherAx?} (the first by name outside the three) axioms=[{showAx c3}] outside the three=[{showAx (outsideStandard c3)}] (want itself, flagged: {ok3}); planted missing name reported missing: {c4m.toList} (want it: {ok4}); Nat.zero opened as SetLibB.mk: {c5.isSome} (want false: {ok5}); instIndLibB3's bound read as {c6}, a planted expectation of 4 accepted: {c6planted}, the type Nat's bound read as {c6none} (want some 3, false, none: {ok6})"
  IO.println "LEGEND measured, per instance at u = 0: its type (IndLibB with the numeral bound, so no hypothesis and no class argument), its carrier and the carrier's type (AUDIT-SUMMARY); per field, the axioms its term reaches (FIELD lines; collectAxioms checked against an own walk), within propext, Classical.choice, Quot.sound; reached is an upper bound on the axioms (the 8 IndLibB fields name the given UnivLibB instance and so reach every axiom of every field of it); not measured: the universe levels of the constants a field reaches"
  let f3 ← auditInstance ``BoundedChain.instIndLibB3 3 fuel
  let f4 ← auditInstance ``BoundedChain.instIndLibB4 4 fuel
  IO.println s!"AUDIT-END failed={f3 + f4} control={ctl}"
  unless f3 + f4 == 0 && ctl == "pass" do
    throwError "axioms audit: {f3 + f4} failures, control {ctl}"

end BoundedChainTests.Audit
