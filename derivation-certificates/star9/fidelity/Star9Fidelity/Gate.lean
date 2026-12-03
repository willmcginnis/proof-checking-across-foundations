import Lean

/-!
# Star9Fidelity.Gate (star9-certificates-fidelity)

The fidelity gates,
adapted from the core's fidelity/Fidelity/NoSubjectWalk.lean and Fidelity/NoSubjectGate.lean. Given pairs
(restatement, subject theorem) the entry point `gate` prints `STAR9FID` lines and fails (an error)
unless all of these hold:

- (1) statements: for each of the 28, the subject theorem `PM.F9.X` exists; its leading binders
  are `{V : Ty → Type} {S : Sys V} {R : Reading} {τ : Ty}` (names, types and implicitness; for
  `PM.F9.f9_31_printed`, `{V} {S} {τ}`); and the restatement's type is `Expr`-equal to the
  subject's declared type with the `R` binder instantiated to `Reading.printed` (for
  `f9_31_printed`, to the declared type itself);
- (2) no subject proof: the transitive closure of the constants the restatements reach (through
  the types of every constant reached and the values of every definition, theorem and opaque
  constant reached) contains no theorem of the subject and no subject constant whose type is a
  proposition, except the constructors of `PM.F9.Thm9` and the auto-generated constructor lemmas
  (`C.injEq`, `C.inj`, `C.sizeOf_spec` for a subject constructor `C`, `T.noConfusion` for
  a subject inductive type `T`, the prefix checked in the environment since 0.1.1, and since 0.1.2
  only where Lean generates the name: `isAutoLemma`), which are listed;
  the allowed subject constants reached are printed. A subject constant is one declared by a
  module named `PM` or `PM.…`, or named under `PM`;
- the closed link: each restatement's value has the link's shape (`shapeProblem`: under its lambdas,
  `Star9Fidelity.link` applied to S, `Rho.ofLists` of the binders, its own closed theorem
  `closedOf X` as a constant, and `rfl`; since 0.1.1, in place of reachability, which a dead `have`
  satisfied);
- (3) counts: the pairs are exactly the expected subject names, no duplicate; the closed theorems
  exist as theorems; the certificate library (`entries`, a `List`) has as many entries;
- controls in the same environment: the walk of the subject's own `PM.F9.f9_2` is caught; a given
  bad restatement (through `PM.F9.f9_2` itself) is caught; the gate (1) comparison tells the
  restatement of one theorem from the declared type of another; since 0.1.1, a given restatement is
  told from its own declared type at `Reading.convention` and `Reading.withSwitch` (the types not
  definitionally equal, through `Thm9 S R`'s reading parameter; the formulas compared and printed,
  with a positive control), and a given dead-have restatement is caught by the shape.

0.1.1: the shape check, the auto-lemma prefix check, the reading
and dead-have controls, the shape mock flag.

0.1.2: every comparison of the shape check (`shapeOfValue`)
names itself in its problem text (`[lambdas]`, `[head]`, `[vst]`, `[rho-head]`, `[rho-vt]`,
`[rho-elem]`, `[rho-twice]`, `[rho-missing]`, `[rho-order]`, `[derivation]`, `[rfl-head]`,
`[rfl-term]`); a binder listed twice and a binder missing are told apart, and within each of
`Rho.ofLists`'s lists the binders must come in the order they are bound (as the exporter writes
them); controls: `shapeMutations` (changed values of real restatements, each caught by the
comparison it targets, the bases passing) and `Cfg.shapeDeclared` (declared restatements that
gate (1) passes). And `isAutoLemma` accepts only what Lean 4.34.1 generates: `inj`/`injEq`
under a constructor with at least one field of an inductive type that is never a proposition,
`sizeOf_spec` under any constructor of such a type (Lean generates it for nullary constructors too:
src/Lean/Meta/SizeOf.lean, `mkSizeOfSpecTheorems`; a reviewer's "at least one field" would refuse
real ones), `noConfusion` under such a type and tagged by Lean (`isNoConfusion`).

0.1.3: `shapeOfValue` is `shapeOfValueR` with no comparison turned
off (the same comparisons, in the same order); `shapeOfValueR relax` exists for the mock controls of
Star9FidelityTests/ShapeIsolation.lean. The tag of a problem names the FIRST comparison that fails;
`shapeMutations` and `Cfg.shapeDeclared` check that tag, which does not show that no later
comparison would catch the same value (ShapeIsolation.lean shows that, comparison by comparison).

Untrusted tooling: nothing here is a premise of any theorem.
-/

namespace Star9Fidelity.Gate
open Lean Elab Command Meta

/-- The 28 subject theorems. -/
def theNames : Array Name := #[
  `PM.F9.f9_2, `PM.F9.f9_21, `PM.F9.f9_22, `PM.F9.f9_23, `PM.F9.f9_24, `PM.F9.f9_25,
  `PM.F9.f9_3, `PM.F9.f9_32, `PM.F9.f9_33, `PM.F9.f9_34, `PM.F9.f9_35, `PM.F9.f9_36,
  `PM.F9.f9_361, `PM.F9.f9_37, `PM.F9.f9_371, `PM.F9.f9_4, `PM.F9.f9_401, `PM.F9.f9_41,
  `PM.F9.f9_411, `PM.F9.f9_42, `PM.F9.f9_421, `PM.F9.f9_5, `PM.F9.f9_501, `PM.F9.f9_51,
  `PM.F9.f9_511, `PM.F9.f9_52, `PM.F9.f9_521, `PM.F9.f9_31_printed]

/-- The one statement without a reading binder. -/
def noReading : Name := `PM.F9.f9_31_printed

/-- The closed theorem a restatement of `x` goes through: `Star9Cert.Closed.<x>`. -/
def closedOfDefault (x : Name) : Name := Name.append `Star9Cert.Closed x

/-! ## The walk (as the core's fidelity/Fidelity/NoSubjectWalk.lean) -/

def valueOf : ConstantInfo → Option Expr
  | .defnInfo v => some v.value
  | .thmInfo v => some v.value
  | .opaqueInfo v => some v.value
  | .axiomInfo _ => none
  | .quotInfo _ => none
  | .inductInfo _ => none
  | .ctorInfo _ => none
  | .recInfo _ => none

def isTheorem : ConstantInfo → Bool
  | .thmInfo _ => true
  | .defnInfo _ => false
  | .opaqueInfo _ => false
  | .axiomInfo _ => false
  | .quotInfo _ => false
  | .inductInfo _ => false
  | .ctorInfo _ => false
  | .recInfo _ => false

def kindName : ConstantInfo → String
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaqueInfo constant"
  | .axiomInfo _ => "axiomInfo constant"
  | .quotInfo _ => "quotient constant"
  | .inductInfo _ => "inductive type"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

def deps (ci : ConstantInfo) : Array Name :=
  match valueOf ci with
  | some v => ci.type.getUsedConstants ++ v.getUsedConstants
  | none => ci.type.getUsedConstants

/-- Every constant reachable from `starts` (the starts included), in the order met; an error
naming the first constant not in the environment, or if the fuel runs out. -/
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

def closure (env : Environment) (starts : Array Name) : Except String NameSet :=
  match closureOrdered env starts with
  | .ok p => .ok p.1
  | .error e => .error e

def moduleConstsAll (env : Environment) (mod : Name) : Except String (Array Name) :=
  match (env.header.moduleNames.toList.zip env.header.moduleData.toList).find? (fun p => p.1 == mod) with
  | none => .error s!"module {mod} is not imported"
  | some p => .ok p.2.constNames

def moduleConsts (env : Environment) (mod : Name) : Except String (Array Name) :=
  match moduleConstsAll env mod with
  | .ok a => .ok (a.filter (fun n => !n.isInternal))
  | .error e => .error e

/-- The subject's modules: every imported module named `PM` or `PM.…`. -/
def subjectModules (env : Environment) : Array Name :=
  env.header.moduleNames.filter (fun m => (`PM).isPrefixOf m)

def subjectConsts (env : Environment) : Except String (NameSet × Nat) := do
  let mut acc : NameSet := {}
  let mut count : Nat := 0
  for m in subjectModules env do
    let cs ← moduleConstsAll env m
    for n in cs do
      acc := acc.insert n
      count := count + 1
  return (acc, count)

def isSubjectConst (subj : NameSet) (n : Name) : Bool :=
  subj.contains n || (`PM).isPrefixOf n

/-- A constructor of the subject's `PM.F9.Thm9`. -/
def isThm9Ctor : ConstantInfo → Bool
  | .ctorInfo v => v.induct == `PM.F9.Thm9
  | .recInfo _ => false
  | .defnInfo _ => false
  | .thmInfo _ => false
  | .opaqueInfo _ => false
  | .axiomInfo _ => false
  | .quotInfo _ => false
  | .inductInfo _ => false

/-- The auto-generated constructor lemmas that `cases`/`injection` may introduce. -/
def autoSuffixes : Array String := #["injEq", "inj", "noConfusion", "sizeOf_spec"]

/-- An inductive type whose values are never proofs: its type ends, under its binders, in `Sort l`
with `l` never zero (`Type`, `Type u`); `Prop`, or `Sort u` for a universe parameter, fails. -/
def inductNeverProp (iv : InductiveVal) : Bool :=
  match iv.type.getForallBody with
  | .sort l => l.isNeverZero
  | _ => false

/-- Whether constructor info `pci` heads a constructor of an inductive type that is never a
proposition, with at least `minFields` fields. -/
def ctorOfTypeOk (env : Environment) (minFields : Nat) : ConstantInfo → Bool
  | .ctorInfo cv =>
    decide (minFields ≤ cv.numFields) &&
      (match env.find? cv.induct with
       | some (.inductInfo iv) => inductNeverProp iv
       | _ => false)
  | .inductInfo _ => false
  | .defnInfo _ => false
  | .thmInfo _ => false
  | .opaqueInfo _ => false
  | .axiomInfo _ => false
  | .quotInfo _ => false
  | .recInfo _ => false

/-- Whether constant info `pci` is an inductive type that is never a proposition. -/
def inductOk : ConstantInfo → Bool
  | .inductInfo iv => inductNeverProp iv
  | .ctorInfo _ => false
  | .defnInfo _ => false
  | .thmInfo _ => false
  | .opaqueInfo _ => false
  | .axiomInfo _ => false
  | .quotInfo _ => false
  | .recInfo _ => false

/-- `n` (named under `PM`) is allowed as an
auto-generated constructor lemma only where Lean 4.34.1 generates that name: `C.inj` and `C.injEq`
for a constructor `C` with at least one field of an inductive type that is never a proposition
(src/Lean/Meta/Injective.lean, `mkInjectiveTheorems`: `numFields > 0`, not an inductive
predicate); `C.sizeOf_spec` for any constructor `C` of such a type, nullary ones included
(src/Lean/Meta/SizeOf.lean, `mkSizeOfSpecTheorems` runs over every constructor; not an inductive
predicate); `T.noConfusion` for such a type `T`, and only when Lean's own `isNoConfusion` tag is on
`n` (src/Lean/Meta/Constructions/NoConfusion.lean, `markNoConfusion`). Checked in the environment;
the fidelity script also pins the list the walk reaches. -/
def isAutoLemma (env : Environment) (n : Name) : Bool :=
  match n with
  | .str p s =>
    (`PM).isPrefixOf p &&
      (match env.find? p with
       | some pci =>
         ((s == "inj" || s == "injEq") && ctorOfTypeOk env 1 pci) ||
           (s == "sizeOf_spec" && ctorOfTypeOk env 0 pci) ||
           (s == "noConfusion" && inductOk pci && isNoConfusion env n)
       | none => false)
  | .num _ _ => false
  | .anonymous => false

/-- Why a subject constant is forbidden, `none` when it is allowed, and whether it was allowed
by the auto-generated list (second component). Fail closed when the type cannot be classified. -/
def classify (n : Name) (ci : ConstantInfo) : MetaM (Option String × Bool) := do
  if isThm9Ctor ci then return (none, false)
  if isAutoLemma (← getEnv) n then return (none, true)
  if isTheorem ci then return (some "theorem", false)
  try
    if (← isProp ci.type) then
      return (some s!"{kindName ci} whose type is a proposition", false)
    else
      return (none, false)
  catch _ =>
    return (some s!"{kindName ci} whose type could not be classified", false)

/-- The subject constants among `order`: forbidden (with reasons), allowed by the auto list,
and the other allowed ones, each sorted by name. -/
def subjectReached (env : Environment) (subj : NameSet) (order : Array Name) :
    MetaM (Array (Name × String) × Array Name × Array Name) := do
  let mut bad : Array (Name × String) := #[]
  let mut auto : Array Name := #[]
  let mut ok : Array Name := #[]
  for n in order do
    if isSubjectConst subj n then
      match env.find? n with
      | some ci =>
        match (← classify n ci) with
        | (some why, _) => bad := bad.push (n, why)
        | (none, true) => auto := auto.push n
        | (none, false) => ok := ok.push n
      | none => bad := bad.push (n, "not in the environment")
  let byName := fun (a b : Name) => decide (a.toString < b.toString)
  return (bad.qsort (fun a b => byName a.1 b.1), auto.qsort byName, ok.qsort byName)

/-! ## Gate (1): the statement -/

def tyConst : Expr := .const `PM.Ty []
def tyArrowType : Expr := .forallE `a tyConst (.sort (.succ .zero)) .default

/-- Check one leading binder: its name, its type (`Expr` equality) and that it is implicit. -/
def checkBinder (what : String) (n : Name) (t : Expr) (bi : BinderInfo) (wn : Name) (wt : Expr) :
    Except String Unit :=
  if n != wn then .error s!"{what}: binder named {n}, want {wn}"
  else if !(t == wt) then .error s!"{what}: binder {n} has type {t}, want {wt}"
  else if bi != .implicit then .error s!"{what}: binder {n} is not implicit"
  else .ok ()

/-- The type a restatement of the subject theorem with type `ty` must have at the reading `r`: the
leading binders checked, then `R` instantiated to `r` (or the type itself without `R`). Gate (1)
uses `Reading.printed` (`expectedType`); the reading control another reading. -/
def expectedTypeAt (what : String) (ty : Expr) (withR : Bool) (r : Expr) : Except String Expr := do
  match ty with
  | .forallE nV tV b1 biV =>
    checkBinder what nV tV biV `V tyArrowType
    match b1 with
    | .forallE nS tS b2 biS =>
      checkBinder what nS tS biS `S (mkApp (.const `PM.Sys []) (.bvar 0))
      if withR then
        match b2 with
        | .forallE nR tR b3 biR =>
          checkBinder what nR tR biR `R (.const `PM.F9.Reading [])
          match b3 with
          | .forallE nT tT _ biT =>
            checkBinder what nT tT biT `τ tyConst
            return .forallE nV tV (.forallE nS tS (b3.instantiate1 r) biS) biV
          | _ => throw s!"{what}: no fourth binder"
        | _ => throw s!"{what}: no third binder"
      else
        match b2 with
        | .forallE nT tT _ biT =>
          checkBinder what nT tT biT `τ tyConst
          return ty
        | _ => throw s!"{what}: no third binder"
    | _ => throw s!"{what}: no second binder"
  | _ => throw s!"{what}: no binder"

/-- The reading control: every type at two readings differs through `Thm9 S R`'s reading
parameter alone, so this compares the formulas themselves. Both types are `∀ V S τ b…, Thm9 S R X`
with the same binders; `some true` when the two `X` are not definitionally equal (under the first
type's binders), `some false` when they are, `none` when it cannot tell. -/
def formulaDiffers (a b : Expr) : MetaM (Option Bool) :=
  try
    forallTelescope a fun xs body1 => do
      let body2 ← instantiateForall b xs
      if body1.isAppOfArity `PM.F9.Thm9 4 && body2.isAppOfArity `PM.F9.Thm9 4 then
        let same ← withTransparency .default (isDefEq body1.appArg! body2.appArg!)
        return some !same
      else
        return none
  catch _ => return none

/-- Gate (1)'s expected type: `expectedTypeAt` at `Reading.printed`. -/
def expectedType (what : String) (ty : Expr) (withR : Bool) : Except String Expr :=
  expectedTypeAt what ty withR (.const `PM.F9.Reading.printed [])

/-- Gate (1) for one pair: `none` when it holds, else the problem. -/
def statementProblem (env : Environment) (restated subj : Name) : Option String :=
  match env.find? subj, env.find? restated with
  | some cs, some cr =>
    if !isTheorem cs then some s!"{subj} is not a theorem"
    else if !isTheorem cr then some s!"{restated} is not a theorem"
    else if !cs.levelParams.isEmpty || !cr.levelParams.isEmpty then some s!"{restated} or {subj} has universe parameters"
    else
      match expectedType subj.toString cs.type (subj != noReading) with
      | .error e => some e
      | .ok want => if cr.type == want then none else some s!"{restated}: type differs from {subj}'s at Reading.printed"
  | none, _ => some s!"no subject theorem {subj}"
  | _, none => some s!"no restatement {restated}"

/-- Whether the closure of the value of theorem `t` contains theorem `c`. -/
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

/-- The elements of a list literal (`List.cons`/`List.nil` applications), `none` for anything else. -/
def listElems (e : Expr) (fuel : Nat := 10000) : Option (Array Expr) := Id.run do
  let mut cur := e.consumeMData
  let mut acc : Array Expr := #[]
  for _ in [0:fuel] do
    match cur.getAppFnArgs with
    | (``List.cons, #[_, a, tl]) =>
      acc := acc.push a.consumeMData
      cur := tl.consumeMData
    | (``List.nil, #[_]) => return some acc
    | _ => return none
  return none

/-- the closed link as a check of the SHAPE of a restatement's value, not of
reachability (a dead `have` made the closed theorem reachable without using it). `none` when the
value of theorem `t` is, `mdata` aside, exactly

  `fun V S τ b₁ … bₖ => @Star9Fidelity.link V S τ (@Star9Fidelity.Rho.ofLists V τ ps fs xs) Γ φ c h`

with k ≥ 1; `V`, `S`, `τ` the first three lambdas' variables; `ps`, `fs`, `xs` list literals whose
elements are the variables b₁ … bₖ, each exactly once, within each list in the order they are bound
(since 0.1.2; each comparison names itself by a tag in the problem text); `c` the constant `c` itself (no level
arguments); and `h` the elaborated `rfl`: `@rfl Bool true`, `@rfl Bool (allSome V τ ρ Γ)` with the
same `ρ` and `Γ`, or the same with `Eq.refl`. `Γ` and `φ` (implicit, fixed by `c`'s type and
checked by the kernel) are not constrained here; the walk (gate (2)) sees every constant in them.
Otherwise the problem.

The comparisons run in order and the first one that fails is reported, so a value with several
defects is reported by its first. Since 0.1.3 the body is
`shapeOfValueR relax`, where `relax tag = true` turns off the comparison tagged `tag` (MOCK ONLY:
the controls in Star9FidelityTests/ShapeIsolation.lean, which show for eleven of the twelve
comparisons a changed value that it alone catches; the twelfth, `[rho-twice]`, cannot be isolated,
because a binder listed twice always also fails `[rho-missing]`, one of two ways: by the length test
when the copy is added to the lists, and by the missing-binder test when the copy takes another
binder's place, so the lists still hold as many entries as there are binders; the comment corrected
by a later review). `shapeOfValue` is `shapeOfValueR` with nothing turned off, the same
comparisons in the same order as 0.1.2. Turned off: `[lambdas]` proceeds with k := n - 3
(truncated); `[head]` waives the head constant only, and still needs 8 arguments (with fewer, nothing
after it could be read); `[rho-head]` likewise waives the constant and still needs 5 arguments;
`[rho-elem]` reads a list that is not a literal as empty and skips an element that is not one of
the inner variables; `[rfl-head]` waives the constant and still needs 2 arguments; every other
comparison is skipped. -/
def shapeOfValueR (relax : String → Bool) (t c : Name) (v0 : Expr) : Option String := Id.run do
      let mut v := v0.consumeMData
      let mut n : Nat := 0
      for _ in [0:10000] do
        match v with
        | .lam _ _ b _ =>
          v := b.consumeMData
          n := n + 1
        | _ => break
      if n < 4 && !relax "lambdas" then return some s!"{t}: [lambdas] {n} leading lambdas, want V S τ and at least one more"
      let k := n - 3
      let bV : Expr := .bvar (n - 1)
      let bS : Expr := .bvar (n - 2)
      let bT : Expr := .bvar (n - 3)
      let (fn, args) := v.getAppFnArgs
      if (fn != `Star9Fidelity.link && !relax "head") || args.size != 8 then
        return some s!"{t}: [head] under its {n} lambdas the value is not an application of Star9Fidelity.link to 8 arguments (head constant {fn}; a let: {v.getAppFn.isLet}; is a lambda: {v.getAppFn.isLambda}, {args.size} arguments)"
      let a := args.map (·.consumeMData)
      if !(a[0]! == bV && a[1]! == bS && a[2]! == bT) && !relax "vst" then
        return some s!"{t}: [vst] link's V, S, τ are not the value's first three variables"
      let (rf, rargs) := a[3]!.getAppFnArgs
      if (rf != `Star9Fidelity.Rho.ofLists && !relax "rho-head") || rargs.size != 5 then
        return some s!"{t}: [rho-head] link's assignment is not Star9Fidelity.Rho.ofLists applied to 5 arguments"
      let r := rargs.map (·.consumeMData)
      if !(r[0]! == bV && r[1]! == bT) && !relax "rho-vt" then
        return some s!"{t}: [rho-vt] Rho.ofLists's V, τ are not the value's first and third variables"
      -- each list's elements as inner-variable indices (b₁ … bₖ are indices k-1 … 0)
      let mut lists : Array (Array Nat) := #[]
      for l in #[r[2]!, r[3]!, r[4]!] do
        match listElems l with
        | none =>
          if relax "rho-elem" then lists := lists.push #[]
          else return some s!"{t}: [rho-elem] an argument of Rho.ofLists is not a list literal"
        | some es =>
          let mut li : Array Nat := #[]
          for e in es do
            match e with
            | .bvar i =>
              if i < k then li := li.push i
              else if !relax "rho-elem" then return some s!"{t}: [rho-elem] an element of Rho.ofLists's lists is not one of the {k} inner variables"
            | _ => if !relax "rho-elem" then return some s!"{t}: [rho-elem] an element of Rho.ofLists's lists is not a variable"
          lists := lists.push li
      let idx : Array Nat := lists.foldl (· ++ ·) #[]
      -- twice, missing and order are three comparisons, each with its tag
      let mut twice : Nat := 0
      for j in [0:idx.size] do
        if (idx.extract 0 j).contains idx[j]! then twice := twice + 1
      if twice != 0 && !relax "rho-twice" then
        return some s!"{t}: [rho-twice] {twice} of the {idx.size} entries of Rho.ofLists's lists repeat an inner variable already listed (want each of the {k} exactly once)"
      let mut missing : Nat := 0
      for i in [0:k] do
        if !idx.contains i then missing := missing + 1
      if (missing != 0 || idx.size != k) && !relax "rho-missing" then
        return some s!"{t}: [rho-missing] Rho.ofLists's lists hold {idx.size} variables, {missing} of the {k} inner variables missing (want each exactly once)"
      if !relax "rho-order" then
        for li in lists do
          for j in [1:li.size] do
            if li[j - 1]! ≤ li[j]! then
              return some s!"{t}: [rho-order] a list of Rho.ofLists does not hold its variables in the order they are bound"
      if !(a[6]! == .const c []) && !relax "derivation" then
        return some s!"{t}: [derivation] link's derivation is not the constant {c}"
      let (hf, hargs) := a[7]!.getAppFnArgs
      if (!(hf == ``rfl || hf == ``Eq.refl) && !relax "rfl-head") || hargs.size != 2 then
        return some s!"{t}: [rfl-head] link's last argument is not rfl"
      let h := hargs.map (·.consumeMData)
      let viaAllSome := h[1]! == mkAppN (.const `Star9Fidelity.allSome []) #[bV, bT, a[3]!, a[4]!]
      if !(h[0]! == .const ``Bool [] && (h[1]! == .const ``Bool.true [] || viaAllSome)) && !relax "rfl-term" then
        return some s!"{t}: [rfl-term] link's last argument is rfl at another term (of {h[1]!.getAppFn})"
      return none

/-- The shape check: `shapeOfValueR` with no comparison turned off. -/
def shapeOfValue (t c : Name) (v0 : Expr) : Option String := shapeOfValueR (fun _ => false) t c v0

/-- `shapeOfValue` on the value of theorem `t` (0.1.2: the comparisons on a value, split out so the
controls can run them on changed values). -/
def shapeProblem (env : Environment) (t c : Name) : Option String :=
  match env.find? t with
  | none => some s!"unknown constant {t}"
  | some ci =>
    match valueOf ci with
    | none => some s!"{t} has no value"
    | some v0 => shapeOfValue t c v0

/-! ## Controls on the shape check's comparisons

Each control takes the value of a real restatement that passes the shape check (the base, itself
checked), changes ONE argument of its `Star9Fidelity.link` application, and requires the shape
check to report a problem tagged with the comparison the change targets (`[tag]` in the text). -/

/-- Whether problem text `p` names the comparison tagged `tag` (the text holds `[tag]`). -/
def taggedWith (p tag : String) : Bool := (p.splitOn s!"[{tag}]").length > 1

/-- `v`'s leading lambdas (name, type, binder info) and the body under them, `mdata` dropped. -/
def peelLams (v0 : Expr) : Array (Name × Expr × BinderInfo) × Expr := Id.run do
  let mut v := v0.consumeMData
  let mut bs : Array (Name × Expr × BinderInfo) := #[]
  for _ in [0:10000] do
    match v with
    | .lam n t b bi =>
      bs := bs.push (n, t, bi)
      v := b.consumeMData
    | _ => break
  return (bs, v)

/-- The lambdas `bs` (outermost first) around `body`. -/
def wrapLams (bs : Array (Name × Expr × BinderInfo)) (body : Expr) : Expr :=
  bs.foldr (fun b acc => .lam b.1 b.2.1 acc b.2.2) body

/-- A list literal of element type `α`, universe levels `us`, holding `es`. -/
def listLitOf (us : List Level) (α : Expr) (es : Array Expr) : Expr :=
  es.foldr (fun e acc => mkAppN (.const ``List.cons us) #[α, e, acc]) (mkApp (.const ``List.nil us) α)

/-- The list literal `orig` with its elements replaced by `es` (same element type and levels). -/
def relist (orig : Expr) (es : Array Expr) : Option Expr :=
  let o := orig.consumeMData
  match o.getAppFn with
  | .const nm us =>
    let args := o.getAppArgs
    if nm == ``List.cons && args.size == 3 then some (listLitOf us args[0]! es)
    else if nm == ``List.nil && args.size == 1 then some (listLitOf us args[0]! es)
    else none
  | _ => none

/-- The eight arguments `a` with argument `i` replaced by `x`; `none` unless there are eight. -/
def replaceArg (a : Array Expr) (i : Nat) (x : Expr) : Option (Array Expr) :=
  if a.size != 8 then none
  else some ((#[0, 1, 2, 3, 4, 5, 6, 7] : Array Nat).map fun j => if j == i then x else a[j]!)

/-- The eight arguments `a` with list `i` (0 props, 1 functions, 2 variables) of the
`Rho.ofLists` argument changed by `f` on its elements (and the copy of that argument in the last one,
the elaborated `rfl`, changed alike). -/
def changeRhoList (i : Nat) (f : Array Expr → Array Expr) (a : Array Expr) : Option (Array Expr) :=
  if a.size != 8 then none
  else
    let r := a[3]!.consumeMData
    let rargs := r.getAppArgs
    if !(r.getAppFn.isConstOf `Star9Fidelity.Rho.ofLists) || rargs.size != 5 || i > 2 then none
    else
      match listElems rargs[2 + i]! with
      | none => none
      | some es =>
        match relist rargs[2 + i]! (f es) with
        | none => none
        | some l2 =>
          let r2 := mkAppN r.getAppFn ((#[0, 1, 2, 3, 4] : Array Nat).map fun j => if j == 2 + i then l2 else rargs[j]!)
          -- the elaborated rfl may carry a copy of the assignment (`@rfl Bool (allSome V τ ρ Γ)`):
          -- it is changed with it, so the rfl comparison still holds and the change is one change
          let h2 := (a[7]!).replace fun e => if e.consumeMData == r then some r2 else none
          match replaceArg a 3 r2 with
          | none => none
          | some a2 => replaceArg a2 7 h2

/-- The value `v0` with the arguments of its `Star9Fidelity.link` application (under its lambdas)
changed by `change`; `none` when the value has no such application or `change` gives none. -/
def mutateValue (v0 : Expr) (change : Array Expr → Option (Array Expr)) : Option Expr :=
  let (bs, body) := peelLams v0
  if !(body.getAppFn.isConstOf `Star9Fidelity.link) then none
  else (change (body.getAppArgs.map (·.consumeMData))).map fun a2 => wrapLams bs (mkAppN body.getAppFn a2)

/-- One control: the value of restatement `base` (linked through `closed`), changed by `change`,
must be caught by the comparison tagged `tag`. -/
structure ShapeMutation where
  label : String
  base : Name
  closed : Name
  tag : String
  change : Array Expr → Option (Array Expr)

/-- The bases: ✱9·2 (`Rho.ofLists [] [φ] [y]`) and ✱9·4 (`Rho.ofLists [p, q] [φ] []`). -/
def mutBase1 : Name × Name := (`Star9Fidelity.PM.F9.f9_2, `Star9Cert.Closed.PM.F9.f9_2)
def mutBase2 : Name × Name := (`Star9Fidelity.PM.F9.f9_4, `Star9Cert.Closed.PM.F9.f9_4)

/-- The changes, one comparison each. -/
def shapeMutations : Array ShapeMutation := #[
  { label := "derivation-another-closed-theorem", base := mutBase1.1, closed := mutBase1.2, tag := "derivation",
    change := fun a => replaceArg a 6 (.const `Star9Cert.Closed.PM.F9.f9_21 []) },
  { label := "derivation-not-a-constant", base := mutBase1.1, closed := mutBase1.2, tag := "derivation",
    change := fun a => replaceArg a 6 (mkAppN (.const ``id [.succ .zero]) #[.sort .zero, a.getD 6 (.bvar 0)]) },
  { label := "rho-binder-missing", base := mutBase1.1, closed := mutBase1.2, tag := "rho-missing",
    change := changeRhoList 2 (fun _ => #[]) },
  { label := "rho-binder-twice", base := mutBase1.1, closed := mutBase1.2, tag := "rho-twice",
    change := changeRhoList 2 (fun es => es ++ es) },
  { label := "rho-binders-swapped", base := mutBase2.1, closed := mutBase2.2, tag := "rho-order",
    change := changeRhoList 0 (fun es => es.reverse) },
  { label := "last-argument-not-rfl", base := mutBase1.1, closed := mutBase1.2, tag := "rfl-head",
    change := fun a => replaceArg a 7 (mkAppN (.const ``id [.zero]) #[.sort .zero, a.getD 7 (.bvar 0)]) },
  { label := "rfl-at-another-term", base := mutBase1.1, closed := mutBase1.2, tag := "rfl-term",
    change := fun a => replaceArg a 7 (mkAppN (.const ``rfl [.succ .zero]) #[.const ``Bool [], .const ``Bool.false []]) }]

/-- Run the mutation controls: lines and problems. -/
def runShapeMutations (env : Environment) : Array String × Array String := Id.run do
  let mut lines : Array String := #[]
  let mut problems : Array String := #[]
  let mut basesOk : Nat := 0
  for (b, c) in #[mutBase1, mutBase2] do
    match env.find? b with
    | some ci =>
      match valueOf ci with
      | some v =>
        match shapeOfValue b c v with
        | none =>
          basesOk := basesOk + 1
          lines := lines.push s!"STAR9FID control shape-base {b}: the shape check passes it (positive control) pass"
        | some p =>
          lines := lines.push s!"STAR9FID control shape-base {b}: {p} FAIL"
          problems := problems.push s!"control: the shape-control base {b} does not pass the shape check"
      | none => problems := problems.push s!"control: the shape-control base {b} has no value"
    | none => problems := problems.push s!"control: no shape-control base {b}"
  let mut caught : Nat := 0
  for m in shapeMutations do
    let v? : Option Expr := (env.find? m.base).bind fun ci => (valueOf ci).bind fun v => mutateValue v m.change
    match v? with
    | none =>
      lines := lines.push s!"STAR9FID control shape-mutation {m.label} on {m.base}: the change could not be made FAIL"
      problems := problems.push s!"control: shape mutation {m.label} could not be made"
    | some v =>
      match shapeOfValue m.base m.closed v with
      | none =>
        lines := lines.push s!"STAR9FID control shape-mutation {m.label} on {m.base}: the shape check passes it NOT caught FAIL"
        problems := problems.push s!"control: shape mutation {m.label} was not caught"
      | some p =>
        if taggedWith p m.tag then
          caught := caught + 1
          lines := lines.push s!"STAR9FID control shape-mutation {m.label} on {m.base}: {p}; caught by [{m.tag}] pass"
        else
          lines := lines.push s!"STAR9FID control shape-mutation {m.label} on {m.base}: {p}; caught, but not by the comparison [{m.tag}] FAIL"
          problems := problems.push s!"control: shape mutation {m.label} was not caught by [{m.tag}]"
  let ok := problems.size == 0
  lines := lines.push s!"STAR9FID control shape-mutations caught={caught} of {shapeMutations.size} bases-passing={basesOk} of 2 {if ok then "pass" else "FAIL"}"
  return (lines, problems)

/-- The length of a list-valued constant, by unfolding its spine (`whnfD`), with fuel. -/
def listLength (e : Expr) (fuel : Nat := 100000) : MetaM (Option Nat) := do
  let mut cur := e
  let mut n : Nat := 0
  for _ in [0:fuel] do
    let w ← whnfD cur
    match w.getAppFnArgs with
    | (``List.cons, #[_, _, tl]) =>
      n := n + 1
      cur := tl
    | (``List.nil, #[_]) => return some n
    | _ => return none
  return none

/-- The theorems module `mod` declares, as pairs (`Star9Fidelity.<X>`, `<X>`), and the problems
with the rest of what it declares. -/
def restatedOfModule (env : Environment) (mod : Name) :
    Except String (Array (Name × Name) × Array String) := do
  let declared ← moduleConsts env mod
  let mut pairs : Array (Name × Name) := #[]
  let mut problems : Array String := #[]
  for n in declared do
    match env.find? n with
    | some (.thmInfo _) =>
      if (`Star9Fidelity).isPrefixOf n then pairs := pairs.push (n, n.replacePrefix `Star9Fidelity .anonymous)
      else problems := problems.push s!"theorem outside the Star9Fidelity namespace: {n}"
    | _ => problems := problems.push s!"declared but not a theorem: {n}"
  return (pairs, problems)

/-- What a run of the gate checks. -/
structure Cfg where
  /-- the subject theorems the pairs must name, exactly -/
  names : Array Name := theNames
  /-- the closed theorem each restatement must go through; `.anonymous` skips the closed link -/
  closedOf : Name → Name := closedOfDefault
  /-- the certificate library whose length must equal `names.size`; `none` skips (reported) -/
  entries : Option Name := some `Star9Cert.lib9
  /-- a bad restatement the walk must catch (control) -/
  badControl : Option Name := none
  /-- landmarks the union walk must reach -/
  landmarks : Array Name := #[`Star9Fidelity.link, `Star9Fidelity.peq_imp', `DerivCert.Closed.PM.t2_08]
  /-- MOCK ONLY (tests): gate (2)'s finding is printed but not counted, so a must-fail fixture whose
  one defect is a forbidden subject constant is shown to be accepted with only that check relaxed;
  the verdict line then starts `STAR9FID MOCK(walk relaxed) VERDICT`, never the real one -/
  mockRelaxWalk : Bool := false
  /-- MOCK ONLY (tests): the closed link's shape findings are printed but not counted (as
  `mockRelaxWalk`, for a fixture whose one defect is the shape); the verdict line then starts
  `STAR9FID MOCK(shape relaxed) VERDICT` -/
  mockRelaxShape : Bool := false
  /-- a restatement (and its subject theorem) whose value makes the closed theorem reachable but does
  not have the link's shape: the shape check must catch it while the reachability the gate checked
  before the shape check was added holds (control) -/
  shapeControl : Option (Name × Name) := none
  /-- (s, o): a subject theorem `s` whose restatement's type must be `Expr`-different from, and not
  definitionally equal to, the subject's declared type at `Reading.convention` and at
  `Reading.withSwitch` (gate (1) tells the reading apart; control), with the formulas compared
  too; `o` is another subject theorem with the same binders, whose formula must differ from the
  restatement's (the formula comparison's positive control) -/
  readingControl : Option (Name × Name) := none
  /-- run the shape check's mutation controls (`shapeMutations`) -/
  shapeMutationControls : Bool := false
  /-- (b, s, tag): declared restatements `b` of subject theorem `s` that gate (1) passes and whose
  value differs from the real one in one argument of the link; the shape check must catch each by
  the comparison tagged `tag` -/
  shapeDeclared : Array (Name × Name × String) := #[]

/-- Run the gates on `pairs` (restatement, subject theorem), starting from the problems `pre`;
print `STAR9FID` lines; succeed with the verdict line, or fail with an error. -/
def gate (cfg : Cfg) (pairs : Array (Name × Name)) (pre : Array String) : CommandElabM Unit := do
  let env ← getEnv
  let mut problems : Array String := pre
  let thms := pairs.map (·.1)
  let named := pairs.map (·.2)
  -- (3) counts
  let missing := cfg.names.filter (fun r => !named.contains r)
  let extra := named.filter (fun r => !cfg.names.contains r)
  for r in missing do problems := problems.push s!"not restated: {r}"
  for r in extra do problems := problems.push s!"restated but not expected: {r}"
  let mut dup : Nat := 0
  for i in [0:named.size] do
    if (named.extract 0 i).contains named[i]! then dup := dup + 1
  if dup > 0 then problems := problems.push s!"{dup} subject names restated more than once"
  IO.println s!"STAR9FID count restated={thms.size} pre-problems={pre.size} expected={cfg.names.size} missing={missing.size} extra={extra.size} duplicates={dup}"
  let mut nclosed : Nat := 0
  let mut nclosedSkipped : Nat := 0
  for x in cfg.names do
    let c := cfg.closedOf x
    if c == .anonymous then nclosedSkipped := nclosedSkipped + 1
    else match env.find? c with
      | some (.thmInfo _) => nclosed := nclosed + 1
      | _ => problems := problems.push s!"no closed theorem {c}"
  let mut entriesLine := "skipped (no library named)"
  match cfg.entries with
  | none => pure ()
  | some lib =>
    if env.contains lib then
      match (← liftTermElabM <| listLength (.const lib [])) with
      | some n =>
        entriesLine := s!"{n}"
        if n != cfg.names.size then problems := problems.push s!"{lib} has {n} entries, want {cfg.names.size}"
      | none =>
        entriesLine := "NO READING"
        problems := problems.push s!"the length of {lib} could not be read"
    else
      entriesLine := "NO READING"
      problems := problems.push s!"no library constant {lib}"
  IO.println s!"STAR9FID counts restatements={thms.size} closed-theorems={nclosed} closed-skipped={nclosedSkipped} entries={entriesLine} (want {cfg.names.size} each)"
  -- (1) statements
  let mut same : Nat := 0
  for (n, s) in pairs do
    match statementProblem env n s with
    | none => same := same + 1
    | some p => problems := problems.push p
  IO.println s!"STAR9FID statements same={same} of {pairs.size}"
  -- control for (1): the restatement of one theorem is told from another's declared type
  if pairs.size ≥ 2 then
    let (n0, _) := pairs[0]!
    let (_, s1) := pairs[1]!
    let told := (statementProblem env n0 s1).isSome
    IO.println s!"STAR9FID control statement-mismatch({n0} against {s1})={if told then "told apart" else "NOT told apart"} {if told then "pass" else "FAIL"}"
    if !told then problems := problems.push "control: gate (1) did not tell two statements apart"
  -- control for (1): the reading is told apart. At both other readings the types are not
  -- definitionally equal; that difference is in `Thm9 S R`'s reading parameter, and the formulas
  -- are printed too (for the 27 statements with a reading binder they coincide definitionally:
  -- Star9FidelityTests/GateControls.lean's survey), with the formula comparison's own positive
  -- control (the subject `o`, another statement with the same binders, must differ in its formula)
  match cfg.readingControl with
  | none => IO.println "STAR9FID control other-reading skipped (none given)"
  | some (s, o) =>
    match pairs.find? (fun p => p.2 == s), env.find? s, env.find? o with
    | some (n, _), some cs, some co =>
      match env.find? n with
      | some cr =>
        let mut verdicts : Array String := #[]
        let mut ok := true
        for rd in #[`PM.F9.Reading.convention, `PM.F9.Reading.withSwitch] do
          match expectedTypeAt s.toString cs.type true (.const rd []) with
          | .error e =>
            ok := false
            verdicts := verdicts.push s!"{rd}: {e}"
          | .ok other =>
            let differ := !(cr.type == other)
            let defeq ← liftTermElabM <| try withTransparency .default (isDefEq cr.type other) catch _ => pure true
            let fdiff ← liftTermElabM <| formulaDiffers cr.type other
            if !differ || defeq || fdiff == none then ok := false
            verdicts := verdicts.push s!"{rd}: {if differ then "told apart" else "NOT told apart"}, types {if defeq then "definitionally equal (or no reading)" else "not definitionally equal"}, Thm9's formulas {match fdiff with | some true => "not definitionally equal" | some false => "definitionally equal" | none => "NO READING"}"
        let fctl ← match expectedType o.toString co.type true with
          | .ok ot => liftTermElabM <| formulaDiffers cr.type ot
          | .error _ => pure none
        if fctl != some true then ok := false
        IO.println s!"STAR9FID control other-reading({n} against {s}'s declared type) {verdicts}; instrument control, the formula against {o}'s at Reading.printed: {match fctl with | some true => "not definitionally equal" | some false => "definitionally equal" | none => "NO READING"} {if ok then "pass" else "FAIL"}"
        if !ok then problems := problems.push s!"control: gate (1) did not tell {n} from {s} at another reading"
      | none => problems := problems.push s!"control other-reading: no restatement {n}"
    | _, _, _ => problems := problems.push s!"control other-reading: {s} is not among the pairs, or {s} or {o} is unknown"
  -- (2) the walk
  let (union, order) ← match closureOrdered env thms with
    | .ok p => pure p
    | .error e => throwError "STAR9FID walk failed: {e}"
  let seenMarks := cfg.landmarks.filter union.contains
  IO.println s!"STAR9FID walk restatements={thms.size} closure-constants={order.size} landmarks-reached={seenMarks.size}/{cfg.landmarks.size}"
  if seenMarks.size != cfg.landmarks.size then
    problems := problems.push s!"the walk did not reach {cfg.landmarks.filter (fun m => !seenMarks.contains m)}"
  let smods := subjectModules env
  let (subj, nsubj) ← match subjectConsts env with
    | .ok p => pure p
    | .error e => throwError "STAR9FID cannot list the subject's constants: {e}"
  IO.println s!"STAR9FID subject modules={smods.size} constants={nsubj}"
  let (sForb, sAuto, sAllowed) ← liftTermElabM <| subjectReached env subj order
  IO.println s!"STAR9FID allow-list: the constructors of PM.F9.Thm9; auto-generated constructor lemmas where Lean generates them: inj or injEq under a subject constructor with a field of a never-Prop inductive type, sizeOf_spec under any constructor of one, noConfusion under one with Lean's isNoConfusion tag (checked in the environment; the script pins the list reached)"
  IO.println s!"STAR9FID subject-walk forbidden-reached={sForb.size} auto-allowed-reached={sAuto.size} allowed-reached={sAllowed.size}"
  IO.println s!"STAR9FID subject-auto-allowed {sAuto}"
  IO.println s!"STAR9FID subject-allowed {sAllowed}"
  -- the walk's findings; counted as problems unless the mock relaxes exactly this check
  let mut walkFindings : Array String := #[]
  if sForb.size > 0 then
    IO.println s!"STAR9FID subject-forbidden-reached {sForb}"
    walkFindings := walkFindings.push s!"the union walk reaches forbidden subject constants {sForb.map (·.1)}"
    for n in thms do
      match closureOrdered env #[n] with
      | .ok (_, o) =>
        let h := (← liftTermElabM <| subjectReached env subj o).1
        if h.size > 0 then
          IO.println s!"STAR9FID REACHES-SUBJECT-FORBIDDEN {n} -> {h}"
          walkFindings := walkFindings.push s!"{n} reaches forbidden subject constants {h.map (·.1)}"
      | .error e => problems := problems.push s!"walk of {n} failed: {e}"
  if cfg.mockRelaxWalk then
    IO.println s!"STAR9FID MOCK(walk relaxed): {walkFindings.size} walk findings printed, not counted"
  else
    problems := problems ++ walkFindings
  -- the closed link, by the shape of each value; counted as problems unless the mock relaxes it
  let mut linked : Nat := 0
  let mut linkSkipped : Nat := 0
  let mut shapeFindings : Array String := #[]
  for (n, s) in pairs do
    let c := cfg.closedOf s
    if c == .anonymous then linkSkipped := linkSkipped + 1
    else match env.find? c with
      | some (.thmInfo _) =>
        match shapeProblem env n c with
        | none => linked := linked + 1
        | some p =>
          IO.println s!"STAR9FID SHAPE-WRONG {n}: {p}"
          shapeFindings := shapeFindings.push s!"{n} does not have the link's shape through {c}: {p}"
      | _ => problems := problems.push s!"closed link of {n}: no theorem {c}"
  IO.println s!"STAR9FID closed-link linked={linked} skipped={linkSkipped} of {pairs.size}"
  IO.println s!"STAR9FID closed-link rule: each value is, under its lambdas, Star9Fidelity.link applied to S, Rho.ofLists of the inner variables (each once, within each list in binder order), the closed theorem of the same name, and rfl"
  if cfg.mockRelaxShape then
    IO.println s!"STAR9FID MOCK(shape relaxed): {shapeFindings.size} shape findings printed, not counted"
  else
    problems := problems ++ shapeFindings
  -- control for the closed link: reachable but not of the shape
  match cfg.shapeControl with
  | none => IO.println "STAR9FID control dead-have skipped (none given)"
  | some (b, s) =>
    let c := cfg.closedOf s
    let reach := match linkHolds env b c with
      | .ok r => if r then "reachable" else "NOT reachable"
      | .error e => s!"NO READING ({e})"
    let stmtOk := (statementProblem env b s).isNone
    match shapeProblem env b c with
    | some p =>
      IO.println s!"STAR9FID control dead-have {b}: gate (1) {if stmtOk then "passes it" else "rejects it"}; {c} {reach} from its value; the shape check: {p} {if reach == "reachable" then "caught pass" else "FAIL (the control must reach the closed theorem)"}"
      if reach != "reachable" then problems := problems.push s!"control: the dead-have restatement {b} does not reach {c}"
    | none =>
      IO.println s!"STAR9FID control dead-have {b}: the shape check passes it NOT caught FAIL"
      problems := problems.push s!"control: the dead-have restatement {b} was not caught"
  -- controls for each comparison of the shape check: changed values of
  -- real restatements, and declared restatements that gate (1) passes
  if cfg.shapeMutationControls then
    let (ls, ps) := runShapeMutations env
    for l in ls do IO.println l
    problems := problems ++ ps
  else
    IO.println "STAR9FID control shape-mutations skipped (not asked)"
  if cfg.shapeDeclared.size > 0 then
    let mut dcaught : Nat := 0
    for (b, s, tag) in cfg.shapeDeclared do
      let stmtOk := (statementProblem env b s).isNone
      match shapeProblem env b (cfg.closedOf s) with
      | some p =>
        let ok := stmtOk && taggedWith p tag
        if ok then dcaught := dcaught + 1
        IO.println s!"STAR9FID control shape-declared {b}: gate (1) {if stmtOk then "passes it" else "rejects it"}; the shape check: {p} {if ok then s!"caught by [{tag}] pass" else s!"FAIL (want gate (1) to pass it and the comparison [{tag}] to catch it)"}"
        if !ok then problems := problems.push s!"control: the declared restatement {b} was not caught by [{tag}] (or gate (1) rejects it)"
      | none =>
        IO.println s!"STAR9FID control shape-declared {b}: the shape check passes it NOT caught FAIL"
        problems := problems.push s!"control: the declared restatement {b} was not caught"
    IO.println s!"STAR9FID control shape-declared caught={dcaught} of {cfg.shapeDeclared.size} {if dcaught == cfg.shapeDeclared.size then "pass" else "FAIL"}"
  else
    IO.println "STAR9FID control shape-declared skipped (none given)"
  -- controls for (2)
  match closureOrdered env #[`PM.F9.f9_2] with
  | .ok (_, o) =>
    let h := (← liftTermElabM <| subjectReached env subj o).1
    let ok := h.any (fun p => p.1 == `PM.F9.f9_2)
    IO.println s!"STAR9FID control walk-of-PM.F9.f9_2 forbidden-reached={h.size} {if ok then "caught pass" else "NOT caught FAIL"}"
    if !ok then problems := problems.push "control: the walk of PM.F9.f9_2 was not caught"
  | .error e => problems := problems.push s!"control walk failed: {e}"
  match cfg.badControl with
  | none => IO.println "STAR9FID control bad-restatement skipped (none given)"
  | some b =>
    match closureOrdered env #[b] with
    | .ok (_, o) =>
      let h := (← liftTermElabM <| subjectReached env subj o).1
      let ok := h.any (fun p => p.1 == `PM.F9.f9_2)
      let stmtOk := (statementProblem env b `PM.F9.f9_2).isNone
      IO.println s!"STAR9FID control bad-restatement {b}: gate (1) {if stmtOk then "passes it" else "rejects it"}; the walk reaches {h.map (·.1)} {if ok then "caught pass" else "NOT caught FAIL"}"
      if !ok then problems := problems.push s!"control: the bad restatement {b} was not caught"
    | .error e => problems := problems.push s!"control walk of {b} failed: {e}"
  for p in problems do IO.println s!"STAR9FID PROBLEM {p}"
  if problems.size == 0 && cfg.mockRelaxShape then
    IO.println s!"STAR9FID MOCK(shape relaxed) VERDICT pass restated={thms.size} statements-same={same} subject-forbidden-reached={sForb.size} closed-linked={linked} shape-findings={shapeFindings.size} entries={entriesLine}"
  else if problems.size == 0 && cfg.mockRelaxWalk then
    IO.println s!"STAR9FID MOCK(walk relaxed) VERDICT pass restated={thms.size} statements-same={same} subject-forbidden-reached={sForb.size} closed-linked={linked} entries={entriesLine}"
  else if problems.size == 0 then
    IO.println s!"STAR9FID VERDICT pass restated={thms.size} statements-same={same} subject-forbidden-reached=0 closed-linked={linked} entries={entriesLine}"
  else
    throwError "STAR9FID VERDICT FAIL: {problems.size} problems; the first: {problems[0]!}"

end Star9Fidelity.Gate
