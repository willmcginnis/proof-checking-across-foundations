/-
SPDX-License-Identifier: Apache-2.0
Part of zf-stages 0.1.0. Test tooling, untrusted: nothing here is a premise of any theorem. New, except that `FromConLeche.piSet_mem_univ` states a weaker form of con-leche's law, adapted from con-leche's whitepaper/Fragment at 4d39834 (Apache-2.0, a copy in zf-stages/LICENSE-con-leche), modified.
The definition gate, version 0.1.0. The idea (compare
elaborated terms, map names by swapping the namespace, compare matchers by value) is that of
bounded-fragment/BoundedFragmentTests/PatchGate.lean; this one is smaller and stricter: no binder is ever deleted from a
definition.
-/
import Lean
import Fragment.Main
import ZfStages.Main

/-!
# The definition gate

`model_exists` says "there is a model", and what a model is is said by definitions. This program, run when the file is
built, checks that those definitions are con-leche's, in the vendored `Fragment.*`, up to the namespace
(`ZfStages.X` for `Fragment.X`) and the class they are stated over.

1. **Definitions.** Starting from the pairs `Fragment.X` / `ZfStages.X` for the names in `roots`, it compares type and value
   as terms, and every pair of constants the two terms name at the same place is compared in turn, until nothing new is
   met. A constant that is not of this package must be the very same constant on both sides. Two constants of the two
   packages must have corresponding names, or both be auxiliaries Lean made (matchers and the like, whose names follow the
   declaration they were first made for), and then they are compared too. Ignored: binder names and annotations, metadata,
   and proofs (a subterm headed by a theorem). A chain of parent projections
   (`UnivLib.toSetLib (IndLib.toUnivLib i)` against `IndLib.toSetLib i`) is read as the instance `i`: what the classes
   contain is judged by the table below, never here.
2. **The statement of `model_exists`.** It must be con-leche's with exactly one added hypothesis, literally
   `∀ d ∈ ds, DeclShape d`.
3. **The closure.** Independently of 1, the constants of this package that the statements reach are collected from the
   target side alone. Every one that is not a theorem must have been compared; those reached only through the added
   hypothesis have no counterpart and must be exactly the names of `newDefs`.
4. **The classes.** Every class of this package the closure reaches, with its parents, is compared with con-leche's
   `SetLib`, `UnivLib`, `IndLib` field by field, and the kinds must be those of `expectedFields`:
   `operation` (data of the same type), `same law`, `stage premise` (the same law once hypotheses of the exact form
   `∃ n, ∀ x, x ∈ A → F x ∈ univ n` are removed), `weaker law` (equal to the statement of a theorem of `FromConLeche`
   below, which proves it from con-leche's class), `new law` (equal to a statement of `NewLaw` below), `dropped`.

What it does not check: proofs; that the new laws are true in the intended structure (the package `link/` builds an instance); con-leche's
own definitions (this project's unpublished build script checks the digests of the vendored copy); attributes and docstrings.
-/

namespace ZfStagesTests.DefinitionGate

/-! ## Laws of the stage interface that con-leche's class proves

Stated in con-leche's vocabulary and proved from con-leche's class alone, so each is no stronger than what con-leche
assumes. The gate compares the class fields of the same name with these statements. -/

namespace FromConLeche
open Fragment.SetLib

universe u
variable {V : Type u} [Fragment.SetLib V]

theorem mem_univ_of_sub {n : Nat} {A B : V} (hA : Mem A (univ n)) (h : ∀ z, Mem z B → Mem z A) : Mem B (univ n) := by
  have e : sep A (fun z => Mem z B) = B := ext fun z => mem_sep.trans ⟨fun hz => hz.2, fun hz => ⟨h z hz, hz⟩⟩
  rw [← e]
  exact sep_mem_univ hA

theorem piSet_mem_univ {n : Nat} {A C : V} {B : V → V} (hn : n ≠ 0) (hA : Mem A (univ n)) (hC : Mem C (univ n))
    (h : ∀ x, Mem x A → ∀ y, Mem y (B x) → Mem y C) : Mem (piSet A B) (univ n) :=
  Fragment.SetLib.piSet_mem_univ hn hA fun x hx => mem_univ_of_sub hC (h x hx)

end FromConLeche

/-! ## Laws that are new

Not laws of con-leche's classes, and not derived from them here. Written out a second time, so that a change of one in
`Stages.lean` is seen. -/

namespace NewLaw
open ZfStages.SetLib ZfStages.IndLib

universe u

def exists_univ (V : Type u) [ZfStages.SetLib V] : Prop := ∀ x : V, ∃ n, Mem x (univ n)

def app_mem_univ (V : Type u) [ZfStages.SetLib V] : Prop :=
  ∀ {n : Nat} {f a : V}, n ≠ 0 → Mem f (univ n) → Mem (app f a) (univ n)

def hull (V : Type u) [ZfStages.IndLib V] : Prop :=
  ∀ {n : Nat} (Xs : List V), n ≠ 0 → (∀ X ∈ Xs, Mem X (univ n)) →
    ∃ Y, Mem Y (univ n) ∧ (∀ X ∈ Xs, ∀ z, Mem z X → Mem z Y) ∧
      (∀ xs : List V, (∀ x ∈ xs, Mem x Y) → Mem (tuple xs) Y) ∧ (∀ i x, Mem x Y → Mem (tag i x) Y)

end NewLaw

/-- The one hypothesis `model_exists` adds, as a function of the list. -/
def shapeHyp (ds : List Fragment.Decl) : Prop := ∀ d ∈ ds, ZfStages.DeclShape d

open Lean Meta

/-! ## What is expected -/

/-- The statement-bearing definitions compared, whether or not `IsModel` reaches them. -/
def roots : List String :=
  ["IsModel", "ModelOf", "RuleHolds", "interp", "SetLib.truthVal", "SetLib.piProp", "SetLib.piR", "SetLib.lamR", "SetLib.piV",
   "SetLib.lamV", "SetLib.Strict", "SetLib.IsTy", "SetLib.typeU", "SetLib.AppliesTo", "WellDenoted", "Sat", "base", "TeleFitV",
   "conclV", "appList"]

/-- The definitions behind the added hypothesis, the only ones with no counterpart in con-leche. -/
def newDefs : List String :=
  ["DeclShape", "CIShape", "KindShape", "BlockShape", "CtxTyp", "CtorTyp", "FieldTyp", "FieldsShape", "FieldShape", "Typ",
   "Val", "Shape"]

inductive Kind where
  | operation | sameLaw | stagePremise | weakerLaw | newLaw | dropped
  deriving BEq, Inhabited

def Kind.str : Kind → String
  | .operation => "operation" | .sameLaw => "same law" | .stagePremise => "stage premise"
  | .weakerLaw => "weaker law" | .newLaw => "new law" | .dropped => "dropped"

/-- Every field of either side, con-leche's class for it (or `-`), ours (or `-`), and its kind. -/
def expectedFields : List (String × String × String × Kind) :=
  [("Mem", "SetLib", "SetLib", .operation), ("ext", "SetLib", "SetLib", .sameLaw),
   ("sep", "SetLib", "SetLib", .operation), ("mem_sep", "SetLib", "SetLib", .sameLaw),
   ("pt", "SetLib", "SetLib", .operation), ("one", "SetLib", "SetLib", .operation),
   ("mem_one", "SetLib", "SetLib", .sameLaw), ("univ", "SetLib", "SetLib", .operation),
   ("mem_univ_zero", "SetLib", "SetLib", .sameLaw), ("univ_mem_succ", "SetLib", "SetLib", .sameLaw),
   ("univ_mono", "SetLib", "SetLib", .sameLaw), ("graph", "SetLib", "SetLib", .operation),
   ("piSet", "SetLib", "SetLib", .operation), ("app", "SetLib", "SetLib", .operation),
   ("app_pt", "SetLib", "SetLib", .sameLaw), ("app_graph", "SetLib", "SetLib", .stagePremise),
   ("graph_ne_pt", "SetLib", "SetLib", .sameLaw), ("graph_congr", "SetLib", "SetLib", .sameLaw),
   ("piSet_congr", "SetLib", "SetLib", .sameLaw), ("graph_mem_piSet", "SetLib", "SetLib", .stagePremise),
   ("app_mem_piSet", "SetLib", "SetLib", .stagePremise), ("graph_app_eq", "SetLib", "SetLib", .sameLaw),
   ("graph_dom_unique", "SetLib", "SetLib", .sameLaw), ("piSet_mem_univ", "SetLib", "SetLib", .weakerLaw),
   ("sep_mem_univ", "SetLib", "-", .dropped), ("pt_not_mem_univ_zero", "SetLib", "SetLib", .sameLaw),
   ("pt_subsingleton", "SetLib", "SetLib", .sameLaw), ("graph_not_mem_pt", "SetLib", "SetLib", .sameLaw),
   ("upair", "UnivLib", "-", .dropped), ("mem_upair", "UnivLib", "-", .dropped),
   ("sUnion", "UnivLib", "-", .dropped), ("mem_sUnion", "UnivLib", "-", .dropped),
   ("power", "UnivLib", "-", .dropped), ("mem_power", "UnivLib", "-", .dropped),
   ("image", "UnivLib", "-", .dropped), ("mem_image", "UnivLib", "-", .dropped),
   ("nat", "UnivLib", "-", .dropped), ("nat_inj", "UnivLib", "-", .dropped),
   ("omega", "UnivLib", "-", .dropped), ("mem_omega", "UnivLib", "-", .dropped),
   ("univ_trans", "UnivLib", "SetLib", .sameLaw), ("upair_mem_univ", "UnivLib", "-", .dropped),
   ("sUnion_mem_univ", "UnivLib", "-", .dropped), ("power_mem_univ", "UnivLib", "-", .dropped),
   ("image_mem_univ", "UnivLib", "-", .dropped), ("omega_mem_univ", "UnivLib", "-", .dropped),
   ("tuple", "IndLib", "IndLib", .operation), ("tuple_inj", "IndLib", "IndLib", .sameLaw),
   ("tuple_mem_univ", "IndLib", "-", .dropped), ("tag", "IndLib", "IndLib", .operation),
   ("tag_inj", "IndLib", "IndLib", .sameLaw), ("tag_mem_univ", "IndLib", "-", .dropped),
   ("tag_ne_pt", "IndLib", "IndLib", .sameLaw), ("tag_not_mem_pt", "IndLib", "IndLib", .sameLaw),
   ("exists_univ", "-", "SetLib", .newLaw), ("mem_univ_of_sub", "-", "SetLib", .weakerLaw),
   ("app_mem_univ", "-", "SetLib", .newLaw), ("hull", "-", "IndLib", .newLaw)]

/-! ## The comparison -/

/-- `plants` is for the controls only: `(a, b)` makes the gate read the constant `b` wherever this package has `a`, so a file
in `MustFail/` can plant one changed definition, class or theorem. The build itself runs with no plant. -/
structure Cfg where
  plants : List (Name × Name) := []

structure St where
  queue : List (Name × Name) := []
  /-- Pairs met, with the declaration that named them. -/
  seen : Array (Name × Name) := #[]
  classes : Array (Name × Name) := #[]

abbrev GM := ReaderT Cfg (StateRefT St MetaM)

def modRoot (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some i => (env.header.moduleNames[i.toNat]?.getD .anonymous).getRoot
  | none => `thisFile

def isCore (env : Environment) (c : Name) : Bool := [`Init, `Std, `Lean].contains (modRoot env c)
def isTheirs (env : Environment) (c : Name) : Bool := modRoot env c == `Fragment
/-- Everything that is neither Lean's nor con-leche's is this package's (a planted constant included). -/
def isOurs (env : Environment) (c : Name) : Bool := !isCore env c && !isTheirs env c

def isAuxName (env : Environment) (c : Name) : Bool :=
  let u := (privateToUserName? c).getD c
  (Match.Extension.getMatcherInfo? env c).isSome || u.isInternal || u.isInternalDetail

def isThm (env : Environment) (c : Name) : Bool := env.find? c matches some (.thmInfo _)

def plantE (cfg : Cfg) (e : Expr) : Expr :=
  if cfg.plants.isEmpty then e else e.replace fun x => match x with
    | .const c ls => (cfg.plants.find? (·.1 == c)).map fun p => .const p.2 ls
    | _ => none

def plantN (cfg : Cfg) (c : Name) : Name := ((cfg.plants.find? (·.1 == c)).map (·.2)).getD c
def unplantN (cfg : Cfg) (c : Name) : Name := ((cfg.plants.find? (·.2 == c)).map (·.1)).getD c

/-- Do the names correspond: `Fragment.X` with `ZfStages.X`? -/
def namesFit (cfg : Cfg) (c d : Name) : Bool :=
  let c := (privateToUserName? c).getD c
  let d := unplantN cfg d
  let d := (privateToUserName? d).getD d
  (`Fragment).isPrefixOf c && c.replacePrefix `Fragment `ZfStages == d

/-- A parent projection of a class (`IndLib.toSetLib`): only ever part of an instance, so never compared itself. -/
def isParentProj (env : Environment) (p : Name) : Bool :=
  match env.getProjectionFnInfo? p with
  | some i => i.fromClass && (match env.find? i.ctorName with
    | some (.ctorInfo cv) => (getStructureParentInfo env cv.induct).any (·.projFn == p)
    | _ => false)
  | none => false

/-- A parent projection of a class of either package applied to an instance (`p V i`), removed (repeatedly). -/
def stripParents (env : Environment) : Nat → Expr → Expr
  | 0, e => e
  | k + 1, e =>
    match e with
    | .app (.app (.const p _) _) i =>
      if !isCore env p && isParentProj env p then stripParents env k i.consumeMData else e
    | _ => e

def clip (n : Nat) (s : String) : String :=
  let s := " ".intercalate ((s.splitOn "\n").map fun l => String.ofList (l.toList.dropWhile (· == ' ')))
  if s.length > n then String.ofList (s.toList.take n) ++ "..." else s

def sh (e : Expr) : String := clip 240 (toString e)

/-- The two constants stand at the same place: they are the same, or a pair to be compared. -/
def meet (c d : Name) : GM Unit := do
  let env ← getEnv
  let cfg ← read
  if c == d && !isOurs env d then return
  if !isTheirs env c || !(isOurs env d || isTheirs env d) then
    throwError "con-leche has the constant {c} where ours has {d}"
  unless (isOurs env d && namesFit cfg c d) || (isAuxName env c && isAuxName env d) do
    throwError "con-leche has the constant {c} where ours has {d}, which does not correspond to it"
  unless (← get).seen.contains (c, d) do
    modify fun s => { s with seen := s.seen.push (c, d), queue := (c, d) :: s.queue }

/-- Are the two terms equal, up to the correspondence? Throws at the first difference. -/
def cmp : Nat → Expr → Expr → GM Unit
  | 0, _, _ => throwError "the comparison ran out of fuel"
  | k + 1, s, t => do
    let env ← getEnv
    let s := stripParents env 8 s.consumeMData
    let t := stripParents env 8 t.consumeMData
    let proof (e : Expr) : Bool := match e.getAppFn with
      | .const c _ => isThm env c
      | _ => false
    if proof s || proof t then return
    match s, t with
    | .const c ls, .const d ls' =>
      meet c d
      unless ls == ls' do throwError "the universe levels of {c} and {d} differ: {ls} and {ls'}"
    | .app f a, .app g b => cmp k f g; cmp k a b
    | .lam _ a b _, .lam _ a' b' _ => cmp k a a'; cmp k b b'
    | .forallE _ a b _, .forallE _ a' b' _ => cmp k a a'; cmp k b b'
    | .letE _ a v b _, .letE _ a' v' b' _ => cmp k a a'; cmp k v v'; cmp k b b'
    | .proj c i a, .proj d j b =>
      meet c d
      unless i == j do throwError "projections of different fields: {i} and {j}"
      cmp k a b
    | .bvar i, .bvar j => unless i == j do throwError "variables differ: #{i} and #{j}"
    | .fvar i, .fvar j => unless i == j do throwError "free variables differ"
    | .sort u, .sort v => unless u == v do throwError "sorts differ: {u} and {v}"
    | .lit a, .lit b => unless a == b do throwError "literals differ: {sh s} and {sh t}"
    | _, _ => throwError "con-leche has {sh s} where ours has {sh t}"

def fuel : Nat := 100000

/-- Ours, with the plants and with con-leche's names for the universe parameters. -/
def oursE (sc tc : ConstantInfo) (e : Expr) : GM Expr := do
  return (plantE (← read) e).instantiateLevelParams tc.levelParams (sc.levelParams.map Level.param)

/-- One pair of declarations; the kind that was compared. -/
def comparePair (c d : Name) : GM String := do
  let env ← getEnv
  let some sc := env.find? c | throwError "{c} is not declared"
  let some tc := env.find? d | throwError "{d} is not declared"
  unless sc.levelParams.length == tc.levelParams.length do throwError "the numbers of universe parameters differ"
  if isClass env c && isClass env d then
    modify fun s => { s with classes := s.classes.push (c, d) }
    return "class (see the table)"
  match env.getProjectionFnInfo? c, env.getProjectionFnInfo? d with
  | some i, some j =>
    unless i.fromClass == j.fromClass do throwError "one is a class operation and the other is not"
    unless c.getString! == d.getString! do throwError "different fields"
    cmp fuel sc.type (← oursE sc tc tc.type)
    return if i.fromClass then "class operation" else "structure field"
  | none, none => pure ()
  | _, _ => throwError "one is a projection and the other is not"
  cmp fuel sc.type (← oursE sc tc tc.type)
  match sc, tc with
  | .defnInfo sv, .defnInfo tv => cmp fuel sv.value (← oursE sc tc tv.value); return "definition"
  | .inductInfo si, .inductInfo ti =>
    unless si.numParams == ti.numParams && si.numIndices == ti.numIndices && si.ctors.length == ti.ctors.length do
      throwError "the shapes of the inductive types differ"
    for (a, b) in si.ctors.zip ti.ctors do
      let (some ca, some cb) := (env.find? a, env.find? b) | throwError "a constructor is missing"
      unless a.getString! == b.getString! do throwError "constructors differ: {a} and {b}"
      cmp fuel ca.type (← oursE ca cb cb.type)
    return "inductive type"
  | .ctorInfo si, .ctorInfo ti => meet si.induct ti.induct; return "constructor"
  | .recInfo si, .recInfo ti => meet si.getMajorInduct ti.getMajorInduct; return "recursor"
  | _, _ => throwError "different kinds of declaration, or one the gate does not compare"

/-- Everything of this package that `e` reaches (theorems apart: their statements and proofs are not followed). -/
def closure (start : Expr) (extra : List Name) : GM (Array Name × Array Name) := do
  let env ← getEnv
  let cfg ← read
  let mut todo : List Name := extra ++ (plantE cfg start).getUsedConstants.toList
  let mut done : NameSet := {}
  let mut defs : Array Name := #[]
  let mut thms : Array Name := #[]
  for _ in List.range 100000 do
    match todo with
    | [] => return (defs, thms)
    | c :: rest =>
      todo := rest
      if done.contains c || !isOurs env c || isParentProj env c then continue
      done := done.insert c
      let some ci := env.find? c | throwError "{c} is not declared"
      if ci matches .thmInfo _ then thms := thms.push c; continue
      defs := defs.push c
      let mut used := (plantE cfg ci.type).getUsedConstants.toList
      if isClass env c then continue
      if env.isProjectionFn c then todo := used ++ todo; continue
      if let some v := ci.value? then used := used ++ (plantE cfg v).getUsedConstants.toList
      if let .inductInfo i := ci then used := used ++ i.ctors
      todo := used ++ todo
  throwError "the closure ran out of fuel"

/-! ## The class table -/

/-- Is `d` the hypothesis `∃ n, ∀ x, x ∈ A → F x ∈ univ n`, for variables `A` and `F` of the law? -/
def isStage : Expr → Bool
  | .app (.app (.const ``Exists _) (.const ``Nat _)) (.lam _ _ (.forallE _ _ (.forallE _ d₁ d₂ _) _) _) =>
    d₁.isAppOfArity ``ZfStages.SetLib.Mem 4 && d₂.isAppOfArity ``ZfStages.SetLib.Mem 4 &&
      (match d₁.getArg! 2, d₁.getArg! 3 with | .bvar 0, .bvar a => a ≥ 2 | _, _ => false) &&
      (match d₂.getArg! 2 with | .app (.bvar f) (.bvar 1) => f ≥ 3 | _ => false) &&
      (d₂.getArg! 3).isAppOfArity ``ZfStages.SetLib.univ 3 && (d₂.getArg! 3).getArg! 2 == .bvar 2
  | _ => false

/-- The law with its hypotheses of that form removed, and how many there were. -/
def dropStage : Expr → Expr × Nat
  | .forallE n d b i =>
    let (b, k) := dropStage b
    if isStage d && !b.hasLooseBVar 0 then (b.lowerLooseBVars 1 1, k + 1) else (.forallE n d b i, k)
  | e => (e, 0)

/-- The own fields of a class (not the parents). -/
def ownFields (env : Environment) (c : Name) : Array Name :=
  (getStructureFields env c).filter fun f => !(isSubobjectField? env c f).isSome

/-- Behind the two binders `{V} [self : C V]`. -/
def fieldBody : Expr → Option Expr
  | .forallE _ _ (.forallE _ _ b _) _ => some b
  | _ => none
def defBody : Expr → Option Expr
  | .lam _ _ (.lam _ _ b _) _ => some b
  | _ => none

/-- `cmp` as a test. -/
def same (s t : Expr) : GM (Option String) := do
  try cmp fuel s t; return none
  catch e => return some (← e.toMessageData.toString)

/-- The kind of our field `c.f`, with con-leche's class for it when it has one. -/
def fieldKind (theirClass : Option Name) (c f : Name) : GM (Except String (Kind × String)) := do
  let env ← getEnv
  let some tc := env.find? (c ++ f) | return .error "the field has no projection"
  let some tb := fieldBody tc.type | return .error "unexpected type of the projection"
  let law ← isProp tc.type
  let ren (sc : ConstantInfo) (e : Expr) := oursE sc tc e
  if let some k := theirClass then
    let some sc := env.find? (k ++ f) | return .error "con-leche's field has no projection"
    let some sb := fieldBody sc.type | return .error "unexpected type of con-leche's projection"
    unless (← isProp sc.type) == law do return .error "one is a law and the other an operation"
    match ← same sb (← ren sc tb) with
    | none => return .ok (if law then .sameLaw else .operation, "")
    | some why =>
      if !law then return .error s!"an operation of another type: {why}"
      let (tb', n) := dropStage tb
      if n > 0 then if (← same sb (← ren sc tb')).isNone then
        return .ok (.stagePremise, s!"{n} added hypothesis of the form ∃ n, ∀ x, x ∈ A → F x ∈ univ n")
      if let some pc := env.find? (`ZfStagesTests.DefinitionGate.FromConLeche ++ f) then
        if (← isThm env <$> pure pc.name) then if let some pb := fieldBody pc.type then
          if (← same pb (← ren pc tb)).isNone then
            return .ok (.weakerLaw, s!"proved from con-leche's class by {pc.name.replacePrefix `ZfStagesTests.DefinitionGate .anonymous}")
      return .error s!"a law of the same name that differs: {why}"
  if !law then return .error "a new operation"
  if let some pc := env.find? (`ZfStagesTests.DefinitionGate.FromConLeche ++ f) then
    if let some pb := fieldBody pc.type then
      if (← same pb (← ren pc tb)).isNone then
        return .ok (.weakerLaw, s!"no field of con-leche's, but proved from con-leche's class by {pc.name.replacePrefix `ZfStagesTests.DefinitionGate .anonymous}")
  if let some pc := env.find? (`ZfStagesTests.DefinitionGate.NewLaw ++ f) then
    if let some pb := pc.value?.bind defBody then
      -- both sides are this package's, so the comparison is syntactic
      if (stripAll env pb).eqv (stripAll env (tb.instantiateLevelParams tc.levelParams (pc.levelParams.map Level.param))) then
        return .ok (.newLaw, "as written out in NewLaw")
  return .error "a law con-leche's classes do not have and the gate does not know"
where
  stripAll (env : Environment) (e : Expr) : Expr :=
    e.replace fun x => let y := stripParents env 8 x; if y == x then none else some y

def oneLine (e : Expr) : MetaM String := do
  let f ← ppExpr e
  return clip 1200 (f.pretty 100000)

/-! ## The run -/

/-- Runs the gate; the report, and the lines that failed. -/
def gate : GM (Array String × Array String) := do
  let env ← getEnv
  let cfg ← read
  let mut out : Array String := #[]
  let mut bad : Array String := #[]
  let theirs (s : String) : Name := `Fragment ++ s.toName
  let ours (s : String) : Name := plantN cfg (`ZfStages ++ s.toName)
  for (a, b) in cfg.plants do out := out.push s!"PLANT {a} read as {b} (a control: never in the build)"
  -- 1, 2: the roots and the statement
  for r in roots do
    if env.contains (theirs r) && env.contains (ours r) then
      try meet (theirs r) (ours r) catch e => bad := bad.push s!"DEF {ours r} FAIL {← e.toMessageData.toString}"
    else bad := bad.push s!"ROOT {r} FAIL not declared on both sides"
  let mut stmt : Expr := .sort .zero
  match env.find? ``Fragment.model_exists, env.find? (ours "model_exists") with
  | some sc, some tc =>
    let tmpl := (env.find? ``shapeHyp).bind (·.value?)
    let isHyp (d : Expr) : Bool := match tmpl with
      | some (.lam _ _ b _) => (List.range 8).any fun i => (b.instantiate1 (.bvar i)).eqv d
      | _ => false
    let rec drop : Expr → Expr × Nat
      | .forallE n d b i =>
        let (b, k) := drop b
        if isHyp d && !b.hasLooseBVar 0 then (b.lowerLooseBVars 1 1, k + 1) else (.forallE n d b i, k)
      | e => (e, 0)
    let (t, n) := drop (← oursE sc tc tc.type)
    stmt := t
    out := out.push s!"STATEMENT-TEXT {tc.name} : {← oneLine tc.type}"
    if n != 1 then bad := bad.push s!"STATEMENT {tc.name} FAIL has the hypothesis ∀ d ∈ ds, DeclShape d {n} times (want once)"
    match ← same sc.type t with
    | none => if n == 1 then out := out.push s!"STATEMENT {tc.name} ok: con-leche's model_exists with the one added hypothesis ∀ d ∈ ds, DeclShape d"
    | some why => bad := bad.push s!"STATEMENT {tc.name} FAIL differs from con-leche's by more than the shape hypothesis: {why}"
  | _, _ => bad := bad.push "STATEMENT model_exists FAIL not declared on both sides"
  -- 1: every pair met
  let mut compared : Array Name := #[]
  let mut same' := 0
  for _ in List.range 100000 do
    match (← get).queue with
    | [] => break
    | (c, d) :: rest =>
      modify fun s => { s with queue := rest }
      compared := compared.push d
      try
        let k ← comparePair c d
        same' := same' + 1
        out := out.push s!"DEF {d} same as {c} ({k})"
      catch e => bad := bad.push s!"DEF {d} FAIL differs from {c}: {← e.toMessageData.toString}"
  unless (← get).queue.isEmpty do bad := bad.push "DEF FAIL the work list did not empty"
  if compared.size < roots.length then
    bad := bad.push s!"DEF FAIL only {compared.size} pairs compared, for {roots.length} roots"
  -- 3: the closure, from our side alone
  let (defs, thms) ← closure stmt (roots.map ours |>.filter env.contains)
  for d in defs do
    unless compared.contains d do
      bad := bad.push s!"CLOSURE {d} FAIL reached from the statements and compared with nothing of con-leche's"
  let (hdefs, hthms) ← closure (.const (ours "DeclShape") []) []
  let isNew (d : Name) : Bool := newDefs.any fun s => (`ZfStages ++ s.toName) == d
  let mut news := 0
  for d in hdefs do
    if compared.contains d then continue
    let inner := isAuxName env d && newDefs.any fun s => (`ZfStages ++ s.toName).isPrefixOf ((privateToUserName? d).getD d)
    if isNew d then
      news := news + 1
      out := out.push s!"NEW {d} (behind the shape hypothesis; listed in the design)"
    else unless inner do bad := bad.push s!"NEW {d} FAIL a definition behind the shape hypothesis that is not listed"
  for s in newDefs do
    unless hdefs.contains (`ZfStages ++ s.toName) do bad := bad.push s!"NEW {s} FAIL listed, but not behind the shape hypothesis"
  out := out.push s!"CLOSURE statements reach {defs.size} definitions and classes of this package, every one compared or reported below; the shape hypothesis {hdefs.size} ({news} listed, the rest made by Lean for them); theorems met inside terms, as proofs, not followed: {thms.size + hthms.size}"
  -- 4: the classes
  let mut mine : Array Name := #[]
  for (_, d) in (← get).classes do
    for c in (← getAllParentStructures d).reverse.push d do
      unless mine.contains c do mine := mine.push c
  let theirClasses : List Name := [``Fragment.SetLib, ``Fragment.UnivLib, ``Fragment.IndLib]
  if mine.isEmpty then bad := bad.push "CLASS FAIL no class reached"
  let mut rows : Array (String × String × String × Kind) := #[]
  let findTheirs (f : Name) : Option Name := theirClasses.find? fun k => (ownFields env k).contains f
  let short (c : Name) : String := (unplantN cfg c).getString!
  for c in mine do
    out := out.push s!"CLASS {c}: {(ownFields env c).size} own fields"
    for f in ownFields env c do
      let tc ← getConstInfo (c ++ f)
      out := out.push s!"CLASS-FIELD {c}.{f} : {← oneLine tc.type}"
      let th := findTheirs f
      let thS := (th.map (·.getString!)).getD "-"
      match ← fieldKind th c f with
      | .ok (k, note) =>
        let row := (f.getString!, thS, short c, k)
        rows := rows.push row
        let line := s!"TABLE {f} | con-leche {thS} | ours {short c} | {k.str}{if note.isEmpty then "" else " | " ++ note}"
        if expectedFields.contains row && (`ZfStages ++ (short c).toName) == c then out := out.push line
        else bad := bad.push s!"{line} | FAIL not what the design says of this field"
      | .error why => bad := bad.push s!"TABLE {f} | con-leche {thS} | ours {c} | FAIL {why}"
  for k in theirClasses do
    for f in ownFields env k do
      unless mine.any fun c => (ownFields env c).contains f do
        let row := (f.getString!, k.getString!, "-", Kind.dropped)
        rows := rows.push row
        let line := s!"TABLE {f} | con-leche {k.getString!} | ours - | dropped"
        if expectedFields.contains row then out := out.push line
        else bad := bad.push s!"{line} | FAIL not what the design says of this field"
  for r in expectedFields do
    unless rows.contains r do bad := bad.push s!"TABLE {r.1} | FAIL expected ({r.2.1}, {r.2.2.1}, {r.2.2.2.str}) and not found"
  let count (k : Kind) := (rows.filter (·.2.2.2 == k)).size
  out := out.push s!"TABLE-COUNT operation={count .operation} same-law={count .sameLaw} stage-premise={count .stagePremise} weaker-law={count .weakerLaw} new-law={count .newLaw} dropped={count .dropped} rows={rows.size} expected={expectedFields.length}"
  out := out.push s!"GATE-SUMMARY gate=0.1.0 plants={cfg.plants.length} pairs={compared.size} same={same'} failed={bad.size}"
  return (out, bad)

/-- The gate as a command: the report, then an error naming every failure. -/
def run (plants : List (Name × Name) := []) : MetaM Unit := do
  let (out, bad) ← (gate.run { plants }).run' {}
  logInfo ("\n".intercalate (out ++ bad).toList)
  unless bad.isEmpty do throwError "the definition gate failed:\n{"\n".intercalate bad.toList}"

end ZfStagesTests.DefinitionGate

run_meta ZfStagesTests.DefinitionGate.run
