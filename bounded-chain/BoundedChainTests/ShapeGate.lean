/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-chain. Test tooling, untrusted: nothing here is a premise of
any theorem. The class-shape gate of the design record (not published)
(last paragraph). `BoundedChainTests/ClassShape.lean` runs it on the three classes and
`BoundedChainTests/ClassShapeControl.lean` on its negative controls; the build script
this project's unpublished build script runs both with `lake env lean` and reads what they
print. The reading of `Classes.lean` against upstream is the guarantee; this gate is a
mechanical second look.
-/
import Lean
import BoundedChain.Classes
import Fragment.IndLib

/-!
# The class-shape gate

For each pair (upstream class, our class), e.g. (`Fragment.SetLib`, `BoundedChain.SetLibB`):

1. **Structure.** Both are classes and structures; ours has exactly one class parameter more,
   first, of type `Nat` (the bound `N`); our class's type, with `N` instantiated, is upstream's;
   the parent structures (subobject fields `toSetLibB`, `toUnivLibB`) correspond, position by
   position, under the class map below.
2. **Fields.** The own fields (not the subobject ones), read with `getStructureFields` in
   declaration order, have the same names in the same order.
3. **Types.** For each field, the type of its projection function is taken from the environment
   (a closed term: it has no metavariables, so there is nothing for `instantiateMVars` to do).
   Ours is put in upstream's vocabulary:
   * universe level parameters: ours are replaced by upstream's, position by position (both
     classes have one, `u`), so the comparison does not depend on the names chosen;
   * ours starts with a binder `N : Nat`: it must be of type `Nat` (its binder kind is Lean's
     choice, which differs between data and law fields, so it is reported, not compared: upstream
     has no such binder); its body is instantiated with a fixed free variable `N*`;
   * every application `@C N*` of one of our constants `C` to `N*` (the three classes, their
     projection functions, the parent projections) is replaced by upstream's constant of the same
     place (`@BoundedChain.SetLibB.Mem N* V s` becomes `@Fragment.SetLib.Mem V s`); a constant of
     ours that is not applied to `N*` is left as it is, so the comparison then fails; primitive
     projections (`Expr.proj`) of our structures are renamed the same way;
   * the class-parameter binders (`{V : Type u} [self : …]`) are peeled from both types at once,
     their binder types compared and their binder kinds required equal, and both bodies are
     instantiated with the same free variables `V*`, `self*`.
   The two bodies are then compared structurally (`cmpE`): binder names are ignored (an arrow's
   binder name carries its module's hygiene scope), binder kinds are compared, metadata is
   skipped, constants, levels, literals and free variables must be equal.
   * equal: **UNCHANGED**;
   * else every bound premise on our body's forall spine is deleted: a non-dependent binder
     whose type is `@LE.le Nat instLENat _ N*` or `@LT.lt Nat instLTNat _ N*`; if at least one
     was deleted and the bodies are then equal: **BOUNDED**;
   * else **FAILED**, with the first difference found.
4. **Against the design's list.** A BOUNDED field must be one of the twelve listed laws, with
   exactly one bound premise, and that premise must be the one the design places (`designBounded`): the
   relation `<` for `univ_mem_succ` and `≤` for the other eleven, and the left-hand side the
   field's index variable, the binder upstream calls `n` (for `univ_mono` the larger index `n`, not
   `m`). The left-hand side is read as a position: the bound variable's position among the binders
   kept once the premises are deleted, which (the bodies being then equal) is upstream's binder at
   that position, so its name is upstream's, not ours; a left-hand side that is not a bound variable
   (`n + 1`) is no binder and fails. An UNCHANGED field must not be one of the twelve; otherwise
   FAILED. (The relation and the left-hand side are checked since build script 0.2.1,
   added after an earlier review; up to 0.2.0 any `_ ≤ N` or `_ < N` premise was accepted.)
   The premise's **position** is checked too (since build script 0.2.2,
   the number of binders kept before it on the spine must be upstream's leading
   variable binders (`leadingVars`: the binders its body uses, such as `{n : Nat} {A x : V}`) plus
   `after` of upstream's hypotheses (`BoundSpec.after`): 0 for `univ_mem_succ` and `sep_mem_univ`
   (first, before every hypothesis), 1 for the other ten (right after upstream's first hypothesis,
   `n ≠ 0`, and for `univ_mono` `m ≤ n`, as the design's tables place it). Position does
   not change a law's strength; it is checked so that the classes are the design's, argument for
   argument. Its control is control D in `ClassShapeControl.lean`.
   The premise's **binder kind** is checked too (since build script 0.2.3, the
   a later review): it must be explicit (`BinderInfo.default`), as the design
   says (a user supplies it as an argument); the premise is deleted before the comparison, so up
   to 0.2.2 an implicit, strict-implicit or instance-implicit `n < N` read BOUNDED. Its control is
   control E in `ClassShapeControl.lean`.

Each field prints `<prefix>SHAPE <Class>.<field> UNCHANGED|BOUNDED|FAILED <detail>`; each pair
prints `<prefix>SHAPE-STRUCT <Class> ok|FAILED <detail>`; then
`<prefix>SHAPE-STRUCTURE classes=<k> failed=<k>` and
`<prefix>SHAPE-SUMMARY fields=<n> unchanged=<n> bounded=<n> failed=<n>`.

What this does not check: docstrings, attributes, default values, and anything about how the
classes are used; which hypothesis upstream's first one is (the position is a count of binders,
so for the ten laws placed after it, that it is `n ≠ 0`, or `m ≤ n` for `univ_mono`, is a reading
of upstream's statements, which the shape gate compares unchanged). The recursion of `cmpE`, `renameE` and `delBounds` is bounded by a fuel of
10000 nested levels; `cmpE` reports running out as a difference, and the other two would leave
a term unrenamed or a premise in place, which the comparison then reports as a difference too.
-/

namespace BoundedChainTests.ShapeGate

open Lean Meta

/-- One class pair: upstream's class, ours, and the label printed for our fields. -/
structure ClassPair where
  up : Name
  ours : Name
  label : String

/-- The three pairs, parents first. -/
def realPairs : List ClassPair :=
  [⟨``Fragment.SetLib, ``BoundedChain.SetLibB, "SetLibB"⟩,
   ⟨``Fragment.UnivLib, ``BoundedChain.UnivLibB, "UnivLibB"⟩,
   ⟨``Fragment.IndLib, ``BoundedChain.IndLibB, "IndLibB"⟩]

/-- One bounded law of the design: `<our class>.<field>`, the relation of its one bound premise
(`<` or `≤`), upstream's name of the binder that premise bounds (the field's index variable), and
`after`: how many of upstream's hypotheses (the binders after the leading variables) come before
the premise (0: first, before every hypothesis; 1: right after upstream's first hypothesis, which
is `n ≠ 0` for nine of the laws and `m ≤ n` for `univ_mono`). -/
structure BoundSpec where
  key : String
  rel : String
  var : Name
  after : Nat

/-- the design's twelve bounded laws with the premise each carries: `n < N` for
`univ_mem_succ`, `n ≤ N` for the other eleven (for `univ_mono` the larger index, `n`, not `m`),
placed first (`univ_mem_succ`, `sep_mem_univ`) or right after upstream's first hypothesis (`n ≠ 0`;
for `univ_mono`, `m ≤ n`, as the design's tables have it). -/
def designBounded : List BoundSpec :=
  [⟨"SetLibB.univ_mem_succ", "<", `n, 0⟩, ⟨"SetLibB.univ_mono", "≤", `n, 1⟩,
   ⟨"SetLibB.piSet_mem_univ", "≤", `n, 1⟩, ⟨"SetLibB.sep_mem_univ", "≤", `n, 0⟩,
   ⟨"UnivLibB.univ_trans", "≤", `n, 1⟩, ⟨"UnivLibB.upair_mem_univ", "≤", `n, 1⟩,
   ⟨"UnivLibB.sUnion_mem_univ", "≤", `n, 1⟩, ⟨"UnivLibB.power_mem_univ", "≤", `n, 1⟩,
   ⟨"UnivLibB.image_mem_univ", "≤", `n, 1⟩, ⟨"UnivLibB.omega_mem_univ", "≤", `n, 1⟩,
   ⟨"IndLibB.tuple_mem_univ", "≤", `n, 1⟩, ⟨"IndLibB.tag_mem_univ", "≤", `n, 1⟩]

/-- The fuel: nested levels of a term the walks below may descend. -/
def fuel0 : Nat := 10000

/-- At most 300 characters, newlines made spaces. -/
def clip (s : String) : String :=
  let cs := s.toList
  let body := (cs.take 300).foldl (fun acc c => acc.push (if c == '\n' then ' ' else c)) ""
  if cs.length > 300 then body ++ "..." else body

def biStr : BinderInfo → String
  | .default => "explicit"
  | .implicit => "implicit"
  | .strictImplicit => "strict-implicit"
  | .instImplicit => "instance-implicit"

/-- A free variable that is never put in a local context: the terms below are only compared,
never type-checked. -/
def fvarNamed (s : String) : Expr := .fvar ⟨Name.mkSimple s⟩

/-- The bound `N*`. -/
def nStar : Expr := fvarNamed "shape_gate_N"

/-- `none` when `a` and `b` are the same term up to binder names (binder kinds compared,
metadata skipped); else the first difference found. -/
def cmpE : Nat → Expr → Expr → Option String
  | 0, _, _ => some "the comparison ran out of fuel"
  | k + 1, a, b =>
    match a, b with
    | .mdata _ a', _ => cmpE k a' b
    | _, .mdata _ b' => cmpE k a b'
    | .app f x, .app g y =>
      match cmpE k f g with
      | some d => some d
      | none => cmpE k x y
    | .forallE _ t c bi, .forallE _ t' c' bi' =>
      if bi != bi' then
        some s!"binder kinds differ ({biStr bi} vs {biStr bi'}) at a binder of type {clip (toString t)}"
      else
        match cmpE k t t' with
        | some d => some d
        | none => cmpE k c c'
    | .lam _ t c bi, .lam _ t' c' bi' =>
      if bi != bi' then
        some s!"lambda binder kinds differ ({biStr bi} vs {biStr bi'})"
      else
        match cmpE k t t' with
        | some d => some d
        | none => cmpE k c c'
    | .proj s i x, .proj s' i' y =>
      if s != s' || i != i' then some s!"projections differ: {s}.{i} vs {s'}.{i'}"
      else cmpE k x y
    | _, _ => if a == b then none else some s!"upstream {clip (toString a)} vs ours {clip (toString b)}"

/-- Ours in upstream's vocabulary: `@C N*` becomes `@m(C)` for every `C` the map `m` names;
primitive projections of a mapped structure get the mapped structure. -/
def renameE (m : List (Name × Name)) : Nat → Expr → Expr
  | 0, e => e
  | k + 1, e =>
    match e with
    | .app (.const c ls) a =>
      match m.lookup c with
      | some u => if a == nStar then .const u ls else .app (.const c ls) (renameE m k a)
      | none => .app (.const c ls) (renameE m k a)
    | .app f a => .app (renameE m k f) (renameE m k a)
    | .forallE n t b bi => .forallE n (renameE m k t) (renameE m k b) bi
    | .lam n t b bi => .lam n (renameE m k t) (renameE m k b) bi
    | .mdata d x => .mdata d (renameE m k x)
    | .proj s i x => .proj ((m.lookup s).getD s) i (renameE m k x)
    | e => e

/-- When `t` is `_ ≤ N*` or `_ < N*` on `Nat`: its relation (`"≤"` or `"<"`) and its left-hand
side. -/
def boundPremise? (t : Expr) : Option (String × Expr) :=
  let t := t.consumeMData
  if t.isAppOfArity ``LE.le 4 && t.getArg! 0 == mkConst ``Nat &&
      t.getArg! 1 == mkConst ``instLENat && t.getArg! 3 == nStar then
    some ("≤", t.getArg! 2)
  else if t.isAppOfArity ``LT.lt 4 && t.getArg! 0 == mkConst ``Nat &&
      t.getArg! 1 == mkConst ``instLTNat && t.getArg! 3 == nStar then
    some ("<", t.getArg! 2)
  else none

/-- A deleted bound premise: its relation; its left-hand side as the position (from 0) of a binder
of the spine that is left once the bound premises are deleted, when it is such a binder (a bound
variable), else `none`; and its left-hand side printed. -/
structure DeletedBound where
  rel : String
  lhsBinder : Option Nat
  lhs : String
  /-- the premise's position: the number of binders kept (not deleted) before it on the spine -/
  pos : Nat
  /-- the premise's binder kind (since build script 0.2.3) -/
  bi : BinderInfo

/-- Delete the bound premises on the forall spine of `e`, `d` the number of binders kept so far;
the premises deleted, in order. -/
def delBounds : Nat → Nat → Expr → Expr × Array DeletedBound
  | 0, _, e => (e, #[])
  | k + 1, d, .forallE n t b bi =>
    match (if b.hasLooseBVar 0 then none else boundPremise? t) with
    | some (rel, lhs) =>
      -- inside `t`, the bound variable `i` is the kept binder at position `d - 1 - i`
      let j : Option Nat := match lhs.consumeMData with
        | .bvar i => if i < d then some (d - 1 - i) else none
        | _ => none
      let (b', ds) := delBounds k d (b.lowerLooseBVars 1 1)
      (b', #[(⟨rel, j, toString lhs, d, bi⟩ : DeletedBound)] ++ ds)
    | none =>
      let (b', ds) := delBounds k (d + 1) b
      (.forallE n t b' bi, ds)
  | _ + 1, _, e => (e, #[])

/-- The number of leading binders on the forall spine of `e` that its body uses (the variables,
such as `{n : Nat} {A x : V}`), i.e. the position of the first binder its body does not use (the
first hypothesis, such as `n ≠ 0`), or the spine's length when there is none. -/
def leadingVars : Nat → Expr → Nat
  | 0, _ => 0
  | k + 1, .forallE _ _ b _ => if b.hasLooseBVar 0 then leadingVars k b + 1 else 0
  | k + 1, .mdata _ e => leadingVars k e
  | _ + 1, _ => 0

/-- The binder names of the forall spine of `e`, in order. -/
def spineNames : Nat → Expr → Array Name
  | 0, _ => #[]
  | k + 1, .forallE n _ b _ => #[n] ++ spineNames k b
  | k + 1, .mdata _ e => spineNames k e
  | _ + 1, _ => #[]

/-- Peel one leading binder per free variable in `xs` from `u` and `o` (ours, already renamed),
comparing binder types and kinds; both bodies are instantiated with the same variables. -/
def peel : List Expr → Expr → Expr → Except String (Expr × Expr)
  | [], u, o => .ok (u, o)
  | x :: rest, u, o =>
    match u, o with
    | .forallE _ t b bi, .forallE _ t' b' bi' =>
      if bi != bi' then
        .error s!"a class-parameter binder's kind differs ({biStr bi} vs {biStr bi'})"
      else
        match cmpE fuel0 t t' with
        | some d => .error s!"a class-parameter binder's type differs: {d}"
        | none => peel rest (b.instantiate1 x) (b'.instantiate1 x)
    | _, _ => .error "fewer leading binders than the class has parameters (and the instance)"

/-- The class-parameter variables `V*`, … and `self*` for a class of `np` parameters. -/
def paramVars (np : Nat) : List Expr :=
  (List.range np).map (fun i => fvarNamed s!"shape_gate_param_{i}") ++ [fvarNamed "shape_gate_self"]

/-- One deleted bound premise as the gate reads it: its relation; upstream's name of the binder its
left-hand side is (macro scopes erased), or `none` when the left-hand side is not a binder; its
left-hand side printed. -/
structure PremiseRead where
  rel : String
  var : Option Name
  lhs : String
  /-- the number of binders kept before it (`DeletedBound.pos`) -/
  pos : Nat
  /-- its binder kind (`DeletedBound.bi`) -/
  bi : BinderInfo

/-- One field's verdict: kind, bound premises deleted, detail, and (for BOUNDED) the premises and
the number of upstream's leading variable binders (`leadingVars` of upstream's type). -/
structure FieldVerdict where
  kind : String
  bounds : Nat := 0
  detail : String
  prems : Array PremiseRead := #[]
  leadVars : Nat := 0

/-- A premise as `<lhs> <rel> N`. -/
def premStr (q : PremiseRead) : String :=
  match q.var with
  | some v => s!"{v} {q.rel} N"
  | none => s!"({q.lhs}) {q.rel} N"

/-- A premise as `<lhs> <rel> N (<binder kind>) at position <pos>`. -/
def premPosStr (q : PremiseRead) : String :=
  s!"{premStr q} ({biStr q.bi}) at position {q.pos}"

def compareField (m : List (Name × Name)) (p : ClassPair) (np : Nat) (f : Name) :
    MetaM FieldVerdict := do
  let env ← getEnv
  let upN := p.up ++ f
  let ourN := p.ours ++ f
  let failed (b : Nat) (d : String) : FieldVerdict := { kind := "FAILED", bounds := b, detail := d }
  let some uci := env.find? upN | return failed 0 s!"no constant {upN}"
  let some oci := env.find? ourN | return failed 0 s!"no constant {ourN}"
  if uci.levelParams.length != oci.levelParams.length then
    return failed 0 s!"universe parameters: upstream {uci.levelParams}, ours {oci.levelParams}"
  let oT := oci.type.instantiateLevelParams oci.levelParams (uci.levelParams.map mkLevelParam)
  match oT with
  | .forallE _ nTy body nbi =>
    if nTy != mkConst ``Nat then
      return failed 0 s!"the first binder is not of type Nat: {clip (toString nTy)}"
    -- the kind of the `N` binder is Lean's choice, not the class's (measured on v4.36.0, run
    -- measured: implicit on the law fields, explicit on the data fields such as
    -- `Mem`); it is reported, not compared, since upstream has no such binder
    let nNote := if nbi == .implicit then "" else s!" (N binder: {biStr nbi})"
    let oR := renameE m fuel0 (body.instantiate1 nStar)
    match peel (paramVars np) uci.type oR with
    | .error d => return failed 0 (d ++ nNote)
    | .ok (uB, oB) =>
      match cmpE fuel0 uB oB with
      | none => return { kind := "UNCHANGED", detail := s!"the same type as {upN}{nNote}" }
      | some d0 =>
        let (oD, ds) := delBounds fuel0 0 oB
        let k := ds.size
        if k == 0 then
          return failed 0 s!"the type differs from {upN}: {d0}{nNote}"
        match cmpE fuel0 uB oD with
        | none =>
          -- the kept binders are upstream's, position by position (the bodies are equal), so a
          -- premise's left-hand side is named by upstream's binder at its position
          let upNames := spineNames fuel0 uB
          let prems := ds.map fun dB =>
            ({ rel := dB.rel, var := dB.lhsBinder.bind (fun j => upNames[j]?.map (·.eraseMacroScopes)),
               lhs := clip dB.lhs, pos := dB.pos, bi := dB.bi } : PremiseRead)
          return { kind := "BOUNDED", bounds := k, prems := prems, leadVars := leadingVars fuel0 uB,
                   detail := s!"{k} bound premise(s) ({String.intercalate ", " (prems.toList.map premPosStr)}) deleted, then the same type as {upN}{nNote}" }
        | some d1 =>
          return failed k s!"the type differs from {upN} even with {k} bound premise(s) deleted: {d1}{nNote}"
  | _ => return failed 0 "the projection's type does not start with a binder (N : Nat)"

/-- The subobject (parent) fields of `s`, with their parent structures, in order. -/
def subobjects (env : Environment) (s : Name) : Array (Name × Name) :=
  (getStructureFields env s).filterMap fun f => (isSubobjectField? env s f).map fun par => (f, par)

/-- The own fields of `s` (not the subobject ones), in order. -/
def ownFields (env : Environment) (s : Name) : Array Name :=
  (getStructureFields env s).filter fun f => (isSubobjectField? env s f).isNone

/-- The class map: ours ↦ upstream, for the classes, their own fields and their parent fields
(paired by position). -/
def classMap (env : Environment) (pairs : List ClassPair) : List (Name × Name) := Id.run do
  let mut m : List (Name × Name) := []
  for p in pairs do
    m := (p.ours, p.up) :: m
    if isStructure env p.ours && isStructure env p.up then
      for f in ownFields env p.ours do
        m := (p.ours ++ f, p.up ++ f) :: m
      for (fo, fu) in (subobjects env p.ours).zip (subobjects env p.up) do
        m := (p.ours ++ fo.1, p.up ++ fu.1) :: m
  return m

/-- What is wrong with the pair's structure (empty when nothing). -/
def structureProblems (m : List (Name × Name)) (p : ClassPair) : MetaM (Array String) := do
  let env ← getEnv
  let mut probs : Array String := #[]
  unless isStructure env p.up && isClass env p.up do
    probs := probs.push s!"{p.up} is not a class structure"
  unless isStructure env p.ours && isClass env p.ours do
    probs := probs.push s!"{p.ours} is not a class structure"
  unless probs.isEmpty do return probs
  let ui ← getConstInfoInduct p.up
  let oi ← getConstInfoInduct p.ours
  if oi.numParams != ui.numParams + 1 then
    probs := probs.push s!"class parameters: upstream {ui.numParams}, ours {oi.numParams} (want one more)"
  if oi.numIndices != 0 || ui.numIndices != 0 then
    probs := probs.push "a class has indices"
  if oi.levelParams.length != ui.levelParams.length then
    probs := probs.push s!"universe parameters: upstream {ui.levelParams}, ours {oi.levelParams}"
  else
    let oT := oi.type.instantiateLevelParams oi.levelParams (ui.levelParams.map mkLevelParam)
    match oT with
    | .forallE _ nTy body bi =>
      if nTy != mkConst ``Nat || bi != BinderInfo.default || body.hasLooseBVar 0 then
        probs := probs.push s!"our class's first parameter is not an explicit (N : Nat) unused in the class's type"
      match cmpE fuel0 ui.type body with
      | some d => probs := probs.push s!"the class's type differs: {d}"
      | none => pure ()
    | _ => probs := probs.push "our class's type has no parameter"
  let us := subobjects env p.up
  let os := subobjects env p.ours
  if us.size != os.size then
    probs := probs.push s!"parents: upstream {us.size}, ours {os.size}"
  for (fo, fu) in os.zip us do
    if m.lookup fo.2 != some fu.2 then
      probs := probs.push s!"parent field {fo.1} extends {fo.2}, which does not map to {fu.2} (upstream's {fu.1})"
  return probs

/-- The tally of one run. -/
structure Tally where
  fields : Nat := 0
  unchanged : Nat := 0
  bounded : Nat := 0
  failed : Nat := 0
  classes : Nat := 0
  classFailed : Nat := 0

/-- Run the gate on `pairs`, printing one line per class and per field (each line starting with
`pre`) and the two summaries; `expectedBounded` is the design's list, with each law's premise. -/
def runGate (pre : String) (pairs : List ClassPair) (expectedBounded : List BoundSpec) :
    MetaM Tally := do
  let env ← getEnv
  let m := classMap env pairs
  let mut t : Tally := {}
  for p in pairs do
    t := { t with classes := t.classes + 1 }
    let probs ← structureProblems m p
    if probs.isEmpty then
      IO.println s!"{pre}SHAPE-STRUCT {p.label} ok vs {p.up}: one more class parameter (N : Nat), first; parents correspond"
    else
      t := { t with classFailed := t.classFailed + 1 }
      IO.println s!"{pre}SHAPE-STRUCT {p.label} FAILED vs {p.up}: {String.intercalate "; " probs.toList}"
    if !(isStructure env p.up && isStructure env p.ours) then continue
    let np := (← getConstInfoInduct p.up).numParams
    let us := ownFields env p.up
    let os := ownFields env p.ours
    for i in [0:max us.size os.size] do
      t := { t with fields := t.fields + 1 }
      let mut key := "?"
      let mut v : FieldVerdict := { kind := "FAILED", detail := "no field (gate defect)" }
      match us[i]?, os[i]? with
      | some fu, some fo =>
        key := s!"{p.label}.{fo}"
        if fu != fo then
          v := { kind := "FAILED", detail := s!"field {i + 1}: upstream {fu}, ours {fo} (names differ)" }
        else
          v ← compareField m p np fo
      | some fu, none =>
        key := s!"{p.label}.{fu}"
        v := { kind := "FAILED", detail := s!"field {i + 1}: upstream {fu}, ours has none" }
      | none, some fo =>
        key := s!"{p.label}.{fo}"
        v := { kind := "FAILED", detail := s!"field {i + 1}: ours {fo}, upstream has none" }
      | none, none => pure ()
      let spec? := expectedBounded.find? (·.key == key)
      let listed := spec?.isSome
      let w : FieldVerdict :=
        if v.kind == "BOUNDED" && !listed then
          { v with kind := "FAILED", detail := s!"bounded, but DESIGN.md § 1 lists it as unchanged ({v.detail})" }
        else if v.kind == "BOUNDED" && v.bounds != 1 then
          { v with kind := "FAILED", detail := s!"{v.bounds} bound premises, DESIGN.md § 1 places one ({v.detail})" }
        else if v.kind == "UNCHANGED" && listed then
          { v with kind := "FAILED", detail := s!"unchanged, but DESIGN.md § 1 lists it as bounded ({v.detail})" }
        else if v.kind == "BOUNDED" then
          match spec?, v.prems[0]? with
          | some sp, some q =>
            if q.rel == sp.rel && q.var == some sp.var then
              -- the binder kind (since build script 0.2.3):
              -- the premise is deleted before the comparison, so its kind is checked here
              if q.bi != BinderInfo.default then
                { v with kind := "FAILED",
                         detail := s!"the bound premise {premStr q} is the one DESIGN.md § 1 places, but its BINDER is {biStr q.bi}, where § 1 makes it explicit, so a user supplies it as an argument ({v.detail})" }
              -- the position (since build script 0.2.2)
              else if q.pos == v.leadVars + sp.after then v
              else
                { v with kind := "FAILED",
                         detail := s!"the bound premise {premStr q} is the one DESIGN.md § 1 places, but at POSITION {q.pos} (binders kept before it), where § 1 places it at {v.leadVars + sp.after} (upstream's {v.leadVars} leading variable binder(s), then {sp.after} of upstream's hypotheses) ({v.detail})" }
            else
              { v with kind := "FAILED",
                       detail := s!"the bound premise is {premStr q}, DESIGN.md § 1 places {sp.var} {sp.rel} N ({v.detail})" }
          | _, _ => { v with kind := "FAILED", detail := s!"no premise read for a bounded field (gate defect) ({v.detail})" }
        else v
      if w.kind == "UNCHANGED" then t := { t with unchanged := t.unchanged + 1 }
      else if w.kind == "BOUNDED" then t := { t with bounded := t.bounded + 1 }
      else t := { t with failed := t.failed + 1 }
      IO.println s!"{pre}SHAPE {key} {w.kind} {w.detail}"
  IO.println s!"{pre}SHAPE-STRUCTURE classes={t.classes} failed={t.classFailed}"
  IO.println s!"{pre}SHAPE-SUMMARY fields={t.fields} unchanged={t.unchanged} bounded={t.bounded} failed={t.failed}"
  return t

end BoundedChainTests.ShapeGate
