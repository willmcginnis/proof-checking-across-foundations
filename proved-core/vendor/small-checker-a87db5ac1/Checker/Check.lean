/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the small checker: the trusted core.
-/
import Checker.Translate
import Checker.Typing

/-!
# Checking declarations

A definition is checked by the fragment's `DefOk`, a theorem by its
`ThmOk` (`Decl.lean`); what is stored is what the fragment stores
(`Decl.apply` in `Modular.lean`): a definition with its value
(`ConstKind.defn`), a theorem as its statement (`ConstKind.assumed`).

**Inductive blocks are not checked yet.** Their type formers,
constructors and recursors are stored as assumptions of the types the
file gives them: the fragment's holes (`Decl.hole`, `Modular.lean`),
which pass no check (`Decl.Ok` of a hole is `False`). So a file with an
inductive block is never accepted here, whatever its other declarations
do; their verdicts hold relative to those assumptions. A recursor
assumed this way never fires (ι is not implemented), and a comparison that
meets one applied to all its arguments declines.

What the inductive-block check must not take from this one: the block records' own fields
(`numNested`, `isReflexive`, `numIndices`, the constructor list's
length) are the file's claims, which Lean never checks. The front door
declines on `numNested` and `isReflexive` (`Filter.lean`), and the core
reads the constructor list in two places: to decline more often
(structure η), and in `judgeProj`, which rejects a projection out of a
type whose list does not have exactly one constructor. That check must
derive nestedness, reflexivity, the indices and the fields from the
constructors' types themselves.

A declaration whose check is declined is stored too, so that later
declarations can name it: a definition as an assumption of its type,
never unfolded (`Role.declined`; a comparison that needs its δ
declines), a theorem as its statement, as an accepted one is. The first
rejected declaration ends the run.
-/

namespace Checker.Check

open Fragment
open Checker.Core
open Checker.Reduce
open Checker.Typing


/-- The bound on the depth of a derivation. -/
def fuel : Nat := 4000

/-- **`DefOk`** (`Decl.lean`), and with `isThm` **`ThmOk`**: the name
is fresh; both terms use only the declared universe parameters; the
type's type reduces to a sort (for a theorem, `Prop`); the value's
inferred type is definitionally the type. That the parameters are
distinct is not a premise of the fragment's checks; Lean's kernel
requires it, and it is kept as a guard. -/
def checkDefOk (env : CEnv) (c : Translate.FConst) (v : Expr) (isThm : Bool) : CM Unit := do
  if (env.find? c.name).isSome then reject s!"{c.name} is declared twice"
  unless distinct c.lparams do reject "a universe parameter is named twice"
  unless ← lparamsIn c.lparams c.type do reject "the type uses an undeclared universe parameter"
  unless ← lparamsIn c.lparams v do reject "the value uses an undeclared universe parameter"
  let u ← sortOf env fuel [] c.type
  if isThm && !Checker.Level.eq u .zero then reject "a theorem's statement is not a proposition"
  let T ← infer env fuel [] v
  match ← defEq env fuel [] T c.type false with
  | .yes => pure ()
  | .no => reject "the value's type is not the declared type"
  | .unk why => decline why

inductive Verdict where
  | accepted
  | declined (why : String)
  | rejected (why : String)
  | assumed

structure Line where
  name : String
  kind : String
  verdict : Verdict

structure Report where
  lines : Array Line := #[]
  env : CEnv := {}
  rejected : Bool := false
  blocks : Nat := 0

def runCM {α : Type} (budget : Nat) (x : CM α) : Except Fail α := (Id.run (x.run.run budget)).1

/-- The block's names: fresh, and distinct (`IndSpec.Ok`'s first two
conjuncts, which a hole of the block's names would otherwise lose). -/
def blockNames (types : List Translate.FIndType) (ctors : List Translate.FCtor) (recs : List Translate.FRec) : List Name :=
  types.map (·.c.name) ++ ctors.map (·.c.name) ++ recs.map (·.c.name)

/-- Store an inductive block's constants as assumptions (until inductive blocks are checked). -/
def assumeBlock (env : CEnv) (types : List Translate.FIndType) (ctors : List Translate.FCtor) (recs : List Translate.FRec) : CEnv :=
  let env := types.foldl (fun e t =>
    e.add t.c.name ⟨t.c.lparams, t.c.type, .assumed⟩
      (.blockType (t.ctors.length == 1) t.numParams t.numIndices t.ctors)) env
  let env := ctors.foldl (fun e k =>
    e.add k.c.name ⟨k.c.lparams, k.c.type, .assumed⟩ (.blockCtor k.induct k.numParams)) env
  recs.foldl (fun e r =>
    e.add r.c.name ⟨r.c.lparams, r.c.type, .assumed⟩
      (.blockRec (r.numParams + r.numMotives + r.numMinors + r.numIndices + 1))) env

/-- Check the declarations in order, on top of `rep`'s environment, with
`budget` ticks for each declaration. Stops at the first reject. -/
def runDecls (decls : Array Translate.FDecl) (budget : Nat) (rep : Report := {}) : Report := Id.run do
  let mut rep := rep
  for d in decls do
    if rep.rejected then break
    match d with
    | .defn c v =>
      match runCM budget (checkDefOk rep.env c v false) with
      | .ok () =>
        rep := { rep with env := rep.env.add c.name ⟨c.lparams, c.type, .defn v⟩ .defn,
                          lines := rep.lines.push ⟨c.name, "definition", .accepted⟩ }
      | .error (.reject m) =>
        rep := { rep with rejected := true, lines := rep.lines.push ⟨c.name, "definition", .rejected m⟩ }
      | .error e =>
        rep := { rep with env := rep.env.add c.name ⟨c.lparams, c.type, .assumed⟩ .declined,
                          lines := rep.lines.push ⟨c.name, "definition", .declined e.msg⟩ }
    | .thm c v =>
      let stored := rep.env.add c.name ⟨c.lparams, c.type, .assumed⟩ .thm
      match runCM budget (checkDefOk rep.env c v true) with
      | .ok () => rep := { rep with env := stored, lines := rep.lines.push ⟨c.name, "theorem", .accepted⟩ }
      | .error (.reject m) =>
        rep := { rep with rejected := true, lines := rep.lines.push ⟨c.name, "theorem", .rejected m⟩ }
      | .error e => rep := { rep with env := stored, lines := rep.lines.push ⟨c.name, "theorem", .declined e.msg⟩ }
    | .induct types ctors recs =>
      let ns := blockNames types ctors recs
      match ns.find? (fun n => (rep.env.find? n).isSome), distinct ns with
      | some n, _ =>
        rep := { rep with rejected := true,
                          lines := rep.lines.push ⟨n, "block member", .rejected s!"{n} is declared twice"⟩ }
      | none, false =>
        rep := { rep with rejected := true,
                          lines := rep.lines.push ⟨ns.headD "", "block member", .rejected "an inductive block names one constant twice"⟩ }
      | none, true =>
        rep := { rep with env := assumeBlock rep.env types ctors recs, blocks := rep.blocks + 1,
                          lines := ns.foldl (fun ls n => ls.push ⟨n, "block member", .assumed⟩) rep.lines }
  return rep

/-- Count the leading syntactic Π binders of a term. -/
def piCount : Expr → Nat
  | .pi _ B => piCount B + 1
  | _ => 0

/-- The type of field `idx` of a constructor whose type is `cty`, at the
parameters `params`: `none` when the type is not a syntactic Π
telescope that long, or the field depends on an earlier one. -/
def fieldType (cty : Expr) (params : List Expr) (idx : Nat) : CM (Option Expr) := do
  let mut t := cty
  for a in params do
    match t with
    | .pi _ B => t ← inst B a
    | _ => return none
  for _ in [0:idx] do
    match t with
    | .pi _ B =>
      if ← usesVar 0 B then return none
      t ← inst B (.sort .zero)
    | _ => return none
  match t with
  | .pi A _ => return some A
  | _ => return none

/-- **Lean's projection rule**, for a projection the rewrite could not
build (`Translate.ProjFault`): the structure's inferred type reduces to
a structure-like inductive type named as the projection names it, the
field is in range, and a field projected out of a proof is a
proposition. The fragment has no projection former, so this only ever
rejects or declines; it accepts nothing. The fields and indices are
counted from the stored types themselves, not from the block record's
fields; a projection out of an indexed one-constructor type declines, as
con-leche's does. -/
def judgeProj (env : CEnv) (pf : Translate.ProjFault) : CM Unit := do
  if pf.ctx.any (·.value.isSome) then decline "a projection under a let-bound variable"
  let Γ := pf.ctx.map (·.type)
  let st ← whnf env (← infer env fuel Γ pf.struct)
  let notInductive : CM Unit := match stuck? env st with
    | some w => decline w
    | none => reject "the structure's type is not an inductive type"
  match spine st with
  | (.const I ls, args) =>
    match env.find? I with
    | some ⟨ci, .blockType _ np _ ctors, _⟩ =>
      unless I == pf.typeName do
        reject s!"the projection names {pf.typeName}; the structure's type is {I}"
      let [cn] := ctors | reject s!"{I} does not have exactly one constructor"
      unless piCount ci.type == np && args.length == np do
        decline s!"a projection out of {I}, which has indices or is not fully applied"
      let some ⟨cci, _, _⟩ := env.find? cn | decline s!"{cn} is not stored"
      if pf.idx + np ≥ piCount cci.type then reject s!"projection {pf.idx} out of range for {I}"
      let some fi ← fieldType (← instL cci.lparams ls cci.type) args pf.idx |
        decline s!"a projection the rewrite could not build: {pf.reason}"
      let us ← sortOf env fuel Γ st
      let uf ← sortOf env fuel Γ fi
      if Checker.Level.eq us .zero && Checker.Level.le (.succ .zero) uf then
        reject s!"a field of {I} that is not a proposition, projected out of a proof"
      decline s!"a projection the rewrite could not build: {pf.reason}"
    | _ => notInductive
  | _ => notInductive

/-! ## The report -/

def reasonClass (why : String) : String :=
  match why.splitOn ":" with
  | c :: _ => c
  | [] => why

def addCount (acc : List (String × Nat)) (k : String) : List (String × Nat) :=
  match acc.find? (·.1 == k) with
  | some _ => acc.map fun (k', n) => if k' == k then (k', n + 1) else (k', n)
  | none => acc ++ [(k, 1)]

structure Summary where
  code : UInt32
  first : String
  detail : List String

def summarize (rep : Report) (list : Bool) : Summary := Id.run do
  let ls := rep.lines.toList
  let isDT (l : Line) := l.kind == "definition" || l.kind == "theorem"
  let accepted := ls.filter fun l => match l.verdict with | .accepted => true | _ => false
  let declined := ls.filter fun l => match l.verdict with | .declined _ => true | _ => false
  let assumed := ls.filter fun l => match l.verdict with | .assumed => true | _ => false
  let thms := ls.filter (·.kind == "theorem")
  let thmsOk := accepted.filter (·.kind == "theorem")
  let nDT := (ls.filter isDT).length
  let thmLine := s!"theorems accepted: {thmsOk.length} of {thms.length}"
  let mut detail : List String := []
  detail := detail ++ [s!"accepted: {accepted.length} of {nDT} definitions and theorems; {thmLine}"]
  unless assumed.isEmpty do
    detail := detail ++ [s!"assumed, not checked (step 6): {assumed.length} members of {rep.blocks} inductive blocks, stored as assumptions (holes) of the types the file gives them"]
  unless declined.isEmpty do
    detail := detail ++ [s!"declined: {declined.length}, by reason:"]
    let counts := declined.foldl (fun acc l => match l.verdict with
      | .declined w => addCount acc (reasonClass w)
      | _ => acc) []
    detail := detail ++ counts.map fun (k, n) => s!"  {n} {k}"
    detail := detail ++ declined.map fun l => match l.verdict with
      | .declined w => s!"  declined {l.kind} {l.name}: {w}"
      | _ => ""
  let notOk := thms.filter fun l => match l.verdict with | .accepted => false | _ => true
  unless notOk.isEmpty do
    detail := detail ++ [s!"theorems not accepted: {" ".intercalate (notOk.map (·.name))}"]
  if list then
    detail := detail ++ ls.map fun l => match l.verdict with
      | .accepted => s!"ACCEPTED {l.kind} {l.name}"
      | .declined w => s!"DECLINED {l.kind} {l.name}: {w}"
      | .rejected w => s!"REJECTED {l.kind} {l.name}: {w}"
      | .assumed => s!"ASSUMED {l.kind} {l.name} (not checked, step 6)"
  let rejectedLine := ls.find? fun l => match l.verdict with | .rejected _ => true | _ => false
  match rejectedLine with
  | some l =>
    let why := match l.verdict with | .rejected w => w | _ => ""
    return ⟨1, s!"REJECTED: {l.kind} {l.name}: {why} ({accepted.length} declarations accepted before it)", detail⟩
  | none =>
    if declined.isEmpty && assumed.isEmpty then
      return ⟨0, s!"ACCEPTED: all {nDT} definitions and theorems ({thmLine})", detail⟩
    return ⟨2, s!"DECLINED: {accepted.length} of {nDT} definitions and theorems accepted ({thmLine}); {declined.length} declined; {assumed.length} inductive-block members assumed, not checked (step 6)", detail⟩

end Checker.Check
