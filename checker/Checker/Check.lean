/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the small checker: the trusted core.
-/
import Checker.Induct

/-!
# Checking declarations

A definition is checked by the fragment's `DefOk`, a theorem by its
`ThmOk`, an inductive block by its `IndOk` (`Decl.lean`; the block's
part is `Induct.lean`); what is stored is what the fragment stores
(`Decl.apply` in `Modular.lean`): a definition with its value
(`ConstKind.defn`), a theorem as its statement (`ConstKind.assumed`), a
block as `IndSpec.install` does.

A declaration whose check is declined is stored too, so that later
declarations can name it: a definition as an assumption of its type,
never unfolded (`Role.declined`; a comparison that needs its δ
declines), a theorem as its statement, as an accepted one is, and an
inductive block's members as assumptions of the types the file gives
them (the fragment's holes, `Decl.hole`, which pass no check: `Decl.Ok`
of a hole is `False`), whose recursor never fires. So a file with a
declined declaration is never accepted; the verdicts of the declarations
after it hold relative to those assumptions. A declaration whose
translated terms mention the recursor of such a block (the form a
projection out of it takes once rewritten) is declined without a check
(`declinedRecScan`). The first rejected declaration ends the run.
-/

namespace Checker.Check

open Fragment
open Checker.Core
open Checker.Reduce
open Checker.Typing

/-- **`DefOk`** (`Decl.lean`), and with `isThm` **`ThmOk`**: the name
is fresh; both terms use only the declared universe parameters; the
type's type reduces to a sort (for a theorem, `Prop`); the value's
inferred type is definitionally the type. That the parameters are
distinct is not a premise of the fragment's checks; Lean's kernel
requires it, and it is kept as a guard. Last (0.6.0), once all that has
succeeded, a definition or theorem of one of Lean's four annotation names
is declined unless it is a definition with the identity's value
(`Induct.annNameWhy`). -/
def checkDefOk (env : CEnv) (c : Translate.FConst) (v : Expr) (isThm : Bool) : CM Unit := do
  if (env.find? c.name).isSome then reject s!"{c.name} is declared twice"
  unless distinct c.lparams do reject "a universe parameter is named twice"
  unless ← lparamsIn c.lparams c.type do reject "the type uses an undeclared universe parameter"
  unless ← lparamsIn c.lparams v do reject "the value uses an undeclared universe parameter"
  let u ← sortOf env fuel [] c.type
  if isThm then
    unless ← decided (Checker.Level.eqD u .zero) do reject "a theorem's statement is not a proposition"
  let T ← infer env fuel [] v
  match ← defEq env fuel [] T c.type false with
  | .yes =>
    if let some why := Induct.annNameWhy (Induct.storedInfo env) c.name c.lparams (if isThm then none else some v) then
      decline why
  | .no => reject "the value's type is not the declared type"
  | .unk why => decline why

inductive Verdict where
  | accepted
  | declined (why : String)
  | rejected (why : String)
  /-- A member of an inductive block whose check was declined, stored as
  an assumption (a hole). -/
  | assumed (why : String)

structure Line where
  name : String
  kind : String
  verdict : Verdict

structure Report where
  lines : Array Line := #[]
  env : CEnv := {}
  rejected : Bool := false
  /-- Accepted inductive blocks. -/
  blocks : Nat := 0
  /-- Inductive blocks whose check was declined. -/
  declinedBlocks : Nat := 0

def runCM {α : Type} (budget : Nat) (x : CM α) : Except Fail α := (Id.run (x.run.run budget)).1

/-- The block's names, which `runDecls` requires fresh and distinct
(`IndSpec.Ok`'s first two conjuncts, which a hole of the block's names
would otherwise lose). -/
def blockNames (types : List Translate.FIndType) (ctors : List Translate.FCtor) (recs : List Translate.FRec) : List Name :=
  types.map (·.c.name) ++ ctors.map (·.c.name) ++ recs.map (·.c.name)

/-- The block's members, each with its kind, in the order of its records. -/
def blockMembers (types : List Translate.FIndType) (ctors : List Translate.FCtor) (recs : List Translate.FRec) :
    List (Name × String) :=
  types.map (·.c.name, "inductive type") ++ ctors.map (·.c.name, "constructor") ++
    recs.map (·.c.name, "recursor")

/-- Store a declined inductive block's constants as assumptions (holes). -/
def assumeBlock (env : CEnv) (types : List Translate.FIndType) (ctors : List Translate.FCtor) (recs : List Translate.FRec) : CEnv :=
  let env := types.foldl (fun e t =>
    e.add t.c.name ⟨t.c.lparams, t.c.type, .assumed⟩
      (.assumedType (t.ctors.length == 1) t.numParams t.numIndices t.ctors)) env
  let env := ctors.foldl (fun e k =>
    e.add k.c.name ⟨k.c.lparams, k.c.type, .assumed⟩ (.assumedCtor k.induct k.numParams)) env
  recs.foldl (fun e r =>
    e.add r.c.name ⟨r.c.lparams, r.c.type, .assumed⟩
      (.assumedRec (r.numParams + r.numMotives + r.numMinors + r.numIndices + 1))) env

/-- The first constant `e` mentions that is the recursor of a block that
was not accepted (`Role.assumedRec`, stored by `assumeBlock`), looked up
in the checker's own environment; a tick per node, as `constsStored`. -/
def assumedRecInGo (env : CEnv) : Nat → Expr → CM (Option Name)
  | 0, _ => outOfDepth
  | _ + 1, .bvar _ => do tick; pure none
  | _ + 1, .sort _ => do tick; pure none
  | _ + 1, .const c _ => do
    tick
    match env.find? c with
    | some ⟨_, .assumedRec _, _⟩ => pure (some c)
    | _ => pure none
  | d + 1, .app f a => do
    tick
    match ← assumedRecInGo env d f with
    | some n => pure (some n)
    | none => assumedRecInGo env d a
  | d + 1, .lam A b => do
    tick
    match ← assumedRecInGo env d A with
    | some n => pure (some n)
    | none => assumedRecInGo env d b
  | d + 1, .pi A B => do
    tick
    match ← assumedRecInGo env d A with
    | some n => pure (some n)
    | none => assumedRecInGo env d B
  | d + 1, .letE T v b => do
    tick
    match ← assumedRecInGo env d T with
    | some n => pure (some n)
    | none =>
      match ← assumedRecInGo env d v with
      | some n => pure (some n)
      | none => assumedRecInGo env d b

/-- `assumedRecInGo` over each of the terms, in order. -/
def assumedRecIn (env : CEnv) : List Expr → CM (Option Name)
  | [] => pure none
  | e :: es => do
    match ← assumedRecInGo env termDepth e with
    | some n => pure (some n)
    | none => assumedRecIn env es

def assumedRecWhy (n : Name) : String :=
  s!"mentions the recursor of a block that was not accepted: {n} belongs to an inductive block whose check was declined, stored as an assumption; a projection out of that block is rewritten with it, and then does not stand for Lean's projection rule"

/-- **The declined-recursor scan**: the reason to decline a declaration
whose translated terms `es` (a definition's or theorem's type and value;
every type and rule of a block) mention the recursor of a block that was
not accepted. A projection out of a structure-like type is rewritten
with its block's recursor (`Translate.projPieces`); out of a declined
block that recursor is an assumption, whose signature is only the file's
claim, so the rewrite need not mean what Lean's projection rule means.
The scan reads the terms themselves, so it sees such a rewrite however
it got there: built from the declaration's own projection, or copied out
of a stored type by a later rewrite. It also declines a direct use of
such a recursor (a decline, never a wrong accept). It runs on its own
`budget`; when it cannot finish (the budget or the depth bound), the
declaration is declined, never checked without it. -/
def declinedRecScan (env : CEnv) (budget : Nat) (es : List Expr) : Option String :=
  match runCM budget (assumedRecIn env es) with
  | .ok none => none
  | .ok (some n) => some (assumedRecWhy n)
  | .error e => some e.msg

/-- A block's terms: every member's type, and every rule's right-hand side. -/
def blockTerms (types : List Translate.FIndType) (ctors : List Translate.FCtor) (recs : List Translate.FRec) :
    List Expr :=
  types.map (·.c.type) ++ ctors.map (·.c.type) ++ recs.map (·.c.type) ++
    recs.foldr (fun r acc => r.rules.map (·.rhs) ++ acc) []

/-- Check the declarations in order, on top of `rep`'s environment, with
`budget` ticks for each declaration. Stops at the first reject. A
definition, theorem or block whose translated terms mention the
recursor of a block that was not accepted is declined, not checked
(`declinedRecScan`). -/
def runDecls (decls : Array Translate.FDecl) (budget : Nat) (rep : Report := {}) : Report := Id.run do
  let mut rep := rep
  for d in decls do
    if rep.rejected then break
    match d with
    | .defn c v =>
      if (rep.env.find? c.name).isNone then
        if let some why := declinedRecScan rep.env budget [c.type, v] then
          rep := { rep with env := rep.env.add c.name ⟨c.lparams, c.type, .assumed⟩ .declined,
                            lines := rep.lines.push ⟨c.name, "definition", .declined why⟩ }
          continue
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
      if (rep.env.find? c.name).isNone then
        if let some why := declinedRecScan rep.env budget [c.type, v] then
          rep := { rep with env := stored, lines := rep.lines.push ⟨c.name, "theorem", .declined why⟩ }
          continue
      match runCM budget (checkDefOk rep.env c v true) with
      | .ok () => rep := { rep with env := stored, lines := rep.lines.push ⟨c.name, "theorem", .accepted⟩ }
      | .error (.reject m) =>
        rep := { rep with rejected := true, lines := rep.lines.push ⟨c.name, "theorem", .rejected m⟩ }
      | .error e => rep := { rep with env := stored, lines := rep.lines.push ⟨c.name, "theorem", .declined e.msg⟩ }
    | .induct types ctors recs =>
      let ns := blockNames types ctors recs
      let members := blockMembers types ctors recs
      match ns.find? (fun n => (rep.env.find? n).isSome), distinct ns with
      | some n, _ =>
        rep := { rep with rejected := true,
                          lines := rep.lines.push ⟨n, "inductive block", .rejected s!"{n} is declared twice"⟩ }
      | none, false =>
        rep := { rep with rejected := true,
                          lines := rep.lines.push ⟨ns.headD "", "inductive block", .rejected "an inductive block names one constant twice"⟩ }
      | none, true =>
        if let some why := declinedRecScan rep.env budget (blockTerms types ctors recs) then
          rep := { rep with env := assumeBlock rep.env types ctors recs,
                            declinedBlocks := rep.declinedBlocks + 1,
                            lines := members.foldl (fun ls (m, kd) => ls.push ⟨m, kd, .assumed why⟩) rep.lines }
          continue
        match runCM budget (Induct.checkBlock rep.env types ctors recs) with
        | .ok S =>
          rep := { rep with env := Induct.install rep.env S, blocks := rep.blocks + 1,
                            lines := members.foldl (fun ls (n, k) => ls.push ⟨n, k, .accepted⟩) rep.lines }
        | .error (.reject m) =>
          rep := { rep with rejected := true,
                            lines := rep.lines.push ⟨ns.headD "", "inductive block", .rejected m⟩ }
        | .error e =>
          rep := { rep with env := assumeBlock rep.env types ctors recs,
                            declinedBlocks := rep.declinedBlocks + 1,
                            lines := members.foldl (fun ls (n, k) => ls.push ⟨n, k, .assumed e.msg⟩) rep.lines }
  return rep

/-- Count the leading syntactic Π binders of a term. -/
def piCount : Expr → Nat
  | .pi _ B => piCount B + 1
  | _ => 0

/-- The type of field `idx` of a constructor whose type is `cty`, at the
parameters `params`: `none` when the type is not a syntactic Π
telescope that long, or anything after one of the fields before `idx`
(another field or the result) depends on it. -/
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

/-- **Lean's projection guard** (`infer_proj`), out of a proof: walking
the constructor's field telescope (at the structure's parameters) up to
the projected field, no field that a later field's type depends on may
be data. Each field's sort is read under the earlier fields as a
context. A data field so used rejects; a field whose sort depends on a
universe parameter, or a telescope that is not syntactic, declines. -/
def projGuard (env : CEnv) : Nat → List Expr → Nat → Expr → CM Unit
  | 0, _, _, _ => outOfDepth
  | _ + 1, _, 0, _ => pure ()
  | d + 1, Γ, i + 1, .pi A B => do
    if ← usesVar 0 B then
      let v ← sortOf env fuel Γ A
      if Checker.Level.le (.succ .zero) v then
        reject "a data field that a later field depends on, before the projected field, projected out of a proof (Lean's infer_proj)"
      unless Checker.Level.eq v .zero do
        decline "projection guard: whether an earlier field is data depends on a universe parameter"
    projGuard env d (A :: Γ) i B
  | _ + 1, _, _ + 1, _ => decline "projection guard: the constructor's type is not a syntactic Π telescope"

/-- The constructor's type at the structure's parameters. -/
def atParams : Expr → List Expr → CM (Option Expr)
  | t, [] => pure (some t)
  | .pi _ B, a :: as => do atParams (← inst B a) as
  | _, _ :: _ => pure none

/-- A type former's parameter count and constructors: an accepted
block's from its specification (`ConstKind.induct`), a declined one's
from its record. -/
def structInfo : ConstInfo → Role → Option (Nat × List Name)
  | ⟨_, _, .induct np _ ctors _⟩, _ => some (np, ctors)
  | _, .assumedType _ np _ ctors => some (np, ctors)
  | _, _ => none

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
  let st ← whnf env fuel Γ (← infer env fuel Γ pf.struct)
  let notInductive : CM Unit := match stuck? env st with
    | some w => decline w
    | none => reject "the structure's type is not an inductive type"
  match spine st with
  | (.const I ls, args) =>
    match env.find? I with
    | some ⟨ci, role, _⟩ =>
      match structInfo ci role with
      | some (np, ctors) =>
        unless I == pf.typeName do
          reject s!"the projection names {pf.typeName}; the structure's type is {I}"
        let [cn] := ctors | reject s!"{I} does not have exactly one constructor"
        unless piCount ci.type == np && args.length == np do
          decline s!"a projection out of {I}, which has indices or is not fully applied"
        let some ⟨cci, _, _⟩ := env.find? cn | decline s!"{cn} is not stored"
        if pf.idx + np ≥ piCount cci.type then reject s!"projection {pf.idx} out of range for {I}"
        let us ← sortOf env fuel Γ st
        -- the guard runs before `fieldType`, which gives up on exactly the
        -- depended-on fields among which the guard finds its rejects
        -- three-valued: a comparison past the level procedure's cap declines
        -- here rather than skip the guard, which could reject
        if ← decided (Checker.Level.eqD us .zero) then
          let some fields ← atParams (← instL cci.lparams ls cci.type) args |
            decline s!"a projection the rewrite could not build: {pf.reason}"
          projGuard env termDepth Γ pf.idx fields
        let some fi ← fieldType (← instL cci.lparams ls cci.type) args pf.idx |
          decline s!"a projection the rewrite could not build: {pf.reason}"
        let uf ← sortOf env fuel Γ fi
        if Checker.Level.eq us .zero && Checker.Level.le (.succ .zero) uf then
          reject s!"a field of {I} that is not a proposition, projected out of a proof"
        decline s!"a projection the rewrite could not build: {pf.reason}"
      | none => notInductive
    | none => notInductive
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

def isDefOrThm (l : Line) : Bool := l.kind == "definition" || l.kind == "theorem"

def summarize (rep : Report) (list : Bool) : Summary := Id.run do
  let ls := rep.lines.toList
  let accepted := ls.filter fun l => match l.verdict with | .accepted => true | _ => false
  let declined := ls.filter fun l => match l.verdict with | .declined _ => true | _ => false
  let assumed := ls.filter fun l => match l.verdict with | .assumed _ => true | _ => false
  let thms := ls.filter (·.kind == "theorem")
  let thmsOk := accepted.filter (·.kind == "theorem")
  let nDT := (ls.filter isDefOrThm).length
  let nMembers := (ls.filter (!isDefOrThm ·)).length
  let thmLine := s!"theorems accepted: {thmsOk.length} of {thms.length}"
  let mut detail : List String := []
  detail := detail ++ [s!"accepted: {accepted.length} of {ls.length} declarations: {(accepted.filter isDefOrThm).length} of {nDT} definitions and theorems, {(accepted.filter (!isDefOrThm ·)).length} of {nMembers} members of inductive blocks ({rep.blocks} blocks); {thmLine}"]
  unless assumed.isEmpty do
    detail := detail ++ [s!"assumed, not checked: {assumed.length} members of {rep.declinedBlocks} inductive blocks whose check was declined, stored as assumptions (holes) of the types the file gives them; the blocks' reasons:"]
    let counts := assumed.foldl (fun acc l => match l.verdict with
      | .assumed w => addCount acc (reasonClass w)
      | _ => acc) []
    detail := detail ++ counts.map fun (k, n) => s!"  {n} {k}"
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
      | .assumed w => s!"ASSUMED {l.kind} {l.name} (a member of a declined block: {w})"
  let rejectedLine := ls.find? fun l => match l.verdict with | .rejected _ => true | _ => false
  match rejectedLine with
  | some l =>
    let why := match l.verdict with | .rejected w => w | _ => ""
    return ⟨1, s!"REJECTED: {l.kind} {l.name}: {why} ({accepted.length} declarations accepted before it)", detail⟩
  | none =>
    -- the lines count members, so a declined block with none (no type
    -- former, constructor or recursor) shows only in the block count
    if declined.isEmpty && assumed.isEmpty && rep.declinedBlocks == 0 then
      return ⟨0, s!"ACCEPTED: all {ls.length} declarations ({nDT} definitions and theorems, {nMembers} members of {rep.blocks} inductive blocks; {thmLine})", detail⟩
    return ⟨2, s!"DECLINED: {accepted.length} of {ls.length} declarations accepted ({thmLine}); {declined.length} declined; {assumed.length} members of {rep.declinedBlocks} declined inductive blocks assumed", detail⟩

/-- **What `check` reports for a rewritten file.** When the rewrite stopped at a projection, the declarations
before it are checked first: a reject among them is the report (exit 1; 0.5.2 for every projection, until 0.5.1
only for one the core can judge). Then the core judges the projection itself where it can (`judgeProj`, when the
failure carries a fault): 1 when it finds it invalid. Otherwise the file is declined (exit 2) with one line. -/
def checkTranslated (tr : Except Translate.Failure Translate.Result) (list : Bool) (budget : Nat) : Summary :=
  match tr with
  | .ok r => summarize (runDecls r.decls budget) list
  | .error fl =>
    let declinedMsg := s!"DECLINED: a projection could not be rewritten: {fl.msg}"
    let rep := runDecls fl.done budget
    if rep.rejected then summarize rep list
    else match fl.fault with
      | none => ⟨2, declinedMsg, []⟩
      | some pf =>
        match runCM budget (judgeProj rep.env pf) with
        | .error (.reject m) =>
          ⟨1, s!"REJECTED: declaration {fl.done.size + 1} in file order: an invalid projection: {m} (the core's projection rule)", []⟩
        | .error e => ⟨2, declinedMsg ++ s!"; the core's projection rule: {e.msg}", []⟩
        | .ok () => ⟨2, declinedMsg, []⟩

/-! ## Rendering (0.5.2)

Applied at the rendering boundary only (`Main.lean`): the lines, verdicts and exit codes are unchanged. Until
0.5.1 a name was printed as it is. The block between the BEGIN and END lines below is the same text, character
for character, in proved-core's `ProvedCore/Report.lean` (this project's unpublished comparison
script compares the two). -/

-- BEGIN the report lines' escape (shared text)

/-- A character a report line never holds raw, printed as `\u{hex}`: these code points and no others. The control
characters U+0000 to U+001F, U+007F and U+0080 to U+009F (a terminal acts on them: it can move the cursor, erase
the line, hide what follows); the line and paragraph separators U+2028 and U+2029; the code points that change
the direction of the text, U+061C, U+200E, U+200F, U+202A to U+202E and U+2066 to U+2069; and code points with no
width of their own, U+200B to U+200D, U+2060 to U+2065, U+206A to U+206F and U+FEFF. The tag characters from
U+E0001 on, and characters that only look alike, are printed as they are. A backslash, a line feed and a carriage
return have their own forms (`escapeLine`). -/
def escapedAsHex (c : Char) : Bool :=
  let n := c.toNat
  n < 0x20 || (0x7F ≤ n && n ≤ 0x9F) || n == 0x61C || (0x200B ≤ n && n ≤ 0x200F) || (0x2028 ≤ n && n ≤ 0x202E) ||
    (0x2060 ≤ n && n ≤ 0x206F) || n == 0xFEFF

/-- **One report line as printed.** A name or a message can hold any character the file puts in a name, so
each line is escaped where it is printed: a backslash is written `\\`, a line feed `\n`, a carriage return
`\r`, and every other character of `escapedAsHex` `\u{hex}`, its code point in lower-case hexadecimal with
no leading zero (`\u{1b}` for ESC). Every other character is printed as it is. So one report line is one
physical line and no control character of a name reaches the terminal. A long name can still scroll the verdict
off a terminal's screen: read the exit code or the first line. The escape is one-to-one on the text: every
backslash of the name is doubled, so a name that holds a backslash, `u{1b}` and a name that holds an ESC print
differently, and reading the printed line left to right gives back the line (`unescapeLine`). A line with no
backslash and none of those characters prints unchanged. -/
def escapeLine (s : String) : String :=
  String.join (s.toList.map fun c =>
    if c == '\\' then "\\\\" else if c == '\n' then "\\n" else if c == '\r' then "\\r"
    else if escapedAsHex c then "\\u{" ++ String.ofList (Nat.toDigits 16 c.toNat) ++ "}"
    else c.toString)

/-- The inverse of `escapeLine` on the lines it prints, read left to right (the tests check it on every
character below U+3000 and around U+FEFF); nothing is claimed for a line `escapeLine` does not print. The first
argument of `go` is the number read so far between `\u{` and `}`, if inside one. Used by the tests only. -/
def unescapeLine (s : String) : String :=
  let digit (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
  let rec go : Option Nat → List Char → List Char
    | some n, '}' :: rest => Char.ofNat n :: go none rest
    | some n, c :: rest => go (some (16 * n + digit c)) rest
    | some _, [] => []
    | none, '\\' :: '\\' :: rest => '\\' :: go none rest
    | none, '\\' :: 'n' :: rest => '\n' :: go none rest
    | none, '\\' :: 'r' :: rest => '\r' :: go none rest
    | none, '\\' :: 'u' :: '{' :: rest => go (some 0) rest
    | none, c :: rest => c :: go none rest
    | none, [] => []
  String.join ((go none s.toList).map Char.toString)

/-- The summary as the physical lines the command line prints: the first line, then the detail lines, each
through `escapeLine`. -/
def renderLines (s : Summary) : List String := (s.first :: s.detail).map escapeLine

-- END the report lines' escape (shared text)

end Checker.Check
