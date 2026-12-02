/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the small checker. The record grammar follows the
lean4export 3.1 dialect as con-leche reads it
(`ConLeche/Frontend/Scan/Naive.lean` and `ConLeche/Frontend/ExportC.lean`
at commit 4d39834, Apache-2.0): the same required and optional keys per
record kind, the header only first (its value only balanced, not read:
`Json.skipHeader`), no blank lines, no forward references, no rebinding
of an index, a `quot` record's kind one of four. The code is our own.
-/
import Std.Data.HashMap
import Checker.Json

/-!
# Reading a lean4export 3.1 stream into tables

The stream's indices are mapped to dense internal indices as records
arrive. Internal index 0 of the name table is the anonymous name and
internal index 0 of the level table is level zero, both implicit in the
format. Every reference is resolved when its record is read, so a
forward reference is an error at its line.
-/

namespace Checker.Export

open Checker.Json

inductive NameEnt where
  | anon
  | str (pre : Nat) (s : String)
  | num (pre : Nat) (n : Nat)
  deriving Inhabited, BEq, Hashable

inductive LevelEnt where
  | zero
  | succ (u : Nat)
  | max (a b : Nat)
  | imax (a b : Nat)
  | param (n : Nat)
  deriving Inhabited, BEq, Hashable

inductive BInfo where
  | default
  | implicit
  | strictImplicit
  | instImplicit
  deriving Inhabited, BEq, Hashable

inductive ExprEnt where
  | bvar (k : Nat)
  | sort (u : Nat)
  | const (n : Nat) (us : List Nat)
  | app (f a : Nat)
  /-- `name` is the binder name's stream index (see `File.nameIx`). -/
  | lam (name : Nat) (bi : BInfo) (ty body : Nat)
  | forallE (name : Nat) (bi : BInfo) (ty body : Nat)
  | letE (name : Nat) (nondep : Bool) (ty val body : Nat)
  | proj (typeName idx struct : Nat)
  | natVal (n : Nat)
  | strVal (s : String)
  deriving Inhabited, BEq, Hashable

inductive Hints where
  | «abbrev»
  | «opaque»
  | regular (n : Nat)
  deriving Inhabited

structure CV where
  name : Nat
  levelParams : List Nat
  type : Nat
  deriving Inhabited

structure IndType where
  cv : CV
  all : Option (List Nat)
  ctors : List Nat
  isRec : Bool
  isReflexive : Bool
  isUnsafe : Bool
  numIndices : Nat
  numNested : Nat
  numParams : Nat
  deriving Inhabited

structure IndCtor where
  cv : CV
  cidx : Option Nat
  induct : Option Nat
  isUnsafe : Bool
  numFields : Nat
  numParams : Nat
  deriving Inhabited

structure RecRule where
  ctor : Nat
  nfields : Nat
  rhs : Nat
  deriving Inhabited

structure IndRec where
  cv : CV
  all : Option (List Nat)
  isUnsafe : Bool
  k : Bool
  numIndices : Nat
  numMinors : Nat
  numMotives : Nat
  numParams : Nat
  rules : List RecRule
  deriving Inhabited

structure IndBlock where
  all : Option (List Nat)
  isUnsafe : Option Bool
  types : List IndType
  ctors : List IndCtor
  recs : List IndRec
  deriving Inhabited

inductive DeclEnt where
  | axiomD (cv : CV) (isUnsafe : Bool)
  | defnD (cv : CV) (value : Nat) (hints : Option Hints) (safety : String) (all : Option (List Nat))
  | thmD (cv : CV) (value : Nat) (all : Option (List Nat))
  | opaqueD (cv : CV) (value : Nat) (isUnsafe : Bool) (all : Option (List Nat))
  | quotD (cv : CV) (kind : String)
  | indD (b : IndBlock)
  deriving Inhabited

/-- A parsed stream: the three tables in internal indices, the
declarations in file order with their line numbers, and the header
line's text. -/
structure File where
  header : Option String := none
  names : Array NameEnt := #[.anon]
  levels : Array LevelEnt := #[.zero]
  exprs : Array ExprEnt := #[]
  decls : Array (DeclEnt × Nat) := #[]
  /-- The final map from stream name indices to internal ones. A binder's
  name (in `lam`, `forallE`, `letE`) is kept as its stream index, as
  con-leche keeps it unresolved: it may name a later record. -/
  nameIx : Std.HashMap Nat Nat := {}
  deriving Inhabited

/-- The parse state: the file so far and the stream-index maps. -/
structure St where
  file : File := {}
  nameIx : Std.HashMap Nat Nat := ({} : Std.HashMap Nat Nat).insert 0 0
  levelIx : Std.HashMap Nat Nat := ({} : Std.HashMap Nat Nat).insert 0 0
  exprIx : Std.HashMap Nat Nat := {}

abbrev M := Except String

/-! ## Field access -/

def keysDistinct : List String → Bool
  | [] => true
  | k :: ks => !ks.contains k && keysDistinct ks

/-- The object's members, after checking every key is required or
optional, none twice, and every required one present. -/
def members (v : Value) (required optional : List String) : M (List (String × Value)) := do
  let .obj kvs := v | throw "expected a JSON object"
  let ks := kvs.map (·.1)
  unless keysDistinct ks do throw "duplicate key"
  for k in ks do
    unless required.contains k || optional.contains k do throw s!"unknown key {k}"
  for k in required do
    unless ks.contains k do throw s!"missing key {k}"
  pure kvs

def get (kvs : List (String × Value)) (k : String) : M Value :=
  match kvs.lookup k with
  | some v => pure v
  | none => throw s!"missing key {k}"

def digitsValue (s : String) : Nat :=
  s.toList.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0

def asNat : Value → M Nat
  | .num raw =>
    let cs := raw.toList
    if !cs.isEmpty && cs.all Char.isDigit && (cs.length == 1 || cs.head? != some '0') then
      pure (digitsValue raw)
    else throw "expected a decimal number"
  | _ => throw "expected a decimal number"

def asBool : Value → M Bool
  | .bool b => pure b
  | _ => throw "expected true or false"

def asStr : Value → M String
  | .str s => pure s
  | _ => throw "expected a JSON string"

def asNatList : Value → M (List Nat)
  | .arr xs => xs.mapM asNat
  | _ => throw "expected a JSON list"

def asList : Value → M (List Value)
  | .arr xs => pure xs
  | _ => throw "expected a JSON list"

def natField (kvs : List (String × Value)) (k : String) : M Nat := do asNat (← get kvs k)
def boolField (kvs : List (String × Value)) (k : String) : M Bool := do asBool (← get kvs k)
def strField (kvs : List (String × Value)) (k : String) : M String := do asStr (← get kvs k)
def natsField (kvs : List (String × Value)) (k : String) : M (List Nat) := do asNatList (← get kvs k)

def optNat (kvs : List (String × Value)) (k : String) : M (Option Nat) :=
  match kvs.lookup k with
  | some v => do pure (some (← asNat v))
  | none => pure none

def optNats (kvs : List (String × Value)) (k : String) : M (Option (List Nat)) :=
  match kvs.lookup k with
  | some v => do pure (some (← asNatList v))
  | none => pure none

/-! ## Resolving stream indices -/

def St.name (st : St) (i : Nat) : M Nat :=
  match st.nameIx[i]? with
  | some j => pure j
  | none => throw s!"name index {i} is not bound"

def St.level (st : St) (i : Nat) : M Nat :=
  match st.levelIx[i]? with
  | some j => pure j
  | none => throw s!"level index {i} is not bound"

def St.expr (st : St) (i : Nat) : M Nat :=
  match st.exprIx[i]? with
  | some j => pure j
  | none => throw s!"expression index {i} is not bound"

/-- `all` lists are not resolved by con-leche either; one that names an
unbound index is kept as absent. -/
def St.allList (st : St) : Option (List Nat) → Option (List Nat)
  | none => none
  | some ns => ns.mapM fun i => st.nameIx[i]?

def St.cv (st : St) (kvs : List (String × Value)) : M CV := do
  let name ← st.name (← natField kvs "name")
  let lps ← (← natsField kvs "levelParams").mapM st.name
  let ty ← st.expr (← natField kvs "type")
  pure ⟨name, lps, ty⟩

/-! ## Payloads -/

def binderInfoOf : Value → M BInfo
  | .str "default" => pure .default
  | .str "implicit" => pure .implicit
  | .str "strictImplicit" => pure .strictImplicit
  | .str "instImplicit" => pure .instImplicit
  | _ => throw "unknown binderInfo"

def nameRec (st : St) (key : String) (v : Value) : M NameEnt := do
  if key == "str" then
    let kvs ← members v ["pre", "str"] []
    pure (.str (← st.name (← natField kvs "pre")) (← strField kvs "str"))
  else
    let kvs ← members v ["i", "pre"] []
    pure (.num (← st.name (← natField kvs "pre")) (← natField kvs "i"))

def levelRec (st : St) (key : String) (v : Value) : M LevelEnt := do
  if key == "succ" then pure (.succ (← st.level (← asNat v)))
  else if key == "param" then pure (.param (← st.name (← asNat v)))
  else
    match ← asNatList v with
    | [a, b] =>
      let a ← st.level a
      let b ← st.level b
      pure (if key == "max" then .max a b else .imax a b)
    | _ => throw "expected a list of two level indices"

def quotedNat (v : Value) : M Nat := do
  let s ← asStr v
  let cs := s.toList
  if !cs.isEmpty && cs.all Char.isDigit then pure (digitsValue s)
  else throw "malformed natVal literal"

def exprRec (st : St) (key : String) (v : Value) : M ExprEnt := do
  if key == "bvar" then pure (.bvar (← asNat v))
  else if key == "sort" then pure (.sort (← st.level (← asNat v)))
  else if key == "const" then
    let kvs ← members v ["name", "us"] []
    pure (.const (← st.name (← natField kvs "name")) (← (← natsField kvs "us").mapM st.level))
  else if key == "app" then
    let kvs ← members v ["arg", "fn"] []
    pure (.app (← st.expr (← natField kvs "fn")) (← st.expr (← natField kvs "arg")))
  else if key == "lam" || key == "forallE" then
    let kvs ← members v ["binderInfo", "body", "name", "type"] []
    let bi ← binderInfoOf (← get kvs "binderInfo")
    let nm ← natField kvs "name"
    let ty ← st.expr (← natField kvs "type")
    let body ← st.expr (← natField kvs "body")
    pure (if key == "lam" then .lam nm bi ty body else .forallE nm bi ty body)
  else if key == "letE" then
    let kvs ← members v ["body", "name", "nondep", "type", "value"] []
    let nm ← natField kvs "name"
    let nd ← boolField kvs "nondep"
    let ty ← st.expr (← natField kvs "type")
    let val ← st.expr (← natField kvs "value")
    let body ← st.expr (← natField kvs "body")
    pure (.letE nm nd ty val body)
  else if key == "proj" then
    let kvs ← members v ["idx", "struct", "typeName"] []
    let tn ← st.name (← natField kvs "typeName")
    let s ← st.expr (← natField kvs "struct")
    pure (.proj tn (← natField kvs "idx") s)
  else if key == "natVal" then pure (.natVal (← quotedNat v))
  else pure (.strVal (← asStr v))

def hintsOf : Value → M Hints
  | .str "abbrev" => pure .abbrev
  | .str "opaque" => pure .opaque
  | v => do
    let kvs ← members v ["regular"] []
    pure (.regular (← natField kvs "regular"))

def ruleOf (st : St) (v : Value) : M RecRule := do
  let kvs ← members v ["ctor", "nfields", "rhs"] []
  pure ⟨← st.name (← natField kvs "ctor"), ← natField kvs "nfields", ← st.expr (← natField kvs "rhs")⟩

def indTypeOf (st : St) (v : Value) : M IndType := do
  let kvs ← members v ["ctors", "isRec", "isReflexive", "isUnsafe", "levelParams", "name",
    "numIndices", "numNested", "numParams", "type"] ["all"]
  pure {
    cv := ← st.cv kvs
    all := st.allList (← optNats kvs "all")
    ctors := ← (← natsField kvs "ctors").mapM st.name
    isRec := ← boolField kvs "isRec"
    isReflexive := ← boolField kvs "isReflexive"
    isUnsafe := ← boolField kvs "isUnsafe"
    numIndices := ← natField kvs "numIndices"
    numNested := ← natField kvs "numNested"
    numParams := ← natField kvs "numParams" }

def indCtorOf (st : St) (v : Value) : M IndCtor := do
  let kvs ← members v ["isUnsafe", "levelParams", "name", "numFields", "numParams", "type"]
    ["cidx", "induct"]
  let induct ← match ← optNat kvs "induct" with
    | some i => do pure (some (← st.name i))
    | none => pure none
  pure {
    cv := ← st.cv kvs
    cidx := ← optNat kvs "cidx"
    induct := induct
    isUnsafe := ← boolField kvs "isUnsafe"
    numFields := ← natField kvs "numFields"
    numParams := ← natField kvs "numParams" }

def indRecOf (st : St) (v : Value) : M IndRec := do
  let kvs ← members v ["isUnsafe", "k", "levelParams", "name", "numIndices", "numMinors",
    "numMotives", "numParams", "rules", "type"] ["all"]
  pure {
    cv := ← st.cv kvs
    all := st.allList (← optNats kvs "all")
    isUnsafe := ← boolField kvs "isUnsafe"
    k := ← boolField kvs "k"
    numIndices := ← natField kvs "numIndices"
    numMinors := ← natField kvs "numMinors"
    numMotives := ← natField kvs "numMotives"
    numParams := ← natField kvs "numParams"
    rules := ← (← asList (← get kvs "rules")).mapM (ruleOf st) }

/-- The kinds a `quot` record may name, as con-leche's decoder accepts
them (`ConLeche/Frontend/ExportC.lean`). -/
def quotKinds : List String := ["type", "ctor", "lift", "ind"]

def declRec (st : St) (key : String) (v : Value) : M DeclEnt := do
  if key == "axiom" then
    let kvs ← members v ["isUnsafe", "levelParams", "name", "type"] []
    pure (.axiomD (← st.cv kvs) (← boolField kvs "isUnsafe"))
  else if key == "def" then
    let kvs ← members v ["levelParams", "name", "safety", "type", "value"] ["all", "hints"]
    let hints ← match kvs.lookup "hints" with
      | some h => do pure (some (← hintsOf h))
      | none => pure none
    pure (.defnD (← st.cv kvs) (← st.expr (← natField kvs "value")) hints
      (← strField kvs "safety") (st.allList (← optNats kvs "all")))
  else if key == "thm" then
    let kvs ← members v ["levelParams", "name", "type", "value"] ["all"]
    pure (.thmD (← st.cv kvs) (← st.expr (← natField kvs "value")) (st.allList (← optNats kvs "all")))
  else if key == "opaque" then
    let kvs ← members v ["isUnsafe", "levelParams", "name", "type", "value"] ["all"]
    pure (.opaqueD (← st.cv kvs) (← st.expr (← natField kvs "value")) (← boolField kvs "isUnsafe")
      (st.allList (← optNats kvs "all")))
  else if key == "quot" then
    let kvs ← members v ["kind", "levelParams", "name", "type"] []
    let kind ← strField kvs "kind"
    unless quotKinds.contains kind do throw s!"unknown quotient kind {kind}"
    pure (.quotD (← st.cv kvs) kind)
  else
    let kvs ← members v ["recs", "types"] ["all", "ctors", "isUnsafe"]
    let ctors ← match kvs.lookup "ctors" with
      | some c => do (← asList c).mapM (indCtorOf st)
      | none => pure []
    let isUnsafe ← match kvs.lookup "isUnsafe" with
      | some b => do pure (some (← asBool b))
      | none => pure none
    pure (.indD {
      all := st.allList (← optNats kvs "all")
      isUnsafe := isUnsafe
      types := ← (← asList (← get kvs "types")).mapM (indTypeOf st)
      ctors := ctors
      recs := ← (← asList (← get kvs "recs")).mapM (indRecOf st) })

/-! ## Lines -/

def nameKeys : List String := ["str", "num"]
def levelKeys : List String := ["succ", "max", "imax", "param"]
def exprKeys : List String :=
  ["bvar", "sort", "const", "app", "lam", "forallE", "letE", "proj", "natVal", "strVal"]
def declKeys : List String := ["axiom", "def", "thm", "opaque", "quot", "inductive"]
def indexKeys : List String := ["in", "il", "ie"]

/-- One record line, applied to the state; `lineNo` counts from 1, and
only line 1 may be the header. -/
def applyLine (st : St) (lineNo : Nat) (lineText : String) (v : Value) : M St := do
  let first := lineNo == 1
  let .obj kvs := v | throw "expected a JSON object"
  let ks := kvs.map (·.1)
  unless keysDistinct ks do throw "duplicate key"
  for k in ks do
    unless indexKeys.contains k || nameKeys.contains k || levelKeys.contains k ||
        exprKeys.contains k || declKeys.contains k || k == "meta" do
      throw s!"unknown key {k}"
  let idx := kvs.filter (fun kv => indexKeys.contains kv.1)
  let payload := kvs.filter (fun kv => !indexKeys.contains kv.1)
  if idx.length > 1 then throw "duplicate key"
  match payload with
  | [] => throw "missing key"
  | [(key, pv)] =>
    if key == "meta" then
      unless idx.isEmpty do throw "keys of two different record kinds in one line"
      unless first do throw "a meta line after the first line"
      let .skipped := pv | throw "the header's value was not skipped as the top-level meta"
      pure { st with file := { st.file with header := some lineText } }
    else if first then throw "the first line is not the meta header"
    else if declKeys.contains key then
      unless idx.isEmpty do throw "keys of two different record kinds in one line"
      let d ← declRec st key pv
      pure { st with file := { st.file with decls := st.file.decls.push (d, lineNo) } }
    else
      let some (ik, iv) := idx.head? | throw "missing key"
      let i ← asNat iv
      if nameKeys.contains key then
        unless ik == "in" do throw "keys of two different record kinds in one line"
        let e ← nameRec st key pv
        if st.nameIx.contains i then throw s!"name index {i} is already bound"
        let j := st.file.names.size
        pure { st with file := { st.file with names := st.file.names.push e },
                       nameIx := st.nameIx.insert i j }
      else if levelKeys.contains key then
        unless ik == "il" do throw "keys of two different record kinds in one line"
        let e ← levelRec st key pv
        if st.levelIx.contains i then throw s!"level index {i} is already bound"
        let j := st.file.levels.size
        pure { st with file := { st.file with levels := st.file.levels.push e },
                       levelIx := st.levelIx.insert i j }
      else
        unless ik == "ie" do throw "keys of two different record kinds in one line"
        let e ← exprRec st key pv
        if st.exprIx.contains i then throw s!"expression index {i} is already bound"
        let j := st.file.exprs.size
        pure { st with file := { st.file with exprs := st.file.exprs.push e },
                       exprIx := st.exprIx.insert i j }
  | _ => throw "keys of two different record kinds in one line"

def isBlank (b : ByteArray) : Bool := b.data.all isWs

/-- The line boundaries: `(start, stop)` byte ranges, without the
newline. A final range with no newline after it counts only when it is
not empty. -/
def lineRanges (b : ByteArray) : Array (Nat × Nat) := Id.run do
  let mut out : Array (Nat × Nat) := #[]
  let mut start := 0
  for i in [0:b.size] do
    if b.get! i == 10 then
      out := out.push (start, i)
      start := i + 1
  if start < b.size then out := out.push (start, b.size)
  return out

/-- The whole stream. An error names its line. -/
def parseBytes (b : ByteArray) : Except String File := do
  let mut st : St := {}
  let mut lineNo := 0
  for (s, e) in lineRanges b do
    lineNo := lineNo + 1
    let line := b.extract s e
    if isBlank line then throw s!"line {lineNo}: a blank line"
    let v ← match parseLine line with
      | .ok v => pure v
      | .error msg => throw s!"line {lineNo}: {msg}"
    let text := match String.fromUTF8? line with
      | some t => t
      | none => ""
    st ← match applyLine st lineNo text v with
      | .ok st' => pure st'
      | .error msg => throw s!"line {lineNo}: {msg}"
  return { st.file with nameIx := st.nameIx }

end Checker.Export
