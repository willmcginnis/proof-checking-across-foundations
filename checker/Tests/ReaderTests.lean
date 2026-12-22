/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the small checker. Test tooling, not part of the checker.
-/
import Checker

/-!
# Tests for the reader and the projection rewrite

`reader-tests [GOOD OUT]`. Two kinds of case.

**The reader**, on streams written here: keys read raw, unpaired
surrogate escapes, the header's value skipped by balance, `quot` kinds,
the nesting cap. Each is compared with con-leche's behaviour at commit
4d39834 as its scanner's code states it.

**Nat literals** (0.4.0, `litCases`): the reading `NatLit.natLitTerm`, the
reader's literal case, the front door, the large-literal guard.

**The literal pins** (0.4.1, `Pin.pinCases`):
three crafted files, each accepted by the core without the pins (the
control) and declined by them: `Nat.add := fun x y => x` with
`(1000 : Nat) = 0` (the Nat.add rule), `Nat.succ := fun x => x` beside a
`Nat` block without it with `(5 : Nat) = 0` (the basis rule),
`Nat.pow := fun x y => x` with `Nat.pow 2 3 = 2` (the Nat.pow rule, small
literals); small literals checked; a literal-free file not checked; Lean's
`Nat` the pinned basis, a bare one not; the rules' order; a redeclared
name of the rule's closure said at the end of its line (0.5.1, 0.5.2);
tables made
here; the closure, the budget, the quoting, the generated table.
`reader-tests --crafted DIR` writes the three crafted files into DIR.

**Reflexive blocks** (0.5.0, `reflCases`): the front door passes a
reflexive block and still declines `nested` and `mutual`.

**The swap mutation**, when a stream is given: `GOOD` is rewritten with
`Translate.run`'s test-only `swapField` (every projection takes another
field than it names), the trusted core checks the result and must reject
it, and the swapped stream is written to `OUT` for the kernels to check.

Each case prints `READER-TEST <name> pass|FAIL|DECLINED-PROVISIONAL
<detail>`; `DECLINED-PROVISIONAL` is a core decline where a reject is the
final expectation, which held until the core checked inductive blocks.
Exit 1 when a case fails, else 0.
-/

open Checker

namespace ReaderTests

def header : String :=
  "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"},\"format\":{\"version\":\"3.1.0\"}}}"

def stream (lines : List String) : ByteArray := ("\n".intercalate lines ++ "\n").toUTF8

def parse (lines : List String) : Except String Export.File := Export.parseBytes (stream lines)

def repeatStr (s : String) (n : Nat) : String := (List.replicate n s).foldl (· ++ ·) ""

def fffd : String := String.singleton (Char.ofNat 0xFFFD)

/-- A name line whose string's JSON body is `body`. -/
def nameLine (body : String) : String := "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"" ++ body ++ "\"}}"

/-- The string of name 1 in a stream holding one name line. -/
def nameOf (body : String) : Except String String := do
  let f ← parse [header, nameLine body]
  match (f.names[1]? : Option Export.NameEnt) with
  | some (Export.NameEnt.str _ s) => pure s
  | _ => throw "no string name at index 1"

inductive Want where
  | ok
  | err
  | str (s : String)

def outcome : Except String String → Want → Bool × String
  | Except.ok s, Want.str w => (s == w, s!"read {repr s}, want {repr w}")
  | Except.ok _, Want.ok => (true, "read")
  | Except.ok s, Want.err => (false, s!"read {repr s}, want an error")
  | Except.error e, Want.err => (true, s!"error: {e}")
  | Except.error e, _ => (false, s!"error: {e}")

def asRead (r : Except String Export.File) : Except String String := r.map fun _ => ""

def deepMeta (n : Nat) : String :=
  "{\"meta\":{\"x\":" ++ repeatStr "[" n ++ repeatStr "]" n ++ "}}"

def deepName (n : Nat) : String :=
  "{\"in\":1,\"str\":" ++ repeatStr "[" n ++ repeatStr "]" n ++ "}"

def quotLines (kind : String) : List String :=
  [header, "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Q\"}}", "{\"ie\":0,\"sort\":0}",
   "{\"quot\":{\"kind\":\"" ++ kind ++ "\",\"levelParams\":[],\"name\":1,\"type\":0}}"]

def lineOk (s : String) : Except String String := (Json.parseLine s.toUTF8).map fun _ => ""

/-- The reader cases: (name, result, expectation). -/
def readerCases : List (String × Except String String × Want) :=
  [ ("key-with-escape", asRead (parse [header, "{\"in\":1,\"st\\u0072\":{\"pre\":0,\"str\":\"x\"}}"]), .err),
    ("key-with-escaped-quote", asRead (parse [header, "{\"in\":1,\"s\\\"\":{\"pre\":0,\"str\":\"x\"}}"]), .err),
    ("key-with-control-byte", asRead (parse [header, "{\"in\":1,\"s\x01tr\":{\"pre\":0,\"str\":\"x\"}}"]), .err),
    ("key-plain", asRead (parse [header, nameLine "x"]), .ok),
    ("string-value-escapes-still-decoded", nameOf "a\\u0062c", .str "abc"),
    ("surrogate-pair", nameOf "\\uD83D\\uDE00", .str (String.singleton (Char.ofNat 0x1F600))),
    ("surrogate-lone-high", nameOf "a\\uD800b", .str ("a" ++ fffd ++ "b")),
    ("surrogate-lone-low", nameOf "a\\uDC00b", .str ("a" ++ fffd ++ "b")),
    ("surrogate-high-then-ascii-escape", nameOf "\\uD800\\u0041", .str (fffd ++ "A")),
    ("surrogate-high-then-high-then-low", nameOf "\\uD800\\uD83D\\uDE00",
      .str (fffd ++ String.singleton (Char.ofNat 0x1F600))),
    ("surrogate-high-at-end", nameOf "\\uD800", .str fffd),
    ("surrogate-high-then-simple-escape", nameOf "\\uD800\\n", .str (fffd ++ "\n")),
    ("surrogate-high-then-bad-escape", nameOf "\\uD800\\uDZ00", .err),
    ("meta-loose-duplicate-keys-bad-escape-mixed-brackets",
      asRead (parse ["{\"meta\":{\"a\":1,\"a\":2,\"s\":\"\\q\",\"n\":[{]}}}", nameLine "x"]), .ok),
    ("meta-loose-but-line-unclosed",
      asRead (parse ["{\"meta\":{\"n\":[{]}}", nameLine "x"]), .err),
    ("meta-100000-deep", asRead (parse [deepMeta 100000, nameLine "x"]), .ok),
    ("meta-array", asRead (parse ["{\"meta\":[1]}", nameLine "x"]), .err),
    ("meta-string", asRead (parse ["{\"meta\":\"x\"}", nameLine "x"]), .err),
    ("meta-unbalanced", asRead (parse ["{\"meta\":{\"a\":[}", nameLine "x"]), .err),
    ("meta-control-byte-in-string", asRead (parse ["{\"meta\":{\"a\":\"x\x01\"}}", nameLine "x"]), .err),
    ("meta-only-on-line-1", asRead (parse [header, header]), .err),
    ("line-1-must-be-meta", asRead (parse [nameLine "x"]), .err),
    ("quot-kind-type", asRead (Export.parseBytes (stream (quotLines "type"))), .ok),
    ("quot-kind-ctor", asRead (Export.parseBytes (stream (quotLines "ctor"))), .ok),
    ("quot-kind-lift", asRead (Export.parseBytes (stream (quotLines "lift"))), .ok),
    ("quot-kind-ind", asRead (Export.parseBytes (stream (quotLines "ind"))), .ok),
    ("quot-kind-other", asRead (Export.parseBytes (stream (quotLines "mk"))), .err),
    ("nesting-at-cap", lineOk (repeatStr "[" Json.nestCap ++ repeatStr "]" Json.nestCap), .ok),
    ("nesting-above-cap", lineOk (repeatStr "[" (Json.nestCap + 1) ++ repeatStr "]" (Json.nestCap + 1)), .err),
    ("nesting-100000-deep-in-a-record", asRead (parse [header, deepName 100000]), .err) ]

def line (name : String) (verdict : String) (detail : String) : String :=
  s!"READER-TEST {name} {verdict} {detail}"

/-! ## 0.4.0: Nat literals

The reading (`NatLit.natLitTerm`), what it denotes when `Nat.zero`,
`Nat.succ`, `Nat.add`, `Nat.mul` are read as zero, successor, addition and
multiplication (`denote`, written here independently of the reader), the
reader's literal case, the front door no longer declining `natLit` (still
`strLit`), and the large-literal guard's line. -/

open Fragment in
/-- The value a term over `Nat.zero`, `Nat.succ`, `Nat.add`, `Nat.mul`
(at no levels) stands for; `none` on any other term. -/
def denote : Fragment.Expr → Option Nat
  | .const "Nat.zero" [] => some 0
  | .app (.const "Nat.succ" []) a => (denote a).map (· + 1)
  | .app (.app (.const "Nat.add" []) a) b => do pure ((← denote a) + (← denote b))
  | .app (.app (.const "Nat.mul" []) a) b => do pure ((← denote a) * (← denote b))
  | _ => none

open Fragment in
/-- Does the term name the constant `c`? -/
def namesConst (c : String) : Fragment.Expr → Bool
  | .const c' _ => c' == c
  | .app f a => namesConst c f || namesConst c a
  | .lam A b => namesConst c A || namesConst c b
  | .pi A B => namesConst c A || namesConst c B
  | .letE T v b => namesConst c T || namesConst c v || namesConst c b
  | _ => false

def succN : Nat → Fragment.Expr
  | 0 => .const "Nat.zero" []
  | k + 1 => .app (.const "Nat.succ" []) (succN k)

/-- A file with the given names (index 1 onward), expressions and
declaration records (line numbers 1 onward). -/
def mkFile (names : List Export.NameEnt) (exprs : List Export.ExprEnt) (decls : List Export.DeclEnt) :
    Export.File :=
  { names := #[Export.NameEnt.anon] ++ names.toArray,
    exprs := exprs.toArray,
    decls := (decls.zip (List.range decls.length)).toArray.map fun (d, i) => (d, i + 1) }

/-- A definition record named by name index `n`, its type and value expression `t`, `v`. -/
def defRec (n t v : Nat) : Export.DeclEnt := .defnD ⟨n, [], t⟩ v none "safe" none

-- names: 1 Nat, 2 Nat.add, 3 Nat.mul, 4 X, 5 Y; exprs: 0 Sort 0, 1 the literal 300, 2 the literal 7,
-- 3 an application above the literal 300
def litExprs : List Export.ExprEnt := [.sort 0, .natVal 300, .natVal 7, .app 0 1]
def litNames : List Export.NameEnt := [.str 0 "Nat", .str 1 "add", .str 1 "mul", .str 0 "X", .str 0 "Y"]

def guardOf (decls : List Export.DeclEnt) : Option String :=
  let f := mkFile litNames litExprs decls
  Read.largeLitGuard f (Read.nameStrings f.names).1

def guardLine (missing decl : String) : String :=
  s!"DECLINED: a Nat literal above 256 is read with Nat.add and Nat.mul, and {missing} is not declared before {decl}"

def termOfLit (n : Nat) : Option Fragment.Expr :=
  let f := mkFile [] [.natVal n] []
  let (names, _) := Read.nameStrings f.names
  let lv := Read.levelTerms names f.levels
  (Read.exprTerms names lv f.exprs (Read.hasProj f.exprs)).getD 0 none

/-- The literal cases: (name, passed, detail). -/
def litCases : List (String × Bool × String) :=
  let vals := [0, 1, 2, 255, 256, 257, 258, 513, 2047, 55296, 57343, 65535, 262144, 1114112, 2 ^ 32, 2 ^ 64 + 5]
  let bad := vals.filter fun n => denote (NatLit.natLitTerm n) != some n
  let ex257 : Fragment.Expr := .app (.app (.const "Nat.add" [])
    (.app (.app (.const "Nat.mul" []) (succN 257)) (succN 1))) (succN 0)
  let smallNoAdd := (List.range 257).all fun n => !namesConst "Nat.add" (NatLit.natLitTerm n) &&
    !namesConst "Nat.mul" (NatLit.natLitTerm n) && NatLit.natLitTerm n == succN n
  let withNat := mkFile [] [.natVal 3] []
  let withStr := mkFile [] [.strVal "s"] []
  [ ("natlit-denotes-the-literal", bad.isEmpty, s!"{vals.length} values; denote (natLitTerm n) != n for: {bad}"),
    ("natlit-0-is-Nat.zero", NatLit.natLitTerm 0 == .const "Nat.zero" [], "natLitTerm 0"),
    ("natlit-1-is-succ-zero", NatLit.natLitTerm 1 == .app (.const "Nat.succ" []) (.const "Nat.zero" []), "natLitTerm 1"),
    ("natlit-257-exact-term", NatLit.natLitTerm 257 == ex257, "Nat.add (Nat.mul (succ^257 0) (succ 0)) 0"),
    ("natlit-0-to-256-succ-chains-only", smallNoAdd, "natLitTerm n = succ^n zero, no Nat.add, no Nat.mul, for n <= 256"),
    ("natlit-300-names-add-and-mul",
      namesConst "Nat.add" (NatLit.natLitTerm 300) && namesConst "Nat.mul" (NatLit.natLitTerm 300), "natLitTerm 300"),
    ("reader-reads-a-literal-as-natLitTerm", termOfLit 42 == some (NatLit.natLitTerm 42) &&
      termOfLit 1114112 == some (NatLit.natLitTerm 1114112), "Read.exprTerms on a natVal node"),
    ("front-door-passes-natLit", Filter.reasons withNat == [], s!"reasons {Filter.reasons withNat}"),
    ("front-door-still-declines-strLit", Filter.reasons withStr == ["strLit"], s!"reasons {Filter.reasons withStr}"),
    ("guard-declines-large-literal-without-Nat.add",
      guardOf [defRec 4 0 3] == some (guardLine "Nat.add" "X"), s!"{guardOf [defRec 4 0 3]}"),
    ("guard-names-Nat.mul-when-only-Nat.add-is-declared",
      guardOf [defRec 2 0 0, defRec 4 0 3] == some (guardLine "Nat.mul" "X"), s!"{guardOf [defRec 2 0 0, defRec 4 0 3]}"),
    ("guard-passes-when-both-are-declared-earlier",
      guardOf [defRec 2 0 0, defRec 3 0 0, defRec 4 0 3] == none, s!"{guardOf [defRec 2 0 0, defRec 3 0 0, defRec 4 0 3]}"),
    ("guard-a-later-declaration-does-not-count",
      guardOf [defRec 4 0 3, defRec 2 0 0, defRec 3 0 0] == some (guardLine "Nat.add" "X"),
      s!"{guardOf [defRec 4 0 3, defRec 2 0 0, defRec 3 0 0]}"),
    ("guard-ignores-small-literals", guardOf [defRec 5 0 2] == none, s!"{guardOf [defRec 5 0 2]}"),
    ("guard-reads-the-type-too", guardOf [defRec 5 3 0] == some (guardLine "Nat.add" "Y"), s!"{guardOf [defRec 5 3 0]}") ]

/-! ## 0.4.1: the literal pins

Since 0.4.0 a Nat literal is read with the file's own `Nat.zero`, `Nat.succ` (and, above 256,
`Nat.add`, `Nat.mul`), where Lean's kernel reads a numeral and computes a fixed list of `Nat`
operations natively by name: a file defining `Nat.add := fun x y => x` made `(1000 : Nat) = 0`
acceptable by `Eq.refl 0`. Since 0.4.1 a file with any Nat literal is
declined unless its `Nat` (the closure of `Nat.zero` and `Nat.succ`) is the pinned basis and every
operation of `NatArith.natOpNames` it declares has a pinned closure (`NatArith.lean`,
`NatPin.lean`). The streams below are written by the same small writer as proved-core 0.5.0's
`ProvedCoreTests/WidenLitTests.lean` (copied: `Checker.Emit` over fragment terms with literal
leaves; the blocks are the fragment's own generated `IndSpec` terms), so the three crafted files are
the same bytes in both programs' tests (`reader-tests --crafted DIR` writes them;
this project's unpublished build script compares the two programs' copies). `readSteps` is
`Main.readFile`'s steps on bytes up to the translation; the pins (`NatArith.pinDecline?`) are what
`Main.readFile` calls next, and the binary's lines on the crafted files are checked by
that script. -/

namespace Pin

open Fragment

/-! ## A small stream writer (test-only): fragment terms with literal leaves, through `Checker.Emit` -/

/-- A term to write: a fragment term, a Nat or String literal, or a node over terms to write. -/
inductive WSrc where
  | t (e : Expr)
  | lit (n : Nat)
  | str (s : String)
  | app (f a : WSrc)
  | lam (A b : WSrc)
  | pi (A B : WSrc)

structure Tb where
  names : Array Export.NameEnt := #[.anon]
  rendered : Array String := #[""]
  levels : Array Export.LevelEnt := #[.zero]
  exprs : Array Export.ExprEnt := #[]
  decls : Array Export.DeclEnt := #[]

abbrev TbM := StateM Tb

/-- A dotted name's index, its components added as needed. -/
def nameId (s : String) : TbM Nat := do
  if s.isEmpty then return 0
  let mut pre := 0
  let mut full := ""
  for comp in s.splitOn "." do
    full := if full.isEmpty then comp else full ++ "." ++ comp
    let tb ← get
    match tb.rendered.findIdx? (· == full) with
    | some i => pre := i
    | none =>
      set { tb with names := tb.names.push (.str pre comp), rendered := tb.rendered.push full }
      pre := tb.names.size
  return pre

def pushLevel (e : Export.LevelEnt) : TbM Nat := modifyGet fun tb =>
  match tb.levels.findIdx? (· == e) with
  | some i => (i, tb)
  | none => (tb.levels.size, { tb with levels := tb.levels.push e })

def levelId : Level → TbM Nat
  | .zero => pure 0
  | .succ l => do pushLevel (.succ (← levelId l))
  | .max a b => do pushLevel (.max (← levelId a) (← levelId b))
  | .imax a b => do pushLevel (.imax (← levelId a) (← levelId b))
  | .param n => do pushLevel (.param (← nameId n))

def pushExpr (e : Export.ExprEnt) : TbM Nat := modifyGet fun tb =>
  match tb.exprs.findIdx? (· == e) with
  | some i => (i, tb)
  | none => (tb.exprs.size, { tb with exprs := tb.exprs.push e })

def exprId : Expr → TbM Nat
  | .bvar i => pushExpr (.bvar i)
  | .sort l => do pushExpr (.sort (← levelId l))
  | .const c ls => do pushExpr (.const (← nameId c) (← ls.mapM levelId))
  | .app f a => do pushExpr (.app (← exprId f) (← exprId a))
  | .lam A b => do pushExpr (.lam 0 .default (← exprId A) (← exprId b))
  | .pi A B => do pushExpr (.forallE 0 .default (← exprId A) (← exprId B))
  | .letE T v b => do pushExpr (.letE 0 false (← exprId T) (← exprId v) (← exprId b))

def srcId : WSrc → TbM Nat
  | .t e => exprId e
  | .lit n => pushExpr (.natVal n)
  | .str s => pushExpr (.strVal s)
  | .app f a => do pushExpr (.app (← srcId f) (← srcId a))
  | .lam A b => do pushExpr (.lam 0 .default (← srcId A) (← srcId b))
  | .pi A B => do pushExpr (.forallE 0 .default (← srcId A) (← srcId B))

def mkCV (n : Name) (lps : List Name) (ty : WSrc) : TbM Export.CV := do
  let ni ← nameId n
  let ls ← lps.mapM nameId
  let ti ← srcId ty
  pure ⟨ni, ls, ti⟩

def addDecl (d : Export.DeclEnt) : TbM Unit := modify fun tb => { tb with decls := tb.decls.push d }

def wDefn (n : Name) (ty v : WSrc) : TbM Unit := do
  let c ← mkCV n [] ty
  let vi ← srcId v
  addDecl (.defnD c vi (some (.regular 1)) "safe" none)

def wThm (n : Name) (ty v : WSrc) : TbM Unit := do
  let c ← mkCV n [] ty
  let vi ← srcId v
  addDecl (.thmD c vi none)

/-- A single inductive block from the fragment's specification: former, constructors and
recursor (with its rules) exactly as the fragment generates them. -/
def wBlock (S : IndSpec) (isRec : Bool) : TbM Unit := do
  let np := S.params.length
  let ni := S.indices.length
  let t ← mkCV S.name S.lparams (.t S.indType)
  let ctorNames ← S.ctors.mapM fun c => nameId c.name
  let cts ← S.ctors.mapM fun c => do
    let cc ← mkCV c.name S.lparams (.t (S.ctorType c))
    let ct : Export.IndCtor :=
      { cv := cc, cidx := none, induct := none, isUnsafe := false,
        numFields := c.fields.length, numParams := np }
    pure ct
  let r ← mkCV S.recName S.recLparams (.t S.recType)
  let rules ← S.rules.mapM fun ru => do
    let ci ← nameId ru.ctor
    let ri ← srcId (.t ru.rhs)
    pure ({ ctor := ci, nfields := ru.nfields, rhs := ri } : Export.RecRule)
  let ty : Export.IndType :=
    { cv := t, all := none, ctors := ctorNames, isRec := isRec, isReflexive := false,
      isUnsafe := false, numIndices := ni, numNested := 0, numParams := np }
  let rc : Export.IndRec :=
    { cv := r, all := none, isUnsafe := false, k := S.isK, numIndices := ni,
      numMinors := S.ctors.length, numMotives := 1, numParams := np, rules := rules }
  let b : Export.IndBlock :=
    { all := none, isUnsafe := none, types := [ty], ctors := cts, recs := [rc] }
  addDecl (.indD b)

def streamHeader : String :=
  "{\"meta\":{\"exporter\":{\"name\":\"widen-lit-tests\",\"version\":\"0.1.0\"},\"format\":{\"version\":\"3.1.0\"}}}"

/-- The stream's bytes. -/
def renderStream (m : TbM Unit) : ByteArray :=
  let tb := (Id.run (m.run {})).2
  let ls := Emit.lines (some streamHeader) tb.names {} tb.levels tb.exprs tb.decls
  ("\n".intercalate ls.toList ++ "\n").toUTF8

/-- `wDefn` with the `all` field Lean's exporter writes. -/
def wDefnL (n : Name) (ty v : WSrc) : TbM Unit := do
  let c ← mkCV n [] ty
  let vi ← srcId v
  addDecl (.defnD c vi (some (.regular 1)) "safe" (some [c.name]))

/-- `wThm` with the `all` field. -/
def wThmL (n : Name) (ty v : WSrc) : TbM Unit := do
  let c ← mkCV n [] ty
  let vi ← srcId v
  addDecl (.thmD c vi (some [c.name]))

/-- `wBlock` with the fields Lean's exporter writes: `all` on the former and the recursor, each
constructor's `cidx` and `induct`. -/
def wBlockL (S : IndSpec) (isRec : Bool) : TbM Unit := do
  let np := S.params.length
  let ni := S.indices.length
  let t ← mkCV S.name S.lparams (.t S.indType)
  let ctorNames ← S.ctors.mapM fun c => nameId c.name
  let cts ← (S.ctors.zip (List.range S.ctors.length)).mapM fun (c, i) => do
    let cc ← mkCV c.name S.lparams (.t (S.ctorType c))
    let ct : Export.IndCtor :=
      { cv := cc, cidx := some i, induct := some t.name, isUnsafe := false,
        numFields := c.fields.length, numParams := np }
    pure ct
  let r ← mkCV S.recName S.recLparams (.t S.recType)
  let rules ← S.rules.mapM fun ru => do
    let ci ← nameId ru.ctor
    let ri ← srcId (.t ru.rhs)
    pure ({ ctor := ci, nfields := ru.nfields, rhs := ri } : Export.RecRule)
  let ty : Export.IndType :=
    { cv := t, all := some [t.name], ctors := ctorNames, isRec := isRec, isReflexive := false,
      isUnsafe := false, numIndices := ni, numNested := 0, numParams := np }
  let rc : Export.IndRec :=
    { cv := r, all := some [t.name], isUnsafe := false, k := S.isK, numIndices := ni,
      numMinors := S.ctors.length, numMotives := 1, numParams := np, rules := rules }
  let b : Export.IndBlock :=
    { all := none, isUnsafe := none, types := [ty], ctors := cts, recs := [rc] }
  addDecl (.indD b)

/-! ## Nat, Nat.add, Nat.mul, Eq -/

def natE : Expr := .const "Nat" []

def specNat : IndSpec :=
  { name := "Nat", lparams := [], params := [], indices := [], sort := .succ .zero,
    ctors := [⟨"Nat.zero", [], []⟩, ⟨"Nat.succ", [.reflexive [] []], []⟩], recName := "Nat.rec",
    large := true, elim := "u" }

/-- `Nat` whose second constructor is `Nat.next`, not `Nat.succ`. -/
def specNatNext : IndSpec :=
  { name := "Nat", lparams := [], params := [], indices := [], sort := .succ .zero,
    ctors := [⟨"Nat.zero", [], []⟩, ⟨"Nat.next", [.reflexive [] []], []⟩], recName := "Nat.rec",
    large := true, elim := "u" }

/-- Lean's own `Eq.{u_1} {α : Sort u_1} (a : α) : α → Prop` (its recursor `Eq.rec.{u, u_1}`). -/
def specEqLean : IndSpec :=
  { name := "Eq", lparams := ["u_1"], params := [.bvar 0, .sort (.param "u_1")], indices := [.bvar 1],
    sort := .zero, ctors := [⟨"Eq.refl", [], [.bvar 0]⟩], recName := "Eq.rec", large := true, elim := "u" }

/-- `fun n m => Nat.rec.{1} (fun _ => Nat) n (fun _ ih => Nat.succ ih) m` -/
def natAddVal : Expr :=
  .lam natE (.lam natE (Expr.mkAppN (.const "Nat.rec" [.succ .zero])
    [.lam natE natE, .bvar 1, .lam natE (.lam natE (.app (.const "Nat.succ" []) (.bvar 0))), .bvar 0]))

/-- `fun n m => Nat.rec.{1} (fun _ => Nat) Nat.zero (fun _ ih => Nat.add ih n) m` -/
def natMulVal : Expr :=
  .lam natE (.lam natE (Expr.mkAppN (.const "Nat.rec" [.succ .zero])
    [.lam natE natE, .const "Nat.zero" [],
     .lam natE (.lam natE (Expr.mkAppN (.const "Nat.add" []) [.bvar 0, .bvar 3])), .bvar 0]))

/-- `fun x y => x`: a nonstandard `Nat.add` (or `Nat.pow`). -/
def natAddFirstVal : Expr := .lam natE (.lam natE (.bvar 1))

def natBinTy : WSrc := .t (.pi natE (.pi natE natE))

/-- `Nat` as Lean's exporter writes it. -/
def natBlock : TbM Unit := wBlockL specNat true
/-- `Nat` without the records' `cidx`, `induct` and `all` claims. -/
def natBlockBare : TbM Unit := wBlock specNat true
def natAdd : TbM Unit := wDefn "Nat.add" natBinTy (.t natAddVal)
def natMul : TbM Unit := wDefn "Nat.mul" natBinTy (.t natMulVal)

/-- `@Eq.{1} Nat a b` -/
def eqL (a b : WSrc) : WSrc := .app (.app (.app (.t (.const "Eq" [.succ .zero])) (.t natE)) a) b
/-- `@Eq.refl.{1} Nat a` -/
def reflL (a : WSrc) : WSrc := .app (.app (.t (.const "Eq.refl" [.succ .zero])) (.t natE)) a
def addS (a b : WSrc) : WSrc := .app (.app (.t (.const "Nat.add" [])) a) b

/-! ## The crafted files (the same bytes as proved-core's) -/

/-- The crafted streams' header: lean4export 3.1's, naming the Lean version the pinned definitions
come from (nanoda reads the `lean` field). -/
def craftedHeader : String :=
  "{\"meta\":{\"exporter\":{\"name\":\"widen-lit-tests\",\"version\":\"0.2.0\"},\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":\"5045d0056413266e57c625dcd7c365b10e377c52\",\"version\":\"4.34.1\"}}}"

/-- `renderStream` with `craftedHeader`. -/
def renderCrafted (m : TbM Unit) : ByteArray :=
  let tb := (Id.run (m.run {})).2
  let ls := Emit.lines (some craftedHeader) tb.names {} tb.levels tb.exprs tb.decls
  ("\n".intercalate ls.toList ++ "\n").toUTF8

/-- Crafted file 1 (the operation rule): Lean's `Nat`, `Nat.add := fun x y => x`, a
standard-shaped `Nat.mul`, Lean's `Eq`, `theorem t : (1000 : Nat) = 0 := Eq.refl 0`. -/
def fileCrafted : ByteArray := renderCrafted do
  wBlockL specNat true
  wDefnL "Nat.add" natBinTy (.t natAddFirstVal)
  wDefnL "Nat.mul" natBinTy (.t natMulVal)
  wBlockL specEqLean false
  wThmL "t" (eqL (.lit 1000) (.lit 0)) (reflL (.lit 0))

/-- Crafted file 2 (the basis rule): `Nat` with constructors `Nat.zero` and `Nat.next`,
`Nat.succ := fun x => x`, Lean's `Eq`, `theorem t : (5 : Nat) = 0 := Eq.refl 0`. -/
def fileCraftedSucc : ByteArray := renderCrafted do
  wBlockL specNatNext true
  wDefnL "Nat.succ" (.t (.pi natE natE)) (.t (.lam natE (.bvar 0)))
  wBlockL specEqLean false
  wThmL "t" (eqL (.lit 5) (.lit 0)) (reflL (.lit 0))

/-- Crafted file 3 (the operation rule, small literals): Lean's `Nat`, `Nat.pow := fun x y => x`,
Lean's `Eq`, `theorem t : Nat.pow 2 3 = 2 := Eq.refl 2`. -/
def fileCraftedPow : ByteArray := renderCrafted do
  wBlockL specNat true
  wDefnL "Nat.pow" natBinTy (.t natAddFirstVal)
  wBlockL specEqLean false
  wThmL "t" (eqL (.app (.app (.t (.const "Nat.pow" [])) (.lit 2)) (.lit 3)) (.lit 2)) (reflL (.lit 2))

/-- The three crafted streams, by file name (`reader-tests --crafted DIR` writes them). -/
def craftedFiles : List (String × ByteArray) :=
  [("nat-add-first-1000-eq-0.ndjson", fileCrafted),
   ("nat-succ-identity-5-eq-0.ndjson", fileCraftedSucc),
   ("nat-pow-first-2-pow-3-eq-2.ndjson", fileCraftedPow)]

/-! ## More streams -/

/-- `Nat.add := fun x y => x`, small literals only: `theorem t : Nat.add 2 2 = 2 := Eq.refl 2`. -/
def fileCraftedSmall : ByteArray := renderCrafted do
  wBlockL specNat true
  wDefnL "Nat.add" natBinTy (.t natAddFirstVal)
  wBlockL specEqLean false
  wThmL "t" (eqL (addS (.lit 2) (.lit 2)) (.lit 2)) (reflL (.lit 2))

/-- No literal, the same nonstandard `Nat.add` (2 as a `Nat.succ` chain). -/
def fileNoLitAddFirst : ByteArray := renderCrafted do
  wBlockL specNat true
  wDefnL "Nat.add" natBinTy (.t natAddFirstVal)
  wBlockL specEqLean false
  wThmL "t" (eqL (addS (.t (succN 2)) (.t (succN 2))) (.t (succN 2))) (reflL (.t (succN 2)))

/-- Lean's `Nat` and a literal 2, no operation. -/
def fileTwo : ByteArray := renderStream do natBlock; wDefn "two" (.t natE) (.lit 2)

/-- A `Nat` without Lean's record claims and a literal 2. -/
def fileBareNat : ByteArray := renderStream do natBlockBare; wDefn "two" (.t natE) (.lit 2)

/-- `Nat.sub` declared before `Nat.add`, both nonstandard, a literal 2. -/
def fileTwoOps : ByteArray := renderStream do
  natBlock
  wDefn "Nat.sub" natBinTy (.t natAddFirstVal)
  wDefn "Nat.add" natBinTy (.t natAddFirstVal)
  wDefn "two" (.t natE) (.lit 2)

/-- (0.5.1; 0.5.2) A literal, a nonstandard `Nat.add`, and two names declared twice that neither rule's closure holds: `d1`
and `d2`, before anything `again` declares twice. `nat` writes the `Nat` block. -/
def fileRedeclared (nat : TbM Unit) (again : TbM Unit := pure ()) : ByteArray := renderStream do
  nat
  wDefn "d1" (.t natE) (.lit 2)
  wDefn "d2" (.t natE) (.lit 2)
  wDefn "Nat.add" natBinTy (.t natAddFirstVal)
  wDefn "d2" (.t natE) (.lit 2)
  wDefn "d1" (.t natE) (.lit 2)
  again

/-- Hand-written, standard-shaped `Nat.add` and `Nat.mul`, declared before a literal 300. -/
def fileBigOk : ByteArray := renderStream do natBlock; natAdd; natMul; wDefn "big" (.t natE) (.lit 300)

/-- For the closure: `X` names nothing of `Nat.add`'s, `big` holds a literal above 256. -/
def fileClosure : ByteArray := renderStream do
  natBlock; wDefn "X" (.t natE) (.t (.const "Nat.zero" [])); natAdd; natMul; wDefn "big" (.t natE) (.lit 300)

/-- `Main.readFile`'s steps on bytes up to the translation: parse, front door, name clash, the
large-literal guard, the projection rewrite (no pins). -/
def readSteps (b : ByteArray) : Except String (Export.File × Except Translate.Failure Translate.Result) := do
  let f ← Export.parseBytes b
  let rs := Filter.reasons f
  unless rs.isEmpty do
    throw s!"DECLINED: outside the supported part: {" ".intercalate rs}"
  let (names, clash) := Read.nameStrings f.names
  if let some (s, _, _) := clash then
    throw s!"DECLINED: two different names both render as {s}"
  if let some line := Read.largeLitGuard f names then
    throw line
  pure (f, Translate.run f names)

/-- The trusted core's exit code and first line on the translated declarations (no pins). -/
def coreVerdict (b : ByteArray) : UInt32 × String :=
  match readSteps b with
  | .ok (_, .ok r) =>
    let s := Check.summarize (Check.runDecls r.decls 20000000) false
    (s.code, s.first)
  | .ok (_, .error fl) => (2, s!"(translation failed) {fl.msg}")
  | .error e => (99, s!"(not read) {e}")

/-- What `Main.readFile` does after the translation: the pins' line, if they decline. -/
def pinOf (b : ByteArray) : Option (Option String) :=
  match readSteps b with
  | .ok (f, tr) => some (NatArith.pinDecline? f tr)
  | .error _ => none

def declsOf (b : ByteArray) : Array Translate.FDecl :=
  match readSteps b with
  | .ok (_, .ok r) => r.decls
  | _ => #[]

def textOf (roots : List Name) (b : ByteArray) : String :=
  (NatArith.natClosureTextUpTo 100000000 roots (declsOf b)).getD ""

def textLines (t : String) : List String := (t.splitOn "\n").filter (· ≠ "")

def opLine (op : Name) : String := NatArith.natOpLine op

/-- The pin cases: (name, passed, detail). -/
def pinCases : List (String × Bool × String) :=
  let basis := NatPin.natBasisPins
  let ops := NatPin.natOpPins
  let addVs := (ops.lookup "Nat.add").getD []
  let closure := textOf ["Nat.add", "Nat.mul"] fileClosure
  let closureDs := declsOf fileClosure
  let craftedDs := declsOf fileCrafted
  let ownBasis := textOf NatArith.natBasisRoots fileCrafted
  let ownAdd := textOf ["Nat.add"] fileCrafted
  let ownMul := textOf ["Nat.mul"] fileCrafted
  [ ("pin-crafted-add-control-accepted-without-the-pins", (coreVerdict fileCrafted).1 == 0,
      s!"core without the pins: {coreVerdict fileCrafted} (want exit 0: the hole)"),
    ("pin-crafted-add-declined", pinOf fileCrafted == some (some (opLine "Nat.add")), s!"{pinOf fileCrafted}"),
    ("pin-crafted-succ-control-accepted-without-the-pins", (coreVerdict fileCraftedSucc).1 == 0,
      s!"core without the pins: {coreVerdict fileCraftedSucc} (want exit 0: the hole)"),
    ("pin-crafted-succ-declined-by-the-basis-rule", pinOf fileCraftedSucc == some (some NatArith.natBasisLine),
      s!"{pinOf fileCraftedSucc}"),
    ("pin-crafted-pow-control-accepted-without-the-pins", (coreVerdict fileCraftedPow).1 == 0,
      s!"core without the pins: {coreVerdict fileCraftedPow} (want exit 0: the hole)"),
    ("pin-crafted-pow-declined", pinOf fileCraftedPow == some (some (opLine "Nat.pow")), s!"{pinOf fileCraftedPow}"),
    ("pin-small-literals-add-first-declined",
      pinOf fileCraftedSmall == some (some (opLine "Nat.add")) && (coreVerdict fileCraftedSmall).1 == 0,
      s!"pin {pinOf fileCraftedSmall}; core without the pins {coreVerdict fileCraftedSmall}"),
    ("pin-literal-free-add-first-not-checked",
      pinOf fileNoLitAddFirst == some none && (coreVerdict fileNoLitAddFirst).1 == 0,
      s!"pin {pinOf fileNoLitAddFirst}; core {coreVerdict fileNoLitAddFirst}"),
    ("pin-lean-nat-small-literal-not-declined", pinOf fileTwo == some none && (coreVerdict fileTwo).1 == 0,
      s!"pin {pinOf fileTwo}; core {coreVerdict fileTwo}"),
    ("pin-lean-nat-is-the-pinned-basis", basis.contains (textOf NatArith.natBasisRoots fileTwo),
      s!"{(textOf NatArith.natBasisRoots fileTwo).length} characters"),
    ("pin-bare-nat-declined-by-the-basis-rule",
      pinOf fileBareNat == some (some NatArith.natBasisLine) && (coreVerdict fileBareNat).1 == 0,
      s!"pin {pinOf fileBareNat}; core without the pins {coreVerdict fileBareNat}"),
    ("pin-order-Nat.add-before-Nat.sub", pinOf fileTwoOps == some (some (opLine "Nat.add")), s!"{pinOf fileTwoOps}"),
    ("pin-redeclared-name-said-after-the-Nat.add-line",
      pinOf (fileRedeclared natBlock (wDefn "Nat.add" natBinTy (.t natAddFirstVal))) ==
        some (some ("DECLINED: Nat literals are read only beside Lean's own Nat operations, and the file's Nat.add " ++
          "(with the declarations it uses) is not a pinned one; the file also declares Nat.add more than once")),
      s!"{pinOf (fileRedeclared natBlock (wDefn "Nat.add" natBinTy (.t natAddFirstVal)))}"),
    ("pin-redeclared-name-said-after-the-basis-line", pinOf (fileRedeclared natBlock natBlock) ==
        some (some ("DECLINED: Nat literals are read as Nat.zero and Nat.succ, and the file's Nat is not the pinned " ++
          "basis; the file also declares Nat more than once")),
      s!"{pinOf (fileRedeclared natBlock natBlock)}"),
    ("pin-names-redeclared-outside-the-closure-not-said", pinOf (fileRedeclared natBlock) == some (some (opLine "Nat.add")) &&
        pinOf (fileRedeclared natBlockBare) == some (some NatArith.natBasisLine) &&
        NatArith.redeclaredName? (declsOf (fileRedeclared natBlock)) == some "d1",
      s!"{pinOf (fileRedeclared natBlock)}; {pinOf (fileRedeclared natBlockBare)}"),
    ("pin-no-redeclared-name-nothing-added", NatArith.redeclaredName? (declsOf fileTwoOps) == none &&
        NatArith.redeclaredNote ["Nat.add"] (declsOf fileTwoOps) == "", "no name declared twice"),
    ("pin-hand-written-add-mul-declined",
      pinOf fileBigOk == some (some (opLine "Nat.add")) && (coreVerdict fileBigOk).1 == 0,
      s!"pin {pinOf fileBigOk}; core without the pins {coreVerdict fileBigOk}"),
    ("pin-own-table-passes", ownBasis ≠ "" && ownAdd ≠ "" && ownMul ≠ "" &&
        NatArith.natPinsDecline [ownBasis] [("Nat.add", [ownAdd]), ("Nat.mul", [ownMul])] craftedDs == none,
      "a table of the file's own texts"),
    ("pin-own-table-swapped-variants-decline",
      NatArith.natPinsDecline [ownBasis] [("Nat.add", [ownMul]), ("Nat.mul", [ownAdd])] craftedDs ==
        some (opLine "Nat.add"), "Nat.add's and Nat.mul's variants swapped"),
    ("pin-own-table-no-variant-declines",
      NatArith.natPinsDecline [ownBasis] [("Nat.add", []), ("Nat.mul", [ownMul])] craftedDs ==
        some (opLine "Nat.add"), "Nat.add with no variant"),
    ("pin-own-table-basis-first",
      NatArith.natPinsDecline [ownAdd] [("Nat.add", [ownAdd]), ("Nat.mul", [ownMul])] craftedDs ==
        some NatArith.natBasisLine, "a wrong basis"),
    ("pin-closure-block-add-mul-only", (textLines closure).length == 3 &&
        ((textLines closure).headD "").startsWith "(induct (types (type \"Nat\" (names) " &&
        ((textLines closure).getD 1 "").startsWith "(defn \"Nat.add\" " &&
        ((textLines closure).getD 2 "").startsWith "(defn \"Nat.mul\" ",
      s!"{(textLines closure).length} lines"),
    ("pin-budget-0-none", NatArith.natClosureTextUpTo 0 ["Nat.add"] closureDs == none, "budget 0"),
    ("pin-budget-text-length-enough", closure ≠ "" &&
        NatArith.natClosureTextUpTo closure.length ["Nat.add", "Nat.mul"] closureDs == some closure,
      s!"budget {closure.length}"),
    ("pin-quote-escapes", NatArith.pinQuote "a\"b\\c" == "\"a\\\"b\\\\c\"" &&
        NatArith.pinQuote "x\ny" == "\"x\\u{a}y\"", "quote, backslash, line feed"),
    ("pin-table-basis-one-text", basis.length == 1, s!"{basis.length} basis texts"),
    ("pin-table-ops-in-natOpNames-order", ops.map (·.1) == NatArith.natOpNames, s!"{ops.map (·.1)}"),
    ("pin-table-Nat.add-pinned", !addVs.isEmpty &&
        addVs.all (fun v => (textLines v).any (·.startsWith "(defn \"Nat.add\" ")),
      s!"{addVs.length} variants") ]

end Pin

/-! ## 0.5.0: the front door no longer declines a reflexive block

A file of one block record with the given type records (no constructors,
no recursor): only the front door reads it. `nested` and `mutual` still
decline, also on a block that is reflexive as well. -/

def flagType (name : Nat) (refl : Bool) (nested : Nat) : Export.IndType :=
  { cv := ⟨name, [], 0⟩, all := none, ctors := [], isRec := false, isReflexive := refl, isUnsafe := false,
    numIndices := 0, numNested := nested, numParams := 0 }

def flagFile (types : List Export.IndType) : Export.File :=
  mkFile [.str 0 "X", .str 0 "Y"] [.sort 0] [.indD { all := none, isUnsafe := none, types, ctors := [], recs := [] }]

/-- The front-door cases: (name, passed, detail). -/
def reflCases : List (String × Bool × String) :=
  let refl := Filter.reasons (flagFile [flagType 1 true 0])
  let nested := Filter.reasons (flagFile [flagType 1 false 1])
  let both := Filter.reasons (flagFile [flagType 1 true 1])
  let twoTypes := Filter.reasons (flagFile [flagType 1 true 0, flagType 2 false 0])
  [ ("front-door-passes-reflexive", refl == [], s!"reasons {refl}"),
    ("front-door-still-declines-nested", nested == ["nested"], s!"reasons {nested}"),
    ("front-door-reflexive-and-nested-declines-for-nested", both == ["nested"], s!"reasons {both}"),
    ("front-door-still-declines-mutual", twoTypes == ["mutual"], s!"reasons {twoTypes}") ]

/-- The swap mutation on `good`: the rewrite with `swapField`, the core's
verdict on it, and the swapped stream written to `out`. -/
def swapCase (good out : String) : IO (List String × Bool) := do
  let bytes ← IO.FS.readBinFile good
  let f ← match Export.parseBytes bytes with
    | .ok f => pure f
    | .error e => return ([line "swap-parse" "FAIL" e], false)
  let (names, _) := Read.nameStrings f.names
  let plain ← match Translate.run f names with
    | .ok r => pure r
    | .error fl => return ([line "swap-plain-rewrite" "FAIL" fl.msg], false)
  let r ← match Translate.run f names (swapField := true) with
    | .ok r => pure r
    | .error fl => return ([line "swap-rewrite" "FAIL" fl.msg], false)
  let mut out_ : List String := []
  let mut ok := true
  let counted := plain.rewritten == 1 && r.rewritten == 1
  out_ := out_ ++ [line "swap-rewrites-one-projection" (if counted then "pass" else "FAIL")
    s!"plain {plain.rewritten}, swapped {r.rewritten} (want 1 and 1)"]
  ok := ok && counted
  let ls := Emit.lines f.header f.names f.nameIx r.levels r.exprs r.records
  let plainLs := Emit.lines f.header f.names f.nameIx plain.levels plain.exprs plain.records
  let differs := ls != plainLs
  out_ := out_ ++ [line "swap-stream-differs-from-plain" (if differs then "pass" else "FAIL")
    s!"{ls.size} lines swapped, {plainLs.size} plain"]
  ok := ok && differs
  IO.FS.writeFile out ("\n".intercalate ls.toList ++ "\n")
  let s := Check.summarize (Check.runDecls r.decls 20000000) false
  let verdict := if s.code == 1 then "pass" else if s.code == 2 then "DECLINED-PROVISIONAL" else "FAIL"
  out_ := out_ ++ [line "swap-core-rejects" verdict s!"core code {s.code} (want 1): {s.first}"]
  ok := ok && s.code != 0
  pure (out_, ok)

end ReaderTests

open ReaderTests in
def main (args : List String) : IO UInt32 := do
  IO.println "reader-tests 1.4.0 (released 2026-12-21)"
  let mut failed := 0
  let mut total := 0
  for (name, got, want) in readerCases do
    let (ok, detail) := outcome got want
    total := total + 1
    unless ok do failed := failed + 1
    IO.println (line name (if ok then "pass" else "FAIL") detail)
  for (name, ok, detail) in litCases ++ reflCases do
    total := total + 1
    unless ok do failed := failed + 1
    IO.println (line name (if ok then "pass" else "FAIL") detail)
  for (name, ok, detail) in Pin.pinCases do
    total := total + 1
    unless ok do failed := failed + 1
    IO.println (line name (if ok then "pass" else "FAIL") detail)
  match args with
  | ["--crafted", dir] =>
    for (n, b) in Pin.craftedFiles do
      IO.FS.writeBinFile (dir ++ "/" ++ n) b
      IO.println s!"CRAFTED {dir}/{n} ({b.size} bytes)"
  | [good, out] =>
    let (ls, ok) ← swapCase good out
    for l in ls do IO.println l
    total := total + ls.length
    unless ok do failed := failed + 1
  | [] => pure ()
  | _ =>
    IO.eprintln "usage: reader-tests [GOOD OUT | --crafted DIR]"
    return 4
  IO.println s!"reader tests: {total} cases, {failed} failing groups"
  pure (if failed == 0 then 0 else 1)
