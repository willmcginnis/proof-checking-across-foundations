/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.5.0 (2026-12-03). Test tooling, not part of the core.
The tests of the Nat literal reading
and of the reader layer.
-/
import Checker.Emit
import ProvedCore

/-!
# The literals group of `proved-core-widen-tests`

1. **The reading** (`ProvedCore.NatLit`): `natDenote (natLitTerm n) = some n` for 0, 1, 256, 257,
   55296, 1114112, 2^32 and more; the exact terms for 0, 1, 256 and 257 against a chain built
   here; `natLitTerm n` equal to an earlier, separately written reading `binNat 257 64 n`
   (copied below as `succs`/`binNat`), the form
   measured to be accepted on the String-kept subject; the constants a reading names; and
   `natDenote` answering `none` on terms outside its four constants (controls).
2. **The reader** (`ProvedCore.Reader.readBytes`) on small streams written here with the
   vendored `Checker.Emit` from fragment terms (the blocks are the fragment's own generated
   `IndSpec` terms, so the core's comparison sees the recursor Lean would write): a literal is
   read as `natLitTerm`; a file with a literal above 256 and no `Nat.add` (or no `Nat.mul`, or
   both declared only after the literal) declines with the guard's exact line, and with both
   declared first it is accepted; the guard names a block by its first type former; the front
   door declines `natLit` no longer, nor (0.9.0) `strLit` (the control is 0.3.2's
   `Filter.reasons`, which lists both): a file with a string literal and without the constants it
   is read with is declined by the string guard's exact line; malformed input is exit 3; on a file with no literal the
   node table equals 0.3.2's `Read.exprTerms`.
3. **Arithmetic by the core**: with `Nat` (a block), `Nat.add` (by `Nat.rec`) and `Eq` (a
   block), `theorem t : Eq Nat (Nat.add 2 2) 4 := Eq.refl Nat 4` is accepted, and the altered
   copies `Eq Nat (Nat.add 2 2) 5 := Eq.refl Nat 4` and `… := Eq.refl Nat 5` are rejected.
4. **The literal pins** (0.5.0 with the literal
   pins): three crafted files, each ACCEPTED when its translated declarations are run through
   `ProvedCore.run` directly (the control: the hole the pins close) and DECLINED through
   `readBytes` with the exact line: `Nat.add := fun x y => x` with `(1000 : Nat) = 0` (the
   operation rule, `Nat.add`), a `Nat` whose `Nat.succ` is the definition `fun x => x` with
   `(5 : Nat) = 0` (the basis rule), `Nat.pow := fun x y => x` with `Nat.pow 2 3 = 2` (the
   operation rule, `Nat.pow`, small literals); small literals are checked too; a literal-free
   file is not checked; Lean's `Nat` is the pinned basis and a bare one is not; the rules' order;
   the mechanism with tables made here (a matching table passes, swapped variants, a second
   variant, no variant, an unlisted operation, the basis first); the closure, the budget, the
   quoting, and the generated table's shape.
   **Changed by the pins** (earlier expectations): `natBlock` writes Lean's record claims
   (`wBlockL`; the bare block is `natBlockBare`, declined by the basis rule); `guard-passes-big-
   accepted` (hand-written `Nat.add` and `Nat.mul`, a literal 300) was exit 0 and is now the
   Nat.add pin's decline, its acceptance kept as a control on `readBytesUnpinned`; the core's
   `2 + 2` arithmetic cases now run on `readBytesUnpinned` (through `readBytes` the hand-written
   `Nat.add` is the Nat.add pin's decline, two cases of their own); `defnValue` reads with
   `readBytesUnpinned`, so the two cases that read `fileBigOk`'s values still see them. The
   first pin (one text for `Nat.add` and `Nat.mul` together, above 256 only) is replaced: a file
   with small literals and a nonstandard `Nat.add` (`fileCraftedSmall`), accepted under it, is now
   declined.
   **Redeclared names** (0.6.1): a pin's line ends with `; the file also declares {n} more than once` when some name is
   declared by more than one declaration of the failing rule's closure (0.6.2; `fileRedeclared`, both rules); the lines of files without one are unchanged
   (every other case here).

A case's name carries what it got where that helps a failure.
-/

namespace WidenTests.Lit

open Fragment
open Checker

/-! ## The diagnosis's scratch reading (GapDiag.lean 0.2.0, copied) -/

def succs : Nat → Expr
  | 0 => .const "Nat.zero" []
  | n + 1 => .app (.const "Nat.succ" []) (succs n)

/-- `n` in base `b` (b ≥ 2) as `Nat.add (Nat.mul b q) r`, digits as `succs`; fuel bounds the depth. -/
def binNat (b : Nat) : Nat → Nat → Expr
  | 0, n => succs n
  | f + 1, n =>
    if n < b then succs n
    else .app (.app (.const "Nat.add" []) (.app (.app (.const "Nat.mul" []) (succs b)) (binNat b f (n / b)))) (succs (n % b))

/-- The constants of a term with their level lists, in order. -/
def constsL : Expr → List (Name × List Level)
  | .bvar _ => []
  | .sort _ => []
  | .const c ls => [(c, ls)]
  | .app f a => constsL f ++ constsL a
  | .lam A b => constsL A ++ constsL b
  | .pi A B => constsL A ++ constsL B
  | .letE T v b => constsL T ++ constsL v ++ constsL b

def litValues : List Nat :=
  [0, 1, 2, 255, 256, 257, 258, 514, 2047, 4096, 55296, 57343, 65535, 66048, 66049, 262144, 1114112,
    4294967296, 1000000000000, 123456789012345678901234567890]

def readingCases : List (String × Bool) :=
  let addMul : List (Name × List Level) := [("Nat.add", []), ("Nat.mul", [])]
  let zeroSucc : List (Name × List Level) := [("Nat.zero", []), ("Nat.succ", [])]
  [("reading-0-exact", ProvedCore.natLitTerm 0 == .const "Nat.zero" []),
   ("reading-1-exact", ProvedCore.natLitTerm 1 == .app (.const "Nat.succ" []) (.const "Nat.zero" [])),
   ("reading-256-exact", ProvedCore.natLitTerm 256 == succs 256),
   ("reading-257-exact", ProvedCore.natLitTerm 257 ==
      .app (.app (.const "Nat.add" []) (.app (.app (.const "Nat.mul" []) (succs 257)) (succs 1))) (succs 0)),
   ("natSuccChain-is-succs-0-to-299", (List.range 300).all fun n => ProvedCore.natSuccChain n == succs n)] ++
  [0, 1, 256, 257, 55296, 1114112, 4294967296].map (fun n =>
    (s!"natDenote-natLitTerm-{n} (got {ProvedCore.natDenote (ProvedCore.natLitTerm n)})",
      ProvedCore.natDenote (ProvedCore.natLitTerm n) == some n)) ++
  litValues.map (fun n =>
    (s!"natLitTerm-equals-binNat-257-64-{n}", ProvedCore.natLitTerm n == binNat 257 64 n)) ++
  litValues.map (fun n =>
    (s!"natDenote-natLitTerm-more-{n}", ProvedCore.natDenote (ProvedCore.natLitTerm n) == some n)) ++
  litValues.map (fun n => (s!"consts-{n}", (constsL (ProvedCore.natLitTerm n)).all fun p =>
    zeroSucc.contains p || (decide (256 < n) && addMul.contains p))) ++
  [("consts-257-names-add-and-mul", (constsL (ProvedCore.natLitTerm 257)).contains ("Nat.add", []) &&
      (constsL (ProvedCore.natLitTerm 257)).contains ("Nat.mul", [])),
   ("natDenote-control-levels", ProvedCore.natDenote (.const "Nat.zero" [.zero]) == none),
   ("natDenote-control-other-name",
      ProvedCore.natDenote (.app (.const "Nat.pred" []) (.const "Nat.zero" [])) == none),
   ("natDenote-control-sub",
      ProvedCore.natDenote (.app (.app (.const "Nat.sub" []) (succs 3)) (succs 1)) == none),
   ("natDenote-control-bvar", ProvedCore.natDenote (.app (.const "Nat.succ" []) (.bvar 0)) == none),
   ("natDenote-control-add",
      ProvedCore.natDenote (.app (.app (.const "Nat.add" []) (succs 3)) (succs 4)) == some 7),
   ("natDenote-control-mul",
      ProvedCore.natDenote (.app (.app (.const "Nat.mul" []) (succs 3)) (succs 4)) == some 12)]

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
constructor's `cidx` and `induct` (so a `Nat` written with it is Lean's `Nat` record for record,
and its translation is the pinned basis). -/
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

def streamHeader : String :=
  "{\"meta\":{\"exporter\":{\"name\":\"widen-lit-tests\",\"version\":\"0.1.0\"},\"format\":{\"version\":\"3.1.0\"}}}"

/-- The stream's bytes. -/
def renderStream (m : TbM Unit) : ByteArray :=
  let tb := (Id.run (m.run {})).2
  let ls := Emit.lines (some streamHeader) tb.names {} tb.levels tb.exprs tb.decls
  ("\n".intercalate ls.toList ++ "\n").toUTF8

/-! ## Nat, Nat.add, Nat.mul, Eq -/

def natE : Expr := .const "Nat" []

def specNat : IndSpec :=
  { name := "Nat", lparams := [], params := [], indices := [], sort := .succ .zero,
    ctors := [⟨"Nat.zero", [], []⟩, ⟨"Nat.succ", [.reflexive [] []], []⟩], recName := "Nat.rec",
    large := true, elim := "u" }

/-- `Eq (α : Type) (a : α) : α → Prop`, `Eq.refl : Eq α a a` (the unit tests' `E`, named `Eq`). -/
def specEq : IndSpec :=
  { name := "Eq", lparams := [], params := [.bvar 0, .sort (.succ .zero)], indices := [.bvar 1],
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

def natBinTy : WSrc := .t (.pi natE (.pi natE natE))

/-- `Nat` as Lean's exporter writes it (the literal pins' basis rule compares it). Until the
generalized pins (design 0.3.0) the tests wrote it with `wBlock`, which the basis rule now declines
(`natBlockBare`, a case of its own below). -/
def natBlock : TbM Unit := wBlockL specNat true
/-- `Nat` without the records' `cidx`, `induct` and `all` claims. -/
def natBlockBare : TbM Unit := wBlock specNat true
def natAdd : TbM Unit := wDefn "Nat.add" natBinTy (.t natAddVal)
def natMul : TbM Unit := wDefn "Nat.mul" natBinTy (.t natMulVal)
def eqBlock : TbM Unit := wBlock specEq false

def eqS (a b : WSrc) : WSrc := .app (.app (.app (.t (.const "Eq" [])) (.t natE)) a) b
def reflS (a : WSrc) : WSrc := .app (.app (.t (.const "Eq.refl" [])) (.t natE)) a
def addS (a b : WSrc) : WSrc := .app (.app (.t (.const "Nat.add" [])) a) b

/-! ## Running a stream -/

/-- The exit code and the first line: the reader's outcome, or the core's summary over what it
read (budget 20,000,000, the command line's default). -/
def runBytes (b : ByteArray) : UInt32 × String :=
  match ProvedCore.Reader.readBytes b with
  | .error o => (o.code, o.lines.headD "")
  | .ok (_, _, .error fl) => (2, s!"(translation failed) {fl.msg}")
  | .ok (_, _, .ok r) =>
    let s := ProvedCore.summarize (ProvedCore.run r.decls.toList 20000000) false
    (s.code, s.first)

/-- The exit code and the first line as `runBytes`, read with `readBytesUnpinned` (no
literal pins): the control for the pins' cases. -/
def runUnpinned (b : ByteArray) : UInt32 × String :=
  match ProvedCore.Reader.readBytesUnpinned b with
  | .error o => (o.code, o.lines.headD "")
  | .ok (_, _, .error fl) => (2, s!"(translation failed) {fl.msg}")
  | .ok (_, _, .ok r) =>
    let s := ProvedCore.summarize (ProvedCore.run r.decls.toList 20000000) false
    (s.code, s.first)

/-- The value the reader produced for the definition named `n`, if any (read with
`readBytesUnpinned`, so a file the literal pins decline still shows its values). -/
def defnValue (n : Name) (b : ByteArray) : Option Expr :=
  match ProvedCore.Reader.readBytesUnpinned b with
  | .ok (_, _, .ok r) => r.decls.toList.findSome? fun d => match d with
    | .defn c v => if c.name == n then some v else none
    | _ => none
  | _ => none

/-- (0.9.0) The string guard's line for a file whose first record with a string literal is `s` and that declares none of the
constants. -/
def strGuardLine : String :=
  "DECLINED: a string literal is read with String.ofList, Char.ofNat, List.cons, List.nil, Char, and String.ofList is not declared before s"

def guardLine (missing decl : String) : String :=
  s!"DECLINED: a Nat literal above 256 is read with Nat.add and Nat.mul, and {missing} is not declared before {decl}"

def litCheck (name : String) (got : UInt32 × String) (wantCode : UInt32) (wantFirst : Option String) :
    String × Bool :=
  (s!"{name} (got exit {got.1}: {got.2})", got.1 == wantCode && wantFirst.all (· == got.2))

def fileTwo : ByteArray := renderStream do natBlock; wDefn "two" (.t natE) (.lit 2)
def fileBigNoAdd : ByteArray := renderStream do natBlock; wDefn "big" (.t natE) (.lit 300)
def fileBigNoMul : ByteArray := renderStream do natBlock; natAdd; wDefn "big" (.t natE) (.lit 300)
def fileBigAddMulLater : ByteArray := renderStream do
  natBlock; wDefn "big" (.t natE) (.lit 300); natAdd; natMul
def fileBigOk : ByteArray := renderStream do natBlock; natAdd; natMul; wDefn "big" (.t natE) (.lit 300)
def fileSmallNoAdd : ByteArray := renderStream do natBlock; wDefn "small" (.t natE) (.lit 256)
def fileStr : ByteArray := renderStream do natBlock; wDefn "s" (.t natE) (.str "hello")
def fileStrAndNat : ByteArray := renderStream do
  natBlock; wDefn "s" (.t natE) (.str "hello"); wDefn "two" (.t natE) (.lit 2)
def fileTwoPlusTwo (rhs refl : Nat) : ByteArray := renderStream do
  natBlock; natAdd; eqBlock; wThm "t" (eqS (addS (.lit 2) (.lit 2)) (.lit rhs)) (reflS (.lit refl))
/-- No literal: `t : Eq Nat (Nat.add 2 2) 4` with every number written as a `Nat.succ` chain. -/
def fileNoLiteral : ByteArray := renderStream do
  natBlock; natAdd; eqBlock
  wThm "t" (eqS (addS (.t (succs 2)) (.t (succs 2))) (.t (succs 4))) (reflS (.t (succs 4)))
/-- The large-literal guard alone, on a hand-made file: a block whose former's type is a literal
above 256 (nonsense for the core; the guard reads only roots and names). -/
def guardBlockType : Export.IndType :=
  { cv := ⟨1, [], 0⟩, all := none, ctors := [], isRec := false, isReflexive := false,
    isUnsafe := false, numIndices := 0, numNested := 0, numParams := 0 }

def guardBlockFile : Export.File :=
  { names := #[.anon, .str 0 "B"], exprs := #[.natVal 300],
    decls := #[(.indD { all := none, isUnsafe := none, types := [guardBlockType], ctors := [], recs := [] }, 2)] }

def parsedReasons (b : ByteArray) : List String × List String :=
  match Export.parseBytes b with
  | .ok f => (Filter.reasons f, ProvedCore.Reader.frontDoorReasons f)
  | .error e => ([s!"parse error {e}"], [])

def nodeTablesEqual (b : ByteArray) : Bool :=
  match Export.parseBytes b with
  | .ok f =>
    let names := (Read.nameStrings f.names).1
    let lv := Read.levelTerms names f.levels
    let proj := Read.hasProj f.exprs
    f.exprs.size > 0 &&
      ProvedCore.Reader.exprTermsLit names lv f.exprs proj == Read.exprTerms names lv f.exprs proj
  | .error _ => false

def readerCases : List (String × Bool) :=
  [(s!"reader-reads-literal-as-natLitTerm (a value read: {(defnValue "two" fileTwo).isSome})",
      defnValue "two" fileTwo == some (ProvedCore.natLitTerm 2)),
   (s!"reader-control-another-value-differs (a value read: {(defnValue "Nat.add" fileBigOk).isSome})",
      (defnValue "Nat.add" fileBigOk).isSome && defnValue "Nat.add" fileBigOk != some (ProvedCore.natLitTerm 300)),
   litCheck "reader-two-accepted" (runBytes fileTwo) 0 none,
   litCheck "guard-no-add" (runBytes fileBigNoAdd) 2 (some (guardLine "Nat.add" "big")),
   litCheck "guard-no-mul" (runBytes fileBigNoMul) 2 (some (guardLine "Nat.mul" "big")),
   litCheck "guard-add-mul-only-later" (runBytes fileBigAddMulLater) 2 (some (guardLine "Nat.add" "big")),
   litCheck "guard-passes-big-declined-by-the-Nat.add-pin" (runBytes fileBigOk) 2
     (some (ProvedCore.Reader.natOpLine "Nat.add")),
   litCheck "guard-passes-big-accepted-unpinned" (runUnpinned fileBigOk) 0 none,
   (s!"guard-passes-big-read-as-natLitTerm (a value read: {(defnValue "big" fileBigOk).isSome})",
      defnValue "big" fileBigOk == some (ProvedCore.natLitTerm 300)),
   litCheck "guard-silent-at-256" (runBytes fileSmallNoAdd) 0 none,
   (s!"guard-names-a-block-by-its-former (got {ProvedCore.Reader.largeLiteralGuard guardBlockFile #["", "B"]})",
      ProvedCore.Reader.largeLiteralGuard guardBlockFile #["", "B"] == some (guardLine "Nat.add" "B")),
   litCheck "string-guard-declines-strLit" (runBytes fileStr) 2 (some strGuardLine),
   litCheck "string-guard-strLit-with-natLit" (runBytes fileStrAndNat) 2 (some strGuardLine),
   (s!"front-door-control-0.3.2-lists-natLit-and-strLit (got {parsedReasons fileStrAndNat})",
      parsedReasons fileStrAndNat == (["natLit", "strLit"], [])),
   (s!"front-door-natLit-alone-passes (got {parsedReasons fileTwo})",
      parsedReasons fileTwo == (["natLit"], [])),
   litCheck "malformed-input-exit-3" (runBytes "not a stream".toUTF8) 3 none,
   ("no-literal-node-table-equals-0.3.2", nodeTablesEqual fileNoLiteral),
   litCheck "no-literal-two-plus-two-accepted" (runBytes fileNoLiteral) 0 none,
   -- the core's arithmetic on literals, without the pins (a hand-written `Nat.add` is not Lean's,
   -- so through `readBytes` the three are the Nat.add pin's decline, the cases after these)
   litCheck "two-plus-two-is-four-accepted-unpinned" (runUnpinned (fileTwoPlusTwo 4 4)) 0 none,
   litCheck "two-plus-two-is-five-rejected-refl-4-unpinned" (runUnpinned (fileTwoPlusTwo 5 4)) 1 none,
   litCheck "two-plus-two-is-five-rejected-refl-5-unpinned" (runUnpinned (fileTwoPlusTwo 5 5)) 1 none,
   litCheck "two-plus-two-is-four-declined-by-the-Nat.add-pin" (runBytes (fileTwoPlusTwo 4 4)) 2
     (some (ProvedCore.Reader.natOpLine "Nat.add")),
   litCheck "two-plus-two-is-five-declined-by-the-Nat.add-pin" (runBytes (fileTwoPlusTwo 5 4)) 2
     (some (ProvedCore.Reader.natOpLine "Nat.add"))]

/-! ## The literal pins (0.5.0 with the literal pins) -/

/-- `fun x y => x`: a nonstandard `Nat.add` (or `Nat.pow`). -/
def natAddFirstVal : Expr := .lam natE (.lam natE (.bvar 1))

/-- The crafted streams' header: lean4export 3.1's, naming the Lean version the pinned definitions
come from (nanoda reads the `lean` field). -/
def craftedHeader : String :=
  "{\"meta\":{\"exporter\":{\"name\":\"widen-lit-tests\",\"version\":\"0.2.0\"},\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":\"5045d0056413266e57c625dcd7c365b10e377c52\",\"version\":\"4.34.1\"}}}"

/-- `renderStream` with `craftedHeader`. -/
def renderCrafted (m : TbM Unit) : ByteArray :=
  let tb := (Id.run (m.run {})).2
  let ls := Emit.lines (some craftedHeader) tb.names {} tb.levels tb.exprs tb.decls
  ("\n".intercalate ls.toList ++ "\n").toUTF8

/-- Lean's own `Eq.{u_1} {α : Sort u_1} (a : α) : α → Prop` (its recursor `Eq.rec.{u, u_1}`), so
con-leche compares the crafted streams' `Eq` with its pinned block. -/
def specEqLean : IndSpec :=
  { name := "Eq", lparams := ["u_1"], params := [.bvar 0, .sort (.param "u_1")], indices := [.bvar 1],
    sort := .zero, ctors := [⟨"Eq.refl", [], [.bvar 0]⟩], recName := "Eq.rec", large := true, elim := "u" }

/-- `@Eq.{1} Nat a b` -/
def eqL (a b : WSrc) : WSrc := .app (.app (.app (.t (.const "Eq" [.succ .zero])) (.t natE)) a) b

/-- `@Eq.refl.{1} Nat a` -/
def reflL (a : WSrc) : WSrc := .app (.app (.t (.const "Eq.refl" [.succ .zero])) (.t natE)) a

/-- **Crafted file 1** (the operation rule): `Nat` (Lean's), `Nat.add := fun x y => x`, a
standard-shaped `Nat.mul`, Lean's `Eq`, and `theorem t : (1000 : Nat) = 0 := Eq.refl 0`, 1000 and 0
literal nodes. Read without the pins, 1000 is `Nat.add (Nat.mul 257 3) 229`, which reduces to
`Nat.mul 257 3` and then to `Nat.zero`, so the core accepts; Lean's kernel computes 1000 natively.
`nat-add-first-1000-eq-0.ndjson`; the same bytes in checker's tests. -/
def fileCrafted : ByteArray := renderCrafted do
  wBlockL specNat true
  wDefnL "Nat.add" natBinTy (.t natAddFirstVal)
  wDefnL "Nat.mul" natBinTy (.t natMulVal)
  wBlockL specEqLean false
  wThmL "t" (eqL (.lit 1000) (.lit 0)) (reflL (.lit 0))

/-- `Nat` whose second constructor is `Nat.next`, not `Nat.succ`. -/
def specNatNext : IndSpec :=
  { name := "Nat", lparams := [], params := [], indices := [], sort := .succ .zero,
    ctors := [⟨"Nat.zero", [], []⟩, ⟨"Nat.next", [.reflexive [] []], []⟩], recName := "Nat.rec",
    large := true, elim := "u" }

/-- **Crafted file 2** (the basis rule): a `Nat` block with constructors `Nat.zero` and
`Nat.next`, `Nat.succ := fun x => x` a definition, Lean's `Eq`, and
`theorem t : (5 : Nat) = 0 := Eq.refl 0`. Read without the pins, 5 is `Nat.succ` five times on
`Nat.zero`, which reduces to `Nat.zero`, so the core accepts; Lean's kernel reads 5 as a numeral.
`nat-succ-identity-5-eq-0.ndjson`; the same bytes in checker's tests. -/
def fileCraftedSucc : ByteArray := renderCrafted do
  wBlockL specNatNext true
  wDefnL "Nat.succ" (.t (.pi natE natE)) (.t (.lam natE (.bvar 0)))
  wBlockL specEqLean false
  wThmL "t" (eqL (.lit 5) (.lit 0)) (reflL (.lit 0))

/-- **Crafted file 3** (the operation rule, a small literal): `Nat` (Lean's),
`Nat.pow := fun x y => x`, Lean's `Eq`, and `theorem t : Nat.pow 2 3 = 2 := Eq.refl 2`. Read
without the pins, the core accepts (`Nat.pow 2 3` reduces to 2); Lean's kernel computes
`Nat.pow 2 3` natively as 8.
`nat-pow-first-2-pow-3-eq-2.ndjson`; the same bytes in checker's tests. -/
def fileCraftedPow : ByteArray := renderCrafted do
  wBlockL specNat true
  wDefnL "Nat.pow" natBinTy (.t natAddFirstVal)
  wBlockL specEqLean false
  wThmL "t" (eqL (.app (.app (.t (.const "Nat.pow" [])) (.lit 2)) (.lit 3)) (.lit 2)) (reflL (.lit 2))

/-- The three crafted streams, by their file names. -/
def craftedFiles : List (String × ByteArray) :=
  [("nat-add-first-1000-eq-0.ndjson", fileCrafted),
   ("nat-succ-identity-5-eq-0.ndjson", fileCraftedSucc),
   ("nat-pow-first-2-pow-3-eq-2.ndjson", fileCraftedPow)]

/-- `Nat.add := fun x y => x`, small literals only: `theorem t : Nat.add 2 2 = 2 := Eq.refl 2`
(true of the file's own `Nat.add`). Until design 0.3.0 the pin applied only above 256 and this file
was accepted; now it is the Nat.add pin's decline. -/
def fileCraftedSmall : ByteArray := renderCrafted do
  wBlockL specNat true
  wDefnL "Nat.add" natBinTy (.t natAddFirstVal)
  wBlockL specEqLean false
  wThmL "t" (eqL (addS (.lit 2) (.lit 2)) (.lit 2)) (reflL (.lit 2))

/-- No literal, the same nonstandard `Nat.add`: `theorem t : Nat.add 2 2 = 2`, 2 written as a
`Nat.succ` chain. Not checked by the pins (a known limit, parity with 0.4.1). -/
def fileNoLitAddFirst : ByteArray := renderCrafted do
  wBlockL specNat true
  wDefnL "Nat.add" natBinTy (.t natAddFirstVal)
  wBlockL specEqLean false
  wThmL "t" (eqL (addS (.t (succs 2)) (.t (succs 2))) (.t (succs 2))) (reflL (.t (succs 2)))

/-- A literal and a `Nat` without Lean's record claims (`natBlockBare`): its translation differs
from the pinned basis in the constructors' `cidx`/`induct` fields (a conservative decline). -/
def fileBareNat : ByteArray := renderStream do natBlockBare; wDefn "two" (.t natE) (.lit 2)

/-- Two nonstandard operations, `Nat.sub` declared before `Nat.add`: the line names `Nat.add`,
which comes first in `natOpNames` (the rules' order, not the file's). -/
def fileTwoOps : ByteArray := renderStream do
  natBlock
  wDefn "Nat.sub" natBinTy (.t natAddFirstVal)
  wDefn "Nat.add" natBinTy (.t natAddFirstVal)
  wDefn "two" (.t natE) (.lit 2)

/-- (0.6.1; 0.6.2) A literal, a nonstandard `Nat.add`, and two names declared twice that neither rule's closure holds: `d1`
and `d2`, before anything `again` declares twice. `nat` writes the `Nat` block. -/
def fileRedeclared (nat : TbM Unit) (again : TbM Unit := pure ()) : ByteArray := renderStream do
  nat
  wDefn "d1" (.t natE) (.lit 2)
  wDefn "d2" (.t natE) (.lit 2)
  wDefn "Nat.add" natBinTy (.t natAddFirstVal)
  wDefn "d2" (.t natE) (.lit 2)
  wDefn "d1" (.t natE) (.lit 2)
  again

/-- For the closure: `X` names nothing of `Nat.add`'s, `big` holds a literal above 256. -/
def fileClosure : ByteArray := renderStream do
  natBlock; wDefn "X" (.t natE) (.t (.const "Nat.zero" [])); natAdd; natMul; wDefn "big" (.t natE) (.lit 300)

/-- `Nat.add := fun x y => H x y` with a helper `H := fun x y => x` declared first. -/
def fileHelper : ByteArray := renderStream do
  natBlock
  wDefn "H" natBinTy (.t natAddFirstVal)
  wDefn "Nat.add" natBinTy (.t (.lam natE (.lam natE (Expr.mkAppN (.const "H" []) [.bvar 1, .bvar 0]))))
  natMul; wDefn "big" (.t natE) (.lit 300)

/-- The translated declarations, read with `readBytesUnpinned`. -/
def declsOf (b : ByteArray) : Array Checker.Translate.FDecl :=
  match ProvedCore.Reader.readBytesUnpinned b with
  | .ok (_, _, .ok r) => r.decls
  | _ => #[]

/-- The file and its translation, read with `readBytesUnpinned`. -/
def readUnpinned (b : ByteArray) :
    Option (Export.File × Except Checker.Translate.Failure ProvedCore.Reader.Rewrite.Result) :=
  match ProvedCore.Reader.readBytesUnpinned b with
  | .ok (f, _, tr) => some (f, tr)
  | _ => none

def bigBudget : Nat := 100000000

/-- The canonical text of the closure of `roots` in `b`. -/
def textOf (roots : List Name) (b : ByteArray) : String :=
  (ProvedCore.Reader.natClosureTextUpTo bigBudget roots (declsOf b)).getD ""

def textLines (t : String) : List String := (t.splitOn "\n").filter (· ≠ "")

/-- What `readBytes` does after the translation: the pins' line, if they decline. -/
def pinOf (b : ByteArray) : Option (Option String) :=
  (readUnpinned b).map fun (f, tr) => ProvedCore.Reader.pinDecline? f tr

def opLine (op : Name) : String := ProvedCore.Reader.natOpLine op

def pinCases : List (String × Bool) :=
  let basis := ProvedCore.NatPin.natBasisPins
  let ops := ProvedCore.NatPin.natOpPins
  let addVs := (ops.lookup "Nat.add").getD []
  let mulVs := (ops.lookup "Nat.mul").getD []
  let closure := textOf ["Nat.add", "Nat.mul"] fileClosure
  let helper := textOf ["Nat.add"] fileHelper
  let closureDs := declsOf fileClosure
  let craftedDs := declsOf fileCrafted
  -- a table made from crafted file 1's own texts: with it, the rules pass the file (the mechanism)
  let ownBasis := textOf ProvedCore.Reader.natBasisRoots fileCrafted
  let ownAdd := textOf ["Nat.add"] fileCrafted
  let ownMul := textOf ["Nat.mul"] fileCrafted
  [-- crafted file 1: Nat.add := fun x y => x, (1000 : Nat) = 0
   litCheck "pin-crafted-add-control-accepted-without-the-pins" (runUnpinned fileCrafted) 0 none,
   litCheck "pin-crafted-add-declined-through-readBytes" (runBytes fileCrafted) 2 (some (opLine "Nat.add")),
   (s!"pin-crafted-add-pinDecline (got {pinOf fileCrafted})", pinOf fileCrafted == some (some (opLine "Nat.add"))),
   -- crafted file 2: Nat.succ := fun x => x, (5 : Nat) = 0
   litCheck "pin-crafted-succ-control-accepted-without-the-pins" (runUnpinned fileCraftedSucc) 0 none,
   litCheck "pin-crafted-succ-declined-by-the-basis-rule" (runBytes fileCraftedSucc) 2
     (some ProvedCore.Reader.natBasisLine),
   (s!"pin-crafted-succ-basis-text-two-declarations ({(textLines (textOf ProvedCore.Reader.natBasisRoots fileCraftedSucc)).length} lines)",
      (textLines (textOf ProvedCore.Reader.natBasisRoots fileCraftedSucc)).length == 2),
   -- crafted file 3: Nat.pow := fun x y => x, Nat.pow 2 3 = 2 (small literals)
   litCheck "pin-crafted-pow-control-accepted-without-the-pins" (runUnpinned fileCraftedPow) 0 none,
   litCheck "pin-crafted-pow-declined-through-readBytes" (runBytes fileCraftedPow) 2 (some (opLine "Nat.pow")),
   -- small literals are checked too (design 0.3.0)
   litCheck "pin-small-literals-add-first-control-accepted-without-the-pins" (runUnpinned fileCraftedSmall) 0 none,
   litCheck "pin-small-literals-add-first-declined" (runBytes fileCraftedSmall) 2 (some (opLine "Nat.add")),
   -- a literal-free file is not checked
   litCheck "pin-literal-free-add-first-accepted" (runBytes fileNoLitAddFirst) 0 none,
   (s!"pin-literal-free-no-literal (got {(readUnpinned fileNoLitAddFirst).map fun (f, _) => ProvedCore.Reader.hasNatLiteral f})",
      (readUnpinned fileNoLitAddFirst).map (fun (f, _) => ProvedCore.Reader.hasNatLiteral f) == some false),
   (s!"pin-crafted-has-a-literal", (readUnpinned fileCrafted).map (fun (f, _) => ProvedCore.Reader.hasNatLiteral f) == some true),
   -- Lean's Nat and no operation: the basis holds, nothing else is asked
   litCheck "pin-lean-nat-small-literal-accepted" (runBytes fileTwo) 0 none,
   (s!"pin-lean-nat-is-the-pinned-basis ({(textOf ProvedCore.Reader.natBasisRoots fileTwo).length} characters)",
      basis.contains (textOf ProvedCore.Reader.natBasisRoots fileTwo)),
   litCheck "pin-bare-nat-declined-by-the-basis-rule" (runBytes fileBareNat) 2 (some ProvedCore.Reader.natBasisLine),
   litCheck "pin-bare-nat-control-accepted-without-the-pins" (runUnpinned fileBareNat) 0 none,
   -- the rules' order
   litCheck "pin-order-Nat.add-before-Nat.sub" (runBytes fileTwoOps) 2 (some (opLine "Nat.add")),
   -- (0.6.1) a redeclared name, said at the end of either rule's line
   litCheck "pin-redeclared-name-said-after-the-Nat.add-line"
     (runBytes (fileRedeclared natBlock (wDefn "Nat.add" natBinTy (.t natAddFirstVal)))) 2
     (some ("DECLINED: Nat literals are read only beside Lean's own Nat operations, and the file's Nat.add (with the " ++
       "declarations it uses) is not a pinned one; the file also declares Nat.add more than once")),
   litCheck "pin-redeclared-name-said-after-the-basis-line" (runBytes (fileRedeclared natBlock natBlock)) 2
     (some ("DECLINED: Nat literals are read as Nat.zero and Nat.succ, and the file's Nat is not the pinned basis" ++
       "; the file also declares Nat more than once")),
   -- (0.6.2) names declared twice outside the failing rule's closure are not said
   litCheck "pin-names-redeclared-outside-the-Nat.add-closure-not-said" (runBytes (fileRedeclared natBlock)) 2
     (some (opLine "Nat.add")),
   litCheck "pin-names-redeclared-outside-the-basis-closure-not-said" (runBytes (fileRedeclared natBlockBare)) 2
     (some ProvedCore.Reader.natBasisLine),
   ("pin-names-redeclared-outside-control", ProvedCore.Reader.redeclaredName? (declsOf (fileRedeclared natBlock)) == some "d1"),
   ("pin-no-redeclared-name-nothing-added", ProvedCore.Reader.redeclaredName? (declsOf fileTwoOps) == none &&
      ProvedCore.Reader.redeclaredNote ["Nat.add"] (declsOf fileTwoOps) == ""),
   -- the mechanism, with tables made here
   (s!"pin-own-table-passes", ownBasis ≠ "" && ownAdd ≠ "" && ownMul ≠ "" &&
      ProvedCore.Reader.natPinsDecline [ownBasis] [("Nat.add", [ownAdd]), ("Nat.mul", [ownMul])] craftedDs == none),
   ("pin-own-table-swapped-variants-decline",
      ProvedCore.Reader.natPinsDecline [ownBasis] [("Nat.add", [ownMul]), ("Nat.mul", [ownAdd])] craftedDs ==
        some (opLine "Nat.add")),
   ("pin-own-table-second-variant-counts",
      ProvedCore.Reader.natPinsDecline [ownBasis] [("Nat.add", ["x", ownAdd]), ("Nat.mul", [ownMul])] craftedDs == none),
   ("pin-own-table-no-variant-declines",
      ProvedCore.Reader.natPinsDecline [ownBasis] [("Nat.add", []), ("Nat.mul", [ownMul])] craftedDs ==
        some (opLine "Nat.add")),
   ("pin-own-table-unlisted-op-declines",
      ProvedCore.Reader.natPinsDecline [ownBasis] [("Nat.add", [ownAdd])] craftedDs == some (opLine "Nat.mul")),
   ("pin-own-table-basis-first",
      ProvedCore.Reader.natPinsDecline [ownAdd] [("Nat.add", [ownAdd]), ("Nat.mul", [ownMul])] craftedDs ==
        some ProvedCore.Reader.natBasisLine),
   ("pin-own-table-no-basis-declines",
      ProvedCore.Reader.natPinsDecline [] [("Nat.add", [ownAdd]), ("Nat.mul", [ownMul])] craftedDs ==
        some ProvedCore.Reader.natBasisLine),
   -- the closure
   (s!"pin-closure-block-add-mul-only ({(textLines closure).length} lines)",
      (textLines closure).length == 3 &&
        ((textLines closure).headD "").startsWith "(induct (types (type \"Nat\" (names) " &&
        ((textLines closure).getD 1 "").startsWith "(defn \"Nat.add\" " &&
        ((textLines closure).getD 2 "").startsWith "(defn \"Nat.mul\" " &&
        !(textLines closure).any (·.startsWith "(defn \"X\"") && !(textLines closure).any (·.startsWith "(defn \"big\"")),
   (s!"pin-closure-of-Nat.add-alone ({(textLines (textOf ["Nat.add"] fileClosure)).length} lines)",
      (textLines (textOf ["Nat.add"] fileClosure)).length == 2),
   (s!"pin-closure-follows-a-helper ({(textLines helper).length} lines)",
      (textLines helper).length == 3 && ((textLines helper).getD 1 "").startsWith "(defn \"H\" "),
   (s!"pin-closure-file-order-and-line-feeds", closure.endsWith "\n" && !closure.startsWith "\n"),
   ("pin-closure-no-root-empty", textOf [] fileClosure == ""),
   ("pin-budget-0-none", ProvedCore.Reader.natClosureTextUpTo 0 ["Nat.add"] closureDs == none),
   ("pin-budget-10-none", ProvedCore.Reader.natClosureTextUpTo 10 ["Nat.add"] closureDs == none),
   (s!"pin-budget-text-length-enough", closure ≠ "" &&
      ProvedCore.Reader.natClosureTextUpTo closure.length ["Nat.add", "Nat.mul"] closureDs == some closure),
   ("pin-budget-no-declarations-empty-text", ProvedCore.Reader.natClosureTextUpTo 0 ["Nat.add"] #[] == some ""),
   ("pin-quote-escapes", ProvedCore.Reader.pinQuote "a\"b\\c" == "\"a\\\"b\\\\c\"" &&
      ProvedCore.Reader.pinQuote "x\ny" == "\"x\\u{a}y\"" && ProvedCore.Reader.pinQuote "α" == "\"α\""),
   ("pin-quote-distinguishes", ProvedCore.Reader.pinQuote "a\\u{a}" ≠ ProvedCore.Reader.pinQuote "a\n"),
   -- the generated table
   (s!"pin-table-basis-one-text ({basis.length})", basis.length == 1 &&
      ((basis.headD "").startsWith "(induct (types (type \"Nat\" (names) ") && (basis.headD "").endsWith "\n"),
   (s!"pin-table-ops-in-natOpNames-order ({ops.map (·.1)})", ops.map (·.1) == ProvedCore.Reader.natOpNames),
   (s!"pin-table-Nat.add-and-Nat.mul-pinned ({addVs.length}, {mulVs.length} variants)",
      !addVs.isEmpty && !mulVs.isEmpty &&
        addVs.all (fun v => (textLines v).any (·.startsWith "(defn \"Nat.add\" ")) &&
        mulVs.all (fun v => (textLines v).any (·.startsWith "(defn \"Nat.mul\" "))),
   ("pin-table-every-line-a-declaration", (basis ++ (ops.map (·.2)).flatten).all fun t =>
      t.endsWith "\n" && (textLines t).all fun l =>
        l.startsWith "(defn " || l.startsWith "(thm " || l.startsWith "(induct "),
   ("pin-table-each-op-variant-holds-its-op", ops.all fun (op, vs) =>
      vs.all fun v => (textLines v).any fun l =>
        l.startsWith ("(defn " ++ ProvedCore.Reader.pinQuote op ++ " ") ||
          l.startsWith ("(thm " ++ ProvedCore.Reader.pinQuote op ++ " ")),
   ("pin-hand-written-add-mul-not-pinned",
      ProvedCore.Reader.natPinsDecline basis ops (declsOf fileBigOk) == some (opLine "Nat.add"))]

/-! ## (0.9.1) The reader's own passes, against the vendored ones they replace -/

/-- Every level of depth `n` at most over 0, `u` and `v`. -/
def levelsTo : Nat → List Level
  | 0 => [.zero, .param "u", .param "v"]
  | n + 1 =>
    let ls := levelsTo n
    ls ++ ls.map .succ ++ ls.flatMap fun a => ls.flatMap fun b => [.max a b, .imax a b]

def isZero? (l : Level) : Option Bool :=
  match (ProvedCore.Reader.Rewrite.isZero 100 l).run { budget := 100000 } with
  | .ok (b, _) => some b
  | .error _ => none

instance : Inhabited Fragment.Expr := ⟨.bvar 0⟩
instance : Inhabited Level := ⟨.zero⟩

/-- Terms by random choice, parts of the ones made before among them, so that they are stored in fewer parts than they have as trees; 600 nodes as a tree at most, since con-leche's functions, with which they are
compared, go over trees. -/
def randomTerms (seed n : Nat) : Array Fragment.Expr := Id.run do
  let ls := (levelsTo 1).toArray
  let mut s := seed
  let mut out : Array (Fragment.Expr × Nat) := #[(.bvar 0, 1), (.bvar 1, 1), (.bvar 4, 1), (.sort (.param "u"), 1), (.const "c" [.param "v"], 1), (.const "d" [], 1)]
  for _ in [0:n] do
    s := (s * 1103515245 + 12345) % 2147483648
    let old (k : Nat) := out[out.size - 1 - (s / k) % (min 12 out.size)]!
    let (a, b, c) := (old 19, old 23, old 29)
    let m := a.2 + b.2 + c.2 + 1
    out := out.push (match if m ≤ 600 then (s / 65536) % 9 else (s / 65536) % 3 with
      | 0 => (.bvar ((s / 7) % 6), 1)
      | 1 => (.sort (ls[(s / 11) % ls.size]!), 1)
      | 2 => (.const "c" [ls[(s / 13) % ls.size]!, ls[(s / 17) % ls.size]!], 1)
      | 3 | 4 => (.app a.1 b.1, m)
      | 5 => (.lam a.1 b.1, m)
      | 6 | 7 => (.pi a.1 b.1, m)
      | _ => (.letE a.1 b.1 c.1, m))
  return out.map (·.1)

/-- (0.17.0) The operations of the search for a projection's type on `es`, all with one memory: each is con-leche's function, term for term. Asked of every term with two numbers, and with two lists of level arguments and two lists of parameters, so that an answer kept
for one is a wrong one for the other. How many were compared. -/
def operationsAgree (es : Array Fragment.Expr) : Option Nat :=
  open ProvedCore.Reader.Rewrite in
  let lists : List (List Fragment.Name × List Level) :=
    [(["u", "v"], [.succ (.param "w"), .max (.param "u") (.param "v")]), (["u", "v"], [.param "v", .param "u"]), (["v", "u"], [.succ (.param "w"), .max (.param "u") (.param "v")])]
  let all : E (Bool × Nat) := do
    let mut ok := true
    let mut n := 0
    for i in [0:es.size] do
      let e := es[i]!
      let a := es[(i * 7 + 3) % es.size]!
      let b := es[(i * 5 + 2) % es.size]!
      let t ← toCore e
      let k := i % 3
      let same (x : ProvedCore.Tm) (y : Fragment.Expr) : E Bool := do
        pure (x == (← toCore y) && (← ofCore x) == y)
      for m in [1, 2] do
        ok := ok && (← same (← lift 100 m t k) (e.liftN m k))
        ok := ok && (← mentionsBelow 100 t m k) == (List.range m).any fun x => e.usesVar (k + x)
        -- to take unused variables out is to undo a lift
        ok := ok && (← same (← lowerGo m 100 (← lift 100 m t k) k) e)
      ok := ok && (← same (← lowerGo 1 100 (← lift 100 2 t k) k) (e.liftN 1 k))
      for x in [a, b] do
        ok := ok && (← same (← instGo (← toCore x) 100 t k) (e.inst x k))
      for (ps, ls) in lists do
        ok := ok && (← same (← instL ps (ls.map fun l => (ProvedCore.Lev.ofLevel l).1) 100 t) (e.instL ps ls))
      n := n + 12
    pure (ok, n)
  match all.run { budget := 100000000 } with
  | .ok ((true, n), _) => some n
  | _ => none

/-- (0.17.0) **The answer does not depend on what is remembered**: each operation on each term of `es`, with each depth from 0 to 12, gives with a memory filled by all of them (and at a depth of 100 first) what it gives with an empty one: the same term, or "too deep" both times. How many were
compared, and how many of them were too deep. -/
def depthsAgree (es : Array Fragment.Expr) : Option (Nat × Nat) :=
  open ProvedCore.Reader.Rewrite in
  let us := [ProvedCore.Lev.succ (.param "w"), .param "u"]
  let ops (e a : Fragment.Expr) (k d : Nat) : List (E ProvedCore.Tm) :=
    [do lift d 2 (← toCore e) k, do instGo (← toCore a) d (← toCore e) k, do instL ["u", "v"] us d (← toCore e), do lowerGo 1 d (← toCore e) k,
      do pure (.bvar (if ← mentionsBelow d (← toCore e) 2 k then 1 else 0))]
  let said (x : Except String (ProvedCore.Tm × Work)) : Option (Except String ProvedCore.Tm) := match x with
    | .ok (t, _) => some (.ok t)
    | .error m => if m == depthMsg then some (.error m) else none
  Id.run do
    let mut w : Work := { budget := 1000000000 }
    let mut n := 0
    let mut deep := 0
    for warm in [true, false] do
      for i in [0:es.size] do
        let e := es[i]!
        let a := es[(i * 7 + 3) % es.size]!
        for d in (if warm then [100] else List.range 13) do
          for op in ops e a (i % 3) d do
            let x := op.run w
            unless warm do
              match said x, said (op.run { budget := 1000000000 }) with
              | some (.ok s), some (.ok t) => if s != t then return none
              | some (.error _), some (.error _) => deep := deep + 1
              | _, _ => return none
              n := n + 1
            if let .ok (_, w') := x then w := w'
    return some (n, deep)

/-- A name table by random choice (a linear congruential generator), with parts that make different names print alike. -/
def randomNames (seed : Nat) : Array Export.NameEnt := Id.run do
  let parts := #["a", "1", "2x", "1».«2x", "", "a.1", "«a", "1».«1", "α", "2x».«1"]
  let mut s := seed
  let mut out : Array Export.NameEnt := #[.anon]
  for _ in [0:12] do
    s := (s * 1103515245 + 12345) % 2147483648
    let r := s / 256
    let pre := r % out.size
    let r := r / 16
    out := out.push (if r % 4 == 0 then .num pre (r / 4 % 3) else .str pre (parts.getD (r / 4 % 10) ""))
  return out

/-- Do `nameTable` and `Read.nameStrings` say the same of a table: the same strings, or both a clash? -/
def namesAgree (ns : Array Export.NameEnt) : Bool :=
  match ProvedCore.Reader.nameTable ns 0, Read.nameStrings ns with
  | .ok a, (b, none) => a == b
  | .error e, (_, some _) => e.startsWith "DECLINED: two different names both render as "
  | _, _ => false

def namesClash (ns : Array Export.NameEnt) : Bool := (Read.nameStrings ns).2.isSome

/-- What the scan says of a file of these lines: `none` for nothing. -/
def scanSays (ls : List String) : Option (Nat × Bool) :=
  match ProvedCore.Reader.scan ("\n".intercalate ls).toUTF8 with
  | .ok () => none
  | .error (l, .malformed _) => some (l, true)
  | .error (l, .declined _) => some (l, false)

def readerPassCases : List (String × Bool) :=
  let lv := levelsTo 2
  let tables := (List.range 4000).map randomNames
  let clashes := (tables.filter namesClash).length
  let str (n : Nat) := "\"" ++ String.ofList (List.replicate n 'a') ++ "\""
  let digits (n : Nat) := String.ofList (List.replicate n '7')
  let quoted (n : Nat) := "\"" ++ digits n ++ "\""
  let escaped (n : Nat) := "\"" ++ String.join (List.replicate n "\\u0037") ++ "\""
  let obj (n : Nat) := "{" ++ ",".intercalate ((List.range n).map fun i => s!"\"{i}\":0") ++ "}"
  [(s!"rewrite-isZero-is-the-level-procedure's ({lv.length} levels)",
      lv.length > 1000 && lv.all (fun l => isZero? l == Checker.Level.eqD l .zero) && lv.any (isZero? · == some true) && lv.any (isZero? · == some false)),
   ("rewrite-operations-are-the-fragment's", [1, 2, 3, 4].all fun seed => operationsAgree (randomTerms seed 400) == some (12 * 406)),
   ("rewrite-answers-do-not-depend-on-the-memory", [1, 2].all fun seed => match depthsAgree (randomTerms seed 120) with
      | some (n, deep) => n == 126 * 13 * 5 && 1000 < deep && 1000 < n - deep
      | none => false),
   (s!"names-as-the-vendored-pass ({tables.length} tables, {clashes} with a clash)",
      tables.all namesAgree && 50 < clashes && clashes < 3900),
   ("scan-passes-what-is-in-order", scanSays ["{\"meta\":{}}", "{\"ie\":0,\"strVal\":\"\\ud83d\\ude00 \\u00e9 \\\\ud800 \\\"\"}"] == none),
   ("scan-lone-surrogates", scanSays ["{}", "\"\\ud800\""] == some (2, true) && scanSays ["\"\\udc00\""] == some (1, true) &&
      scanSays ["\"\\ud800\\u0041\""] == some (1, true) && scanSays ["\"\\ud800\\ud800\""] == some (1, true) && scanSays ["\"\\udbff\\udfff\""] == none),
   ("scan-caps", scanSays [str 20000] == none && scanSays [quoted 10000] == none && scanSays [quoted 10001] == some (1, false) &&
      scanSays [escaped 10001] == some (1, false) && scanSays ["\"7a" ++ digits 10000 ++ "\""] == none && scanSays [digits 10000] == none &&
      scanSays [digits 10001] == some (1, false) && scanSays ["[]", obj 64] == none && scanSays ["[]", obj 65] == some (2, true)),
   ("scan-header-objects-not-counted", scanSays ["{\"meta\":" ++ obj 1000 ++ "}"] == none && scanSays [obj 65] == some (1, true)),
   ("scan-reads-no-bracket-in-a-string", scanSays ["{\"a\":\"" ++ String.ofList (List.replicate 100 ':') ++ "{[\"}"] == none),
   ("scan-ends-with-the-file", scanSays ["\"abc"] == none && scanSays ["\"abc\\"] == none && scanSays ["\"\\u12"] == none && scanSays [""] == none)]

/-- (name, passed) for every test of this group; the runner fails an empty list. -/
def cases : List (String × Bool) := readingCases ++ readerCases ++ pinCases ++ readerPassCases

end WidenTests.Lit
