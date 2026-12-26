/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.5.0 (2026-12-03).
This package's layer around the vendored reader.
What it does, and what is trusted in it, is said below the imports.
0.6.1 (2026-12-21): a pin's decline line says when the file declares a name more than once
(`redeclaredNote`); docstrings (which operations Lean's kernel computes natively).
0.6.2 (2026-12-21): the name it gives is one declared twice inside the failing rule's closure, not anywhere in the file.
0.9.0 (2026-12-23): string literals are read (`StrLit.lean`, `strLiteralGuard`, `strPinDecline?`), and projections whose type
depends on an earlier field.
0.9.1 (2026-12-23): `ReaderScan.lean` before the parser, `nameTable` and `Rewrite.lean` in place of the vendored
`Read.nameStrings` and `Translate.run`, the pins compared whatever the order of the file's declarations.
0.9.2 (2026-12-23): every name charged to a pin's budget before it is written; the header's strings are no numbers (`ReaderScan.lean`).
-/
import Checker.Export
import Checker.Filter
import Checker.Read
import Checker.Translate
import Std.Data.HashMap
import Std.Data.HashSet
import ProvedCore.NatLit
import ProvedCore.NatPin
import ProvedCore.StrLit
import ProvedCore.StrPin
import ProvedCore.ReaderScan
import ProvedCore.Rewrite

/-!
# proved-core's reader layer (0.5.0): Nat literals, the front door, the large-literal guard

**Trusted by `check`, and outside every theorem** (`verifyBytes`, VerifyBytes.lean, does not trust it: what is found is compared with the bytes of the file, and Lean's own constants are asked for there, with a proof, in the place of the literal pins below: 0.14.0. That Lean's
kernel would take each projection as it stands is not among the things a yes of `verifyBytes` says; the guard for it, `Rewrite.guardHit`, is this reader's), like the vendored reader it wraps: the theorems are about the
declarations it produces, and that these are what the file says is not proved. The core checks what comes out, so a wrong reading that is
ill-typed is no yes; one that is well-typed and says something else would be a yes to that. It reads a
lean4export 3.1 stream with the vendored small checker 0.3.2's parser and tables (`Export.parseBytes`, `Read.levelTerms`,
`Read.hasProj`, unchanged) and differs from that checker's reader in these places (from the fourth on, see below):

1. **Nat literals are read** (`readNode`): a `natVal n` node becomes `natLitTerm n`
   (`ProvedCore.NatLit`: a `Nat.succ` chain up to 256, `Nat.add (Nat.mul 257 q) r` above; the
   reading proved to denote `n`), where 0.3.2's `Read.exprTerms` gives no term (`readNode_natVal` ties the literal case to
   `natLitTerm`). Since 0.9.0 a string literal is read too (5 below). The other nodes are read as `Read.exprTerms` reads
   them.
2. **The front door** (`frontDoorReasons`) is 0.3.2's `Filter.reasons` without the reasons
   this version widens (`widenedReasons`: `natLit` from 0.5.0, `reflexive` from 0.6.0, `strLit` from 0.9.0). Every
   other reason still declines the file.
3. **The large-literal guard** (`largeLiteralGuard`): a literal above 256 is read with
   `Nat.add` and `Nat.mul`, so, before translation and in file order, a declaration record
   whose root expressions reach such a literal while `Nat.add` or `Nat.mul` is not declared
   by an earlier record declines the whole file (exit 2) with one line.

`readBytes` is the one entry point (parse, front door, name clash, guard, translation, the
literal pins; the same lines and exit codes as 0.4.1's `ProvedCoreMain.readFile` otherwise);
`readFile` wraps it for a path. Since 0.9.0 it also reads string literals and rewrites more projections, and since 0.9.1 `Rewrite.lean` rewrites them
all.

**0.5.0 (with the literal pins)**
4. Lean's kernel (and nanoda) read a literal as `Nat`'s constructor numeral BY NAME
and compute a fixed list of `Nat` operations natively, by name, on literal arguments. So, once
literals are read, a file that redefines `Nat` itself or one of those operations could make a
literal-dependent statement true under its own definitions and false natively (without the pins,
`Nat.add := fun x y => x` made `(1000 : Nat) = 0` provable by `Eq.refl 0`, and `Nat.succ := fun x
=> x` made `(5 : Nat) = 0` provable). Whenever a file holds ANY Nat literal and its translation
succeeds (`pinDecline?`), (1) the canonical text (`natClosureTextUpTo`) of the closure of
`Nat.zero` and `Nat.succ` (the `Nat` block) must be the pinned basis, else the file is declined
with `natBasisLine`; (2) for each operation of `natOpNames`, in the order of that list (`Nat.pred` first,
then the kernel's list, `Nat.log2` last; the kernel computes neither `Nat.pred` nor `Nat.log2`, pinned out
of caution), that the file declares, the canonical text of its closure must be one of that operation's pinned
variants (an operation with none always declines), else the file is declined with
`natOpLine op`. The first failing rule gives the one line (exit 2); when the rule's closure declares a name
more than once the line ends by saying so (0.6.1, `redeclaredNote`). The closure is under "names a
constant in any of its terms" (types, values, constructor and recursor types, rule right-hand
sides; a declaration that declares a needed name is taken whole, so a block counts whole), one
declaration per line, compared whatever the order of the lines (0.9.1; until 0.9.0 in file order). The pins (`ProvedCore.NatPin`) are generated by
a program of this project (not published) from the String-kept first subject and the swapped slice of all 28 propositions of ✱9 (both
Lean 4.34.1 exports) and regenerated and compared byte for byte by this project's build
script. They replace 0.5.0's first, narrower pin, which compared one text for the closure of
`Nat.add` and `Nat.mul` together and only when a literal above 256 occurred: `Nat.add` and
`Nat.mul` are now pinned each on its own by rule 2, beside the other operations. What remains
outside Lean: that Lean 4.34.1's definitions of `Nat` and of those operations (the pinned terms)
are the numbers and the operations their names say, a fact of Lean's library, not proved here. A
literal-free file is not checked (parity with 0.4.1 kept): a literal-free file whose nonstandard
operation Lean would accelerate can still diverge from the referees, as before (a known limit,
recorded). When the translation fails, nothing is compared: that path never accepts (exit 1 or
2). `readBytesUnpinned` is `readBytes` without step 4 (the pins' generator reads with it).

**0.9.0: string literals and dependent projections.** 5. A string literal is read as `String.ofList` of the list of its
characters, each `Char.ofNat` of its code (`strLitShared`, whose term is proved to stand for the string,
`strDenote_shared`): what Lean's kernel unfolds a literal to. Three rules go with it, as with numbers: the constants it
is read with have to be declared before the first record that holds one (`strLiteralGuard`; a character above 256 counts
as a large literal too); the pins of the `Nat` operations apply, since a character is read as a number; and what the
file declares as `String.ofList`, `Char.ofNat` and `List`, with everything they use, has to be Lean 4.34.1's
(`strPinDecline?`), or a file could make two different strings equal and state it. In that comparison a theorem counts
with its statement alone: its proof is checked by the core, and no reading depends on which proof it is.
6. A projection whose type mentions an earlier field is rewritten too; such a file was declined.

**0.9.1: what a file made to be awkward can cost, and two strings that were one.** A string literal of more than 10,000 characters in a
declaration declines the file before it is written out (it was declined for its depth, after). 7. A look at the bytes before they are parsed (`ReaderScan.lean`)
refuses what the vendored parser would read wrongly or slowly. 8. `nameTable` in place of `Read.nameStrings`: the same strings and the same
clash, with no key kept for each prefix, and two caps (`namesMax`, and `nameMax` for a name that is used) with a plain decline. 9. `Rewrite.lean` in place of
`Translate.run`: the same terms, on a budget, and a projection out of a recursive structure written rightly. 10. Two exports of one library
list the same declarations in different orders, and Lean 4.34.1's own were declined for it: the pins of the numbers are now compared as sets of lines, as
the pin of the strings was. What whole runs of `check` take on files made to be hard is in README.md; the time of each pass is not published.
-/

namespace ProvedCore.Reader

open Fragment
open Checker

/-- A reader outcome that ends the run: the exit code and the message lines (unescaped). -/
structure Outcome where
  code : UInt32
  lines : List String

/-! ## The node table -/

/-- `Read.exprTerms`'s per-node step (0.3.2, `Checker/Read.lean` 104-116) plus the literal case:
the term of one expression node, given the terms of the nodes before it (`get`). The caller
skips nodes above a projection, as `Read.exprTerms` does. -/
def readNode (names : Array String) (levels : Array Level) (get : Nat → Option Expr) :
    Export.ExprEnt → Option Expr
  | .bvar k => some (.bvar k)
  | .sort u => some (.sort (levels.getD u .zero))
  | .const n us => some (.const (names.getD n "") (us.map fun i => levels.getD i .zero))
  | .app f a => do pure (.app (← get f) (← get a))
  | .lam _ _ t b => do pure (.lam (← get t) (← get b))
  | .forallE _ _ t b => do pure (.pi (← get t) (← get b))
  | .letE _ _ t v b => do pure (.letE (← get t) (← get v) (← get b))
  | .natVal n => some (natLitShared n).1
  | .strVal s => some (strLitShared s).1
  | _ => none

/-- The reader reads a literal node as the proved reading. -/
theorem readNode_natVal (names : Array String) (levels : Array Level) (get : Nat → Option Expr)
    (n : Nat) : readNode names levels get (.natVal n) = some (natLitTerm n) := congrArg some (natLitShared n).2

/-- (0.9.0) And a string literal node as `Numbers.strLit`. -/
theorem readNode_strVal (names : Array String) (levels : Array Level) (get : Nat → Option Expr)
    (s : String) : readNode names levels get (.strVal s) = some (Numbers.strLit s) := congrArg some (strLitShared s).2

/-- (0.9.1) The longest string literal that is written out, in characters. A shorter one can still make a term deeper than the core's bound (`termDepth`), which is then declined there.
-/
def strLitMax : Nat := 10000

def longStr : Export.ExprEnt → Bool
  | .strVal s => decide (strLitMax < s.length)
  | _ => false

/-- `Read.exprTerms` with `readNode`: the term of every node above no projection. (0.9.1) A string literal longer than
`strLitMax` has none, nor has what is above it: `strLiteralGuard` declines a file in which a declaration reaches one. -/
def exprTermsLit (names : Array String) (levels : Array Level) (exprs : Array Export.ExprEnt)
    (proj : Array Bool) : Array (Option Expr) :=
  exprs.foldl (fun (acc : Array (Option Expr)) e =>
    acc.push (if proj.getD acc.size false || longStr e then none else readNode names levels (acc.getD · none) e)) #[]

/-- The declarations of a file, literals read and projections rewritten (`Rewrite.go`). -/
def translateRunLit (f : Export.File) (names : Array String) (depth : Nat := Rewrite.depthBound)
    (budget : Nat := Rewrite.rewriteBudget) : Except Translate.Failure Rewrite.Result :=
  let proj := Read.hasProj f.exprs
  let exprF := exprTermsLit names (Read.levelTerms names f.levels) f.exprs proj
  Rewrite.go ⟨names, f.exprs, proj, exprF, depth⟩ f.decls.toList {} (.new budget f.exprs.size) #[]

/-! ## The names (0.9.1) -/

/-- The longest name that a term, a level or a declaration may use, in bytes: names are compared and hashed at every step of the
core. (A longer one that nothing uses is no reason to decline.) -/
def nameMax : Nat := 4000

/-- The most bytes the names of a file of `size` bytes may have together. A declaration's name is stored whole, with its prefixes, so a file
that is one long chain of names could ask for its square. -/
def namesMax (size : Nat) : Nat := 4 * size + 1000000

/-- What stands in the table for a name: the string (`Read.nameStrings`' own), and the index of the first name that is the
same, prefix by prefix. -/
structure NameRow where
  text : String
  same : Nat

/-- Every name's string, as `Read.nameStrings` makes them; or the line that declines the file: all names together
too long, or two different names with one string. Two names are the same when their last parts are and their prefixes are
the same names, which is asked of a table of what was met. -/
def nameTable (names : Array Export.NameEnt) (size : Nat) : Except String (Array String) := do
  let mut rows : Array NameRow := #[]
  let mut met : Std.HashMap Export.NameEnt Nat := {}
  let mut seen : Std.HashMap String Nat := {}
  let mut total := 0
  let mut clash : Option String := none
  let mut i := 0
  for e in names do
    let pre := rows.getD (Read.preOf e) ⟨"", 0⟩
    let text := match e with
      | .anon => ""
      | .str _ c => if pre.text == "" then Read.componentString c else pre.text ++ "." ++ Read.componentString c
      | .num _ n => if pre.text == "" then toString n else pre.text ++ "." ++ toString n
    total := total + text.utf8ByteSize
    if total > namesMax size then throw s!"DECLINED: the file's names have more than {namesMax size} bytes together"
    let key : Export.NameEnt := match e with
      | .anon => .anon
      | .str _ c => .str pre.same c
      | .num _ n => .num pre.same n
    let same := met.getD key i
    if same == i then met := met.insert key i
    match seen[text]? with
    | some j => if j != same && clash.isNone then clash := some text
    | none => seen := seen.insert text same
    rows := rows.push ⟨text, same⟩
    i := i + 1
  if let some s := clash then throw s!"DECLINED: two different names both render as {s}"
  return rows.map (·.text)

/-- The names (by index) that a declaration record holds: those it declares, its level parameters, the constructors it lists. -/
def recordAllNames : Export.DeclEnt → List Nat
  | .axiomD cv _ => cv.name :: cv.levelParams
  | .defnD cv .. => cv.name :: cv.levelParams
  | .thmD cv .. => cv.name :: cv.levelParams
  | .opaqueD cv .. => cv.name :: cv.levelParams
  | .quotD cv _ => cv.name :: cv.levelParams
  | .indD b => (b.types.flatMap fun t => t.cv.name :: t.cv.levelParams ++ t.ctors) ++
      (b.ctors.flatMap fun c => c.cv.name :: c.cv.levelParams ++ c.induct.toList) ++
      b.recs.flatMap fun r => r.cv.name :: r.cv.levelParams ++ r.rules.map (·.ctor)

/-- The line that declines a file in which a name longer than `nameMax` is used. -/
def longNameGuard (f : Export.File) (names : Array String) : Option String :=
  let long (n : Nat) : Bool := decide (nameMax < (names.getD n "").utf8ByteSize)
  if !names.any (nameMax < ·.utf8ByteSize) then none
  else if f.levels.any (fun | .param n => long n | _ => false) ||
      f.exprs.any (fun | .const n _ => long n | .proj n _ _ => long n | _ => false) ||
      f.decls.any (fun (d, _) => (recordAllNames d).any long)
    then some s!"DECLINED: a name of more than {nameMax} bytes is used"
  else none

/-! ## The front door -/

/-- The front-door reasons this version no longer declines (0.5.0: Nat literals; 0.6.0: reflexive
blocks, whose fields the core now checks, `InductSpec.posHead`; 0.9.0: string literals). A block that is also nested or
mutual is still declined for that reason. -/
def widenedReasons : List String := ["natLit", "reflexive", "strLit"]

/-- 0.3.2's front door without the widened reasons. -/
def frontDoorReasons (f : Export.File) : List String :=
  (Filter.reasons f).filter (· ∉ widenedReasons)

/-! ## The large-literal guard -/

/-- For every expression node: does it reach a Nat literal above `natLitSmall`? Children have
smaller indices than their parents (the stream has no forward references), so one pass in order
suffices, as in `Read.hasProj`. -/
def bigLitBelow (exprs : Array Export.ExprEnt) : Array Bool :=
  exprs.foldl (fun (acc : Array Bool) e =>
    let h := match e with
      | .natVal n => decide (natLitSmall < n)
      | .strVal s => s.toList.any fun c => decide (natLitSmall < c.toNat)
      | .app f a => acc.getD f false || acc.getD a false
      | .lam _ _ t b => acc.getD t false || acc.getD b false
      | .forallE _ _ t b => acc.getD t false || acc.getD b false
      | .letE _ _ t v b => acc.getD t false || acc.getD v false || acc.getD b false
      | .proj _ _ s => acc.getD s false
      | _ => false
    acc.push h) #[]

/-- A declaration record's root expressions: a definition's or theorem's type and value (and
the other kinds' type, and value where they have one); a block's type formers', constructors'
and recursors' types and its rules' right-hand sides. -/
def recordRoots : Export.DeclEnt → List Nat
  | .axiomD cv _ => [cv.type]
  | .defnD cv v .. => [cv.type, v]
  | .thmD cv v _ => [cv.type, v]
  | .opaqueD cv v .. => [cv.type, v]
  | .quotD cv _ => [cv.type]
  | .indD b => b.types.map (·.cv.type) ++ b.ctors.map (·.cv.type) ++
      b.recs.foldr (fun x acc => x.cv.type :: x.rules.map (·.rhs) ++ acc) []

/-- The names a declaration record declares (name-table indices). -/
def recordNames : Export.DeclEnt → List Nat
  | .axiomD cv _ => [cv.name]
  | .defnD cv .. => [cv.name]
  | .thmD cv .. => [cv.name]
  | .opaqueD cv .. => [cv.name]
  | .quotD cv _ => [cv.name]
  | .indD b => b.types.map (·.cv.name) ++ b.ctors.map (·.cv.name) ++ b.recs.map (·.cv.name)

/-- The name a guard message gives a record: its constant's; a block's first type former's. -/
def recordName (names : Array String) : Export.DeclEnt → String
  | .indD b => match b.types with
    | t :: _ => names.getD t.cv.name ""
    | [] => "an inductive block with no type former"
  | d => match recordNames d with
    | n :: _ => names.getD n ""
    | [] => ""

/-- The large-literal guard, in file order: the first declaration record whose root
expressions reach a literal above 256 while `Nat.add` or `Nat.mul` is not declared by an
earlier record gives the one decline line; `none` when there is none. -/
def largeLiteralGuard (f : Export.File) (names : Array String) : Option String := Id.run do
  let big := bigLitBelow f.exprs
  let mut seenAdd := false
  let mut seenMul := false
  for (d, _) in f.decls do
    if (recordRoots d).any (big.getD · false) && !(seenAdd && seenMul) then
      let missing := if !seenAdd then "Nat.add" else "Nat.mul"
      return some s!"DECLINED: a Nat literal above 256 is read with Nat.add and Nat.mul, and {missing} is not declared before {recordName names d}"
    for n in recordNames d do
      if names.getD n "" == "Nat.add" then seenAdd := true
      if names.getD n "" == "Nat.mul" then seenMul := true
  return none

/-! ## The string-literal guard (0.9.0) -/

/-- For every expression node: does it reach a string literal, one of those of which `p` holds? (As `bigLitBelow`.) -/
def strLitBelow (exprs : Array Export.ExprEnt) (p : Export.ExprEnt → Bool := fun _ => true) : Array Bool :=
  exprs.foldl (fun (acc : Array Bool) e =>
    let h := match e with
      | .strVal _ => p e
      | .app f a => acc.getD f false || acc.getD a false
      | .lam _ _ t b => acc.getD t false || acc.getD b false
      | .forallE _ _ t b => acc.getD t false || acc.getD b false
      | .letE _ _ t v b => acc.getD t false || acc.getD v false || acc.getD b false
      | .proj _ _ s => acc.getD s false
      | _ => false
    acc.push h) #[]

/-- The constants a string literal is read with, besides those of a number. -/
def strLitNames : List Name := ["String.ofList", "Char.ofNat", "List.cons", "List.nil", "Char"]

/-- Does the file hold a string literal anywhere? -/
def hasStrLiteral (f : Export.File) : Bool :=
  f.exprs.any fun e => match e with
    | .strVal _ => true
    | _ => false

/-- In file order: the first declaration record whose root expressions reach a string literal while one of `strLitNames` is
not declared by an earlier record gives the one decline line; and (0.9.1, asked first) so does one that reaches a string
literal longer than `strLitMax`. -/
def strLiteralGuard (f : Export.File) (names : Array String) : Option String := Id.run do
  if !hasStrLiteral f then return none
  if f.exprs.any longStr then
    let long := strLitBelow f.exprs longStr
    for (d, _) in f.decls do
      if (recordRoots d).any (long.getD · false) then
        return some s!"DECLINED: a string literal of more than {strLitMax} characters in {recordName names d}"
  let below := strLitBelow f.exprs
  let mut missing := strLitNames
  for (d, _) in f.decls do
    if let m :: _ := missing then
      if (recordRoots d).any (below.getD · false) then
        return some s!"DECLINED: a string literal is read with {", ".intercalate strLitNames}, and {m} is not declared before {recordName names d}"
      let ns := (recordNames d).map (names.getD · "")
      missing := missing.filter fun m => !ns.contains m
    else return none
  return none

/-! ## The literal pins (0.5.0, with the literal pins)

Until 0.9.0 this section was the same text as a block of checker's `Checker/NatArith.lean`. Since 0.9.1 the closure, its cost and
the comparison differ (`checker/` is not changed any more); the canonical text of a declaration, the rules and their
lines are still the same, and `ProvedCore.NatPin` and checker's `Checker.NatPin` hold the same generated pins. -/

/-- The walks of the canonical text spend a budget: one unit for each term or level node visited, and one for each byte
that a name is written with there but for its quotes and the space before it, each name charged before it is written. A text is at least as long as what it cost, and
may be larger; `none` when the budget runs out. (Until 0.9.0 the length of names was not charged; in 0.9.1 the names in a block's lists were not, nor that a character can be written with six bytes.)
-/
abbrev PinM := StateT Nat Option

/-- Spend `n` units of the budget. -/
def pinCharge (n : Nat) : PinM Unit := do
  let b ← get
  if b < n then StateT.lift none
  set (b - n)

def pinTick : PinM Unit := pinCharge 1

/-- The bytes that `pinQuote` writes for a string between its quotes. -/
def pinQuoteSize (s : String) : Nat :=
  s.foldl (fun n c =>
    n + if c == '"' || c == '\\' then 2 else if c.toNat < 16 then 5 else if c.toNat < 32 || c.toNat == 127 then 6 else c.utf8Size) 0

def pinName (n : Name) : PinM Unit := pinCharge (pinQuoteSize n)

/-- The deepest term or level written out: no declaration of a pin is near it, and the walk of a deeper one could use up
the program's stack. -/
def pinDepth : Nat := 3000

/-- The largest number written out: no pin has a larger one, and to write one of 10,000 digits takes milliseconds. -/
def pinNumMax : Nat := 4294967296

/-- A string between double quotes, with `"` and `\` escaped and every character below U+0020
or equal to U+007F written `\u{hex}`: one-to-one, and never a line break. -/
def pinQuote (s : String) : String :=
  (s.foldl (fun acc c =>
    if c == '"' then acc ++ "\\\""
    else if c == '\\' then acc ++ "\\\\"
    else if c.toNat < 32 || c.toNat == 127 then acc ++ "\\u{" ++ String.ofList (Nat.toDigits 16 c.toNat) ++ "}"
    else acc.push c) "\"").push '"'

/-- Names, each after one space, between `(names` and `)`. -/
def pinNames (ns : List Name) : String :=
  ns.foldl (fun o n => o ++ " " ++ pinQuote n) "(names" ++ ")"

def pinOptNat : Option Nat → String
  | none => "none"
  | some n => "(some " ++ toString n ++ ")"

def pinOptName : Option Name → String
  | none => "none"
  | some n => "(some " ++ pinQuote n ++ ")"

/-- A level, written out after `o`: `z`, `(s l)`, `(max a b)`, `(imax a b)`, `(p "name")`. The first `Nat` is the depth left. -/
def pinLevel : Nat → Level → String → PinM String
  | 0, _, _ => StateT.lift none
  | _ + 1, .zero, o => do
    pinTick
    pure (o ++ "z")
  | d + 1, .succ l, o => do
    pinTick
    let o ← pinLevel d l (o ++ "(s ")
    pure (o ++ ")")
  | d + 1, .max a b, o => do
    pinTick
    let o ← pinLevel d a (o ++ "(max ")
    let o ← pinLevel d b (o ++ " ")
    pure (o ++ ")")
  | d + 1, .imax a b, o => do
    pinTick
    let o ← pinLevel d a (o ++ "(imax ")
    let o ← pinLevel d b (o ++ " ")
    pure (o ++ ")")
  | _ + 1, .param n, o => do
    pinTick
    pinName n
    pure (o ++ "(p " ++ pinQuote n ++ ")")

/-- Levels, each after one space. -/
def pinLevels : List Level → String → PinM String
  | [], o => pure o
  | l :: ls, o => do
    let o ← pinLevel pinDepth l (o ++ " ")
    pinLevels ls o

/-- A term, written out after `o` (every constructor of the fragment's `Expr`, constant names and
their levels included), with every constant name it names put in front of `cs`. The first `Nat` is the depth left. -/
def pinExpr : Nat → Expr → String → List Name → PinM (String × List Name)
  | 0, _, _, _ => StateT.lift none
  | _ + 1, .bvar i, o, cs => do
    pinTick
    if pinNumMax < i then StateT.lift none
    pure (o ++ "(bvar " ++ toString i ++ ")", cs)
  | _ + 1, .sort l, o, cs => do
    pinTick
    let o ← pinLevel pinDepth l (o ++ "(sort ")
    pure (o ++ ")", cs)
  | _ + 1, .const c ls, o, cs => do
    pinTick
    pinName c
    let o ← pinLevels ls (o ++ "(const " ++ pinQuote c ++ " (levels")
    pure (o ++ "))", c :: cs)
  | d + 1, .app f a, o, cs => do
    pinTick
    let (o, cs) ← pinExpr d f (o ++ "(app ") cs
    let (o, cs) ← pinExpr d a (o ++ " ") cs
    pure (o ++ ")", cs)
  | d + 1, .lam A b, o, cs => do
    pinTick
    let (o, cs) ← pinExpr d A (o ++ "(lam ") cs
    let (o, cs) ← pinExpr d b (o ++ " ") cs
    pure (o ++ ")", cs)
  | d + 1, .pi A B, o, cs => do
    pinTick
    let (o, cs) ← pinExpr d A (o ++ "(pi ") cs
    let (o, cs) ← pinExpr d B (o ++ " ") cs
    pure (o ++ ")", cs)
  | d + 1, .letE T v b, o, cs => do
    pinTick
    let (o, cs) ← pinExpr d T (o ++ "(let ") cs
    let (o, cs) ← pinExpr d v (o ++ " ") cs
    let (o, cs) ← pinExpr d b (o ++ " ") cs
    pure (o ++ ")", cs)

/-- A constant's name, level parameters and type, written after `o`. -/
def pinFConst (c : Translate.FConst) (o : String) (cs : List Name) : PinM (String × List Name) := do
  pinName c.name
  for n in c.lparams do pinName n
  pinExpr pinDepth c.type (o ++ pinQuote c.name ++ " " ++ pinNames c.lparams ++ " ") cs

/-- The numbers of a block's records. -/
def pinBlockNumbers (types : List Translate.FIndType) (ctors : List Translate.FCtor) (recs : List Translate.FRec) : List Nat :=
  (types.flatMap fun t => [t.numParams, t.numIndices]) ++ (ctors.flatMap fun c => [c.numParams, c.numFields, c.cidx.getD 0]) ++
    recs.flatMap fun r => [r.numParams, r.numMotives, r.numMinors, r.numIndices] ++ r.rules.map (·.nfields)

/-- One translated declaration, written out with every field, on one line, with the constant
names its terms name (types, values, constructor and recursor types, rule right-hand sides). -/
def pinDecl : Translate.FDecl → PinM (String × List Name)
  | .defn c v => do
    let (o, cs) ← pinFConst c "(defn " []
    let (o, cs) ← pinExpr pinDepth v (o ++ " ") cs
    pure (o ++ ")", cs)
  | .thm c v => do
    let (o, cs) ← pinFConst c "(thm " []
    let (o, cs) ← pinExpr pinDepth v (o ++ " ") cs
    pure (o ++ ")", cs)
  | .induct types ctors recs => do
    if pinBlockNumbers types ctors recs |>.any (pinNumMax < ·) then StateT.lift none
    let mut o := "(induct (types"
    let mut cs : List Name := []
    for t in types do
      for n in t.ctors do pinCharge (pinQuoteSize n + 1)
      let (o', cs') ← pinFConst t.c (o ++ " (type ") cs
      o := o' ++ " " ++ toString t.numParams ++ " " ++ toString t.numIndices ++ " " ++ pinNames t.ctors ++ ")"
      cs := cs'
    o := o ++ ") (ctors"
    for c in ctors do
      pinName c.induct
      if let some n := c.claimedInduct then pinName n
      let (o', cs') ← pinFConst c.c (o ++ " (ctor ") cs
      o := o' ++ " " ++ pinQuote c.induct ++ " " ++ toString c.numParams ++ " " ++ toString c.numFields ++
        " " ++ pinOptNat c.cidx ++ " " ++ pinOptName c.claimedInduct ++ ")"
      cs := cs'
    o := o ++ ") (recs"
    for r in recs do
      let (o', cs') ← pinFConst r.c (o ++ " (rec ") cs
      o := o' ++ " " ++ toString r.numParams ++ " " ++ toString r.numMotives ++ " " ++ toString r.numMinors ++
        " " ++ toString r.numIndices ++ " " ++ toString r.k ++ " (rules"
      cs := cs'
      for ru in r.rules do
        pinName ru.ctor
        let (o', cs') ← pinExpr pinDepth ru.rhs (o ++ " (rule " ++ pinQuote ru.ctor ++ " " ++ toString ru.nfields ++ " ") cs
        o := o' ++ ")"
        cs := cs'
      o := o ++ "))"
    pure (o ++ "))", cs)

/-- The names a translated declaration declares: a definition's or theorem's; a block's type
formers, constructors and recursors. -/
def pinDeclNames : Translate.FDecl → List Name
  | .defn c _ => [c.name]
  | .thm c _ => [c.name]
  | .induct types ctors recs => types.map (·.c.name) ++ ctors.map (·.c.name) ++ recs.map (·.c.name)

/-- For each name, the positions of the declarations that declare it. -/
abbrev DeclIndex := Std.HashMap Name (List Nat)

/-- The index of a file's declarations: made once for all the rules (0.9.1). -/
def declIndex (ds : Array Translate.FDecl) : DeclIndex := Id.run do
  let mut ix : DeclIndex := {}
  let mut i := 0
  for d in ds do
    for n in pinDeclNames d do ix := ix.insert n (i :: ix.getD n [])
    i := i + 1
  return ix

/-- From the names `todo`, which are needed, and `met`, whose declarations are written: the line (`line`) of every declaration
of every name reached. A name is looked up once, a declaration written once. The first `Nat` bounds the names taken from the list,
one at a time. -/
def closureGo (line : Translate.FDecl → PinM (String × List Name)) (ds : Array Translate.FDecl) (ix : DeclIndex) :
    Nat → (todo : List Name) → (met : Std.HashSet Name) → Array (Option String) → PinM (Array (Option String))
  | _, [], _, lines => pure lines
  | 0, _ :: _, _, _ => StateT.lift none
  | k + 1, n :: todo, met, lines => do
    if met.contains n then closureGo line ds ix k todo met lines
    else
      let mut lines := lines
      let mut todo := todo
      for i in ix.getD n [] do
        if (lines.getD i none).isNone then
          if let some d := ds[i]? then
            let (l, cs) ← line d
            lines := lines.set! i (some l)
            todo := cs.foldl (fun t c => c :: t) todo
      closureGo line ds ix k todo (met.insert n) lines

/-- The closure of `roots`: for each translated declaration (file order) that is in the closure of the names
`roots` under "names a constant in any of its terms" (types, values, constructor and recursor types, rule
right-hand sides; a declaration that declares a needed name is taken whole, so a block counts whole), its
line, written out by `line` (`pinDecl`, or `strPinDecl`). The walk spends at most `budget`, and is `none` past it. (Until 0.9.0 the
file was gone through again for every step of a chain of definitions.) -/
def closureLines (line : Translate.FDecl → PinM (String × List Name)) (budget : Nat) (roots : List Name)
    (ds : Array Translate.FDecl) (ix : DeclIndex) : Option (Array (Option String)) :=
  ((closureGo line ds ix (budget + roots.length + 1) roots {} (Array.replicate ds.size none)).run budget).map (·.1)

def natClosureLines (budget : Nat) (roots : List Name) (ds : Array Translate.FDecl) : Option (Array (Option String)) :=
  closureLines pinDecl budget roots ds (declIndex ds)

/-- Lines as one text, each ending in a line feed. -/
def linesText (lines : Array (Option String)) : String :=
  lines.foldl (fun o l => match l with
    | some t => o ++ t ++ "\n"
    | none => o) ""

/-- **The canonical text** of the closure of `roots` (`natClosureLines`), in file order. What is spent is at most the
text's length in bytes, so `none` means that the text is longer than `budget` bytes, or a term deeper than `pinDepth`. -/
def natClosureTextUpTo (budget : Nat) (roots : List Name) (ds : Array Translate.FDecl) : Option String :=
  (natClosureLines budget roots ds).map linesText

/-- A text's lines, sorted: what two exports have in common that list the same declarations in different orders. No line
feed stands inside a declaration's line (`pinQuote`). -/
def sortedLines (t : String) : List String := (t.splitOn "\n").mergeSort (· ≤ ·)

/-- The roots of the basis rule: a literal is read as `Nat.zero` and `Nat.succ`, so the closure of
these two (the `Nat` block, which declares them, and whatever it names) is pinned. -/
def natBasisRoots : List Name := ["Nat.zero", "Nat.succ"]

/-- The pinned `Nat` operations, in the order the rules check them (con-leche's
`natOpNames` and `natDivModNames`, plus `Nat.log2`). Lean's kernel computes each natively, by name,
on literal arguments, except two that are pinned out of caution and can only add declines:
`Nat.pred` (on con-leche's list) and `Nat.log2` (neither is in Lean 4.34.1's `type_checker.cpp`). -/
def natOpNames : List Name :=
  ["Nat.pred", "Nat.add", "Nat.sub", "Nat.mul", "Nat.div", "Nat.mod", "Nat.gcd", "Nat.beq", "Nat.ble",
   "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight", "Nat.pow", "Nat.log2"]

/-- The line of rule 1: the file's `Nat` (the closure of `Nat.zero` and `Nat.succ`) is not the
pinned basis. -/
def natBasisLine : String :=
  "DECLINED: Nat literals are read as Nat.zero and Nat.succ, and the file's Nat is not the pinned basis"

/-- The line of rule 2 for the operation `op`. -/
def natOpLine (op : Name) : String :=
  "DECLINED: Nat literals are read only beside Lean's own Nat operations, and the file's " ++ op ++
    " (with the declarations it uses) is not a pinned one"

/-- Is the canonical text of the closure of `roots` one of `variants`, whatever the order of its lines? (0.9.1; until 0.9.0 in
the order of the export a pin was made from, and Lean 4.34.1's own exports of a wider part of its library were declined.) In a file
the core accepts, a declaration comes after those it uses, so the order says nothing. The walk is bounded by the
longest variant's size. With no variant, never. -/
def natClosureIsPinned (variants : List String) (roots : List Name) (ds : Array Translate.FDecl) (ix : DeclIndex) : Bool :=
  let budget := variants.foldl (fun m v => max m v.utf8ByteSize) 0 + 1
  match closureLines pinDecl budget roots ds ix with
  | some lines =>
    let t := linesText lines
    variants.contains t ||
      match variants.filter (·.utf8ByteSize == t.utf8ByteSize) with
      | [] => false
      | vs => let s := sortedLines t; vs.any fun v => sortedLines v == s
  | none => false

/-- Does a translated declaration of `ds` declare the name `n`? (The pins' generator asks; the rules ask `DeclIndex`.) -/
def declaresName (ds : Array Translate.FDecl) (n : Name) : Bool :=
  ds.any fun d => (pinDeclNames d).contains n

/-- The first name, in file order, that more than one declaration of `ds` declares. -/
def redeclaredName? (ds : Array Translate.FDecl) : Option Name :=
  let (_, again) := ds.foldl (fun (acc : Std.HashSet Name × Std.HashSet Name) d =>
    let ns := pinDeclNames d
    let again := ns.foldl (fun s n => if acc.1.contains n then s.insert n else s) acc.2
    (ns.foldl (fun s n => s.insert n) acc.1, again)) ({}, {})
  ds.findSome? fun d => (pinDeclNames d).find? again.contains

/-- What a failing rule's line ends with when two declarations in the closure of the rule's `roots` declare one
name: the closure takes in every declaration of a needed name, so the second one may be why the rule fails. The
first such name in file order (the closure is gone through again for it, on a budget of its own of 5,000,000 units); nothing when there is none (a name declared twice elsewhere in the file does not
touch the rule) or when the closure is written out in more than some millions of characters, or is too deep. -/
def redeclaredNote (roots : List Name) (ds : Array Translate.FDecl) : String :=
  let closure := match natClosureLines 5000000 roots ds with
    | some lines => (ds.zip lines).filterMap fun (d, l) => l.map fun _ => d
    | none => #[]
  match redeclaredName? closure with
  | some n => "; the file also declares " ++ n ++ " more than once"
  | none => ""

/-- **The rules** on the translated declarations of a file with a Nat literal, given the pinned
basis variants and, per operation, its pinned variants: (1) the closure of `natBasisRoots` must be
a pinned basis, else `natBasisLine`; (2) for each operation of `natOpNames`, in that order, that
`ds` declares, the closure of that operation alone must be one of its variants (an operation the
table does not list, or lists with none, always declines), else `natOpLine op`. The first failing
rule's line, ending in `redeclaredNote` of its roots; `none` when every rule holds. -/
def natPinsDecline (basis : List String) (ops : List (Name × List String)) (ds : Array Translate.FDecl) :
    Option String :=
  let ix := declIndex ds
  if !natClosureIsPinned basis natBasisRoots ds ix then some (natBasisLine ++ redeclaredNote natBasisRoots ds)
  else natOpNames.findSome? fun op =>
    if ix.contains op && !natClosureIsPinned ((ops.lookup op).getD []) [op] ds ix then
      some (natOpLine op ++ redeclaredNote [op] ds)
    else none

/-- Does the file hold a Nat literal (a `natVal` node) anywhere? Only then are the rules applied. -/
def hasNatLiteral (f : Export.File) : Bool :=
  f.exprs.any fun e => match e with
    | .natVal _ => true
    | _ => false

/-- The pins' decline line for a read file, given the pins: a Nat literal, a translation that
succeeded, and a rule that fails (`natPinsDecline`). A failed translation is not compared (that
path never accepts). -/
def pinDeclineWith (basis : List String) (ops : List (Name × List String)) (f : Export.File)
    (tr : Except Translate.Failure Rewrite.Result) : Option String :=
  match tr with
  | .ok r => if hasNatLiteral f then natPinsDecline basis ops r.decls else none
  | .error _ => none

/-- (0.9.0) A declaration as the string pin compares it: `pinDecl`'s line, but of a theorem its name, level parameters and
statement alone. -/
def strPinDecl : Translate.FDecl → PinM (String × List Name)
  | .thm c _ => do
    let (o, cs) ← pinFConst c "(thm " []
    pure (o ++ ")", cs)
  | d => pinDecl d

/-- (0.9.0) The closure of `strLitNames` in `ds`, one line for each declaration (`strPinDecl`), the lines sorted: exports
of one library can list the same declarations in different orders. An application of `Nat.succ` is written `(S _)`, which
no other text outside a quoted name is, since numbers are written out in it. (0.9.1: every declaration of a needed name is
in it, wherever it stands; until 0.9.0 one that came after its use was missed, which the core refuses anyway.) `none` past `budget`. -/
def strClosureText (budget : Nat) (ds : Array Translate.FDecl) : Option String :=
  (closureLines strPinDecl budget strLitNames ds (declIndex ds)).map fun lines =>
    String.join (((lines.toList.filterMap id).mergeSort (· ≤ ·)).map fun l =>
      l.replace "(app (const \"Nat.succ\" (levels)) " "(S " ++ "\n")

/-- What the walk of the pinned text itself may spend: an application of `Nat.succ` costs ten units and is written with three
characters. -/
def strPinBudget : Nat := 4 * StrPin.strPin.utf8ByteSize

/-- The line of the string rule. -/
def strPinLine : String :=
  "DECLINED: string literals are read only beside Lean's own String.ofList, Char.ofNat and List, and the file's (with the declarations they use) are not the pinned ones"

/-- (0.9.0) The string pin's decline line: a string literal, a translation that succeeded, and a closure that is not the pinned
one (`ProvedCore.StrPin`). -/
def strPinDecline? (f : Export.File) (tr : Except Translate.Failure Rewrite.Result) : Option String :=
  match tr with
  | .ok r =>
    if hasStrLiteral f && strClosureText strPinBudget r.decls != some StrPin.strPin then some strPinLine else none
  | .error _ => none

/-- The pins' decline line for a read file, with the generated pins (`ProvedCore.NatPin`; 0.9.0: `ProvedCore.StrPin`). A
file with a string literal passes the rules of the numbers as one with a `Nat` literal does. -/
def pinDecline? (f : Export.File) (tr : Except Translate.Failure Rewrite.Result) : Option String :=
  let nat := match tr with
    | .ok r => if hasNatLiteral f || hasStrLiteral f then natPinsDecline ProvedCore.NatPin.natBasisPins ProvedCore.NatPin.natOpPins r.decls else none
    | .error _ => none
  nat <|> strPinDecline? f tr

/-! ## The entry point -/

/-- `readBytesUnpinned` with the front door given (`door f` lists the reasons the file is declined
for). Only the pins' generator (not published) passes another door than `frontDoorReasons`. (0.10.0) What follows the parse
is done to `pre` of the file, and the file itself is what is returned: `AxiomReader.lean` puts stand-ins for axioms so; everyone else
leaves it out, and then nothing is changed. (0.14.3) `units` is what the rewrite of projections may spend; the command line
gives `Rewrite.rewriteBudgetFor` of its `--budget`. -/
def readBytesUnpinnedWith (door : Export.File → List String) (bytes : ByteArray) (pre : Export.File → Export.File := id)
    (units : Nat := Rewrite.rewriteBudget) :
    Except Outcome (Export.File × Array String × Except Translate.Failure Rewrite.Result) := do
  match scan bytes with
    | .ok () => pure ()
    | .error (line, .malformed msg) => throw (Outcome.mk 3 [s!"ERROR: malformed input: line {line}: {msg}"])
    | .error (line, .declined msg) => throw (Outcome.mk 2 [s!"DECLINED: line {line}: {msg}"])
  let f₀ ← match Export.parseBytes bytes with
    | .ok f => pure f
    | .error msg => throw (Outcome.mk 3 [s!"ERROR: malformed input: {msg}"])
  let f := pre f₀
  let rs := door f
  unless rs.isEmpty do
    throw (Outcome.mk 2 [s!"DECLINED: outside the supported part: {" ".intercalate rs}"])
  let names ← match nameTable f.names bytes.size with
    | .ok names => pure names
    | .error line => throw (Outcome.mk 2 [line])
  if let some line := longNameGuard f names then
    throw (Outcome.mk 2 [line])
  if let some line := largeLiteralGuard f names then
    throw (Outcome.mk 2 [line])
  if let some line := strLiteralGuard f names then
    throw (Outcome.mk 2 [line])
  pure (f₀, names, translateRunLit f names (budget := units))

/-- `readBytes` without the literal pins: the scan (exit 3 or 2), parse (exit 3), the front door (exit 2), the names
(exit 2), the large-literal guard (exit 2), then the projection rewrite with literals read. The
tests read with it for the controls (what the core does without the pins). -/
def readBytesUnpinned (bytes : ByteArray) (units : Nat := Rewrite.rewriteBudget) :
    Except Outcome (Export.File × Array String × Except Translate.Failure Rewrite.Result) :=
  readBytesUnpinnedWith frontDoorReasons bytes (units := units)

/-- Read a stream: the scan (exit 3 or 2), parse (exit 3), the front door (exit 2), the names (exit 2), the
large-literal guard (exit 2), then the projection rewrite with literals read, then the literal
pins (exit 2, `natBasisLine`, `natOpLine op` or `strPinLine`). The lines are 0.4.1's `ProvedCoreMain.readFile`'s,
the front door's with the widened reasons left out, the guard's and the pins'. -/
def readBytes (bytes : ByteArray) (units : Nat := Rewrite.rewriteBudget) :
    Except Outcome (Export.File × Array String × Except Translate.Failure Rewrite.Result) := do
  let (f, names, tr) ← readBytesUnpinned bytes units
  if let some line := pinDecline? f tr then
    throw (Outcome.mk 2 [line])
  pure (f, names, tr)

/-- `readBytes` on a file (exit 3 when it cannot be read). The command line's `readFile` calls this; the
link package's `subject-gen` calls `readBytes`, and the pins' generator `readBytesUnpinnedWith`. -/
def readFile (path : String) (units : Nat := Rewrite.rewriteBudget) :
    IO (Except Outcome (Export.File × Array String × Except Translate.Failure Rewrite.Result)) := do
  match ← EIO.toBaseIO (IO.FS.readBinFile path) with
  | .ok b => pure (readBytes b units)
  | .error e => pure (.error (Outcome.mk 3 [s!"ERROR: cannot read {path}: {e}"]))

end ProvedCore.Reader
