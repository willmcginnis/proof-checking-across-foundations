/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the small checker.
-/
import Checker

/-!
# The command line

`checker check [--list] [--budget N] FILE` reads a lean4export 3.1
stream, runs the front door and the large-literal guard (0.4.0), reads
Nat literals as terms (`NatLit.lean`), rewrites projections, declines (when
the rewrite succeeds; a stopped rewrite never accepts, below) a
file with a Nat literal whose `Nat` (the closure of `Nat.zero` and
`Nat.succ`) or one of whose Nat operations of the pinned list
(`NatArith.natOpNames`), with the declarations they use, is not a pinned
one (0.4.1, `NatArith.lean`), and checks the definitions, theorems and
inductive blocks in file order with the trusted core (`Check.lean`,
`Induct.lean`), stopping at the first rejection. `--list` prints a line
for each declaration processed; when the rewrite stopped and no earlier declaration is rejected, only the projection's verdict is printed.
`--budget` sets the work budget per declaration.

`checker parse FILE` reads, runs the front door, the large-literal guard
and the literal pins (each declines the file as `check` does) and
rewrites projections, and checks no proof. `checker translate FILE OUT`
does the same and writes the rewritten stream to `OUT`.

Every line is printed through `Check.escapeLine` (0.5.2), as proved-core prints its own: a backslash is
written `\\`, a line feed `\n`, a carriage return `\r`, and the other code points of `Check.escapedAsHex` (control
characters, separators, direction changes, no width; more of them since 0.5.3) `\u{hex}`. A long name can still scroll
the verdict off a terminal: read the exit code or the first line. When the rewrite stops at a projection, the
declarations before it are
checked first and a reject among them is reported (0.5.2 for every projection).

A declaration of one of the four names Lean's kernel removes from binder types (`outParam`, `semiOutParam`,
`optParam`, `autoParam`) that is not the identity on its type argument is declined (0.6.0, `Induct.annNameWhy`).

Exit codes follow con-leche's: 0 accepted (`check`) or read (`parse`,
`translate`); 1 rejected, a definite violation of a rule (`check` only);
2 declined, no claim; 3 an error, malformed input or a file that could not be read or written; 4 a usage error.
-/

open Checker

def version : String := "checker 0.6.0 (released 2026-12-21)"

def usage : String :=
  version ++ "\nusage: checker check [--list] [--budget N] FILE\n       checker parse FILE\n" ++
    "       checker translate FILE OUT\n       checker --version"

structure Outcome where
  code : UInt32
  /-- unescaped: `main` prints each through `Check.escapeLine` (0.5.2) -/
  lines : List String

def count (f : Export.File) (p : Export.DeclEnt → Bool) : Nat :=
  f.decls.foldl (fun n (d, _) => if p d then n + 1 else n) 0

def summary (f : Export.File) (rewritten : Nat) (notes : List String) : String :=
  let noteText := if notes.isEmpty then "none" else " ".intercalate notes
  let thms := count f fun d => match d with | .thmD .. => true | _ => false
  let defs := count f fun d => match d with | .defnD .. => true | _ => false
  let blocks := count f fun d => match d with | .indD .. => true | _ => false
  let members := f.decls.foldl (fun n (d, _) => match d with
    | .indD b => n + b.types.length + b.ctors.length + b.recs.length
    | _ => n) 0
  s!"PARSED: {thms + defs + members} declarations ({thms} theorems, {defs} definitions, \
    {blocks} inductive blocks with {members} members); {f.names.size - 1} names, \
    {f.levels.size - 1} levels, {f.exprs.size} expression nodes; {rewritten} projections \
    rewritten as recursor applications; notes: {noteText}. \
    No proof was checked."

/-- Read, run the front door, the large-literal guard, the projection rewrite and (0.4.1) the
literal pins. -/
def readFile (path : String) : IO (Except Outcome (Export.File × Array String × Except Translate.Failure Translate.Result)) := do
  let bytes ← match ← EIO.toBaseIO (IO.FS.readBinFile path) with
    | .ok b => pure b
    | .error e => return .error ⟨3, [s!"ERROR: cannot read {path}: {e}"]⟩
  let f ← match Export.parseBytes bytes with
    | .ok f => pure f
    | .error msg => return .error ⟨3, [s!"ERROR: malformed input: {msg}"]⟩
  let rs := Filter.reasons f
  unless rs.isEmpty do
    return .error ⟨2, [s!"DECLINED: outside the supported part: {" ".intercalate rs}"]⟩
  let (names, clash) := Read.nameStrings f.names
  if let some (s, _, _) := clash then
    return .error ⟨2, [s!"DECLINED: two different names both render as {s}"]⟩
  -- 0.4.0: a Nat literal above 256 is read with Nat.add and Nat.mul (Read.largeLitGuard)
  if let some line := Read.largeLitGuard f names then
    return .error ⟨2, [line]⟩
  let tr := Translate.run f names
  -- 0.4.1: a file with a Nat literal is read only beside the pinned Nat and Nat operations (NatArith.pinDecline?)
  if let some line := NatArith.pinDecline? f tr then
    return .error ⟨2, [line]⟩
  pure (.ok (f, names, tr))

def process (path : String) (out : Option String) : IO Outcome := do
  let (f, _, tr) ← match ← readFile path with
    | .ok x => pure x
    | .error o => return o
  let r ← match tr with
    | .ok r => pure r
    | .error fl => return ⟨2, [s!"DECLINED: a projection could not be rewritten: {fl.msg}"]⟩
  let msg := summary f r.rewritten (Filter.notes f)
  match out with
  | none => pure ⟨0, [msg]⟩
  | some o =>
    let ls := Emit.lines f.header f.names f.nameIx r.levels r.exprs r.records
    let w ← EIO.toBaseIO (IO.FS.writeFile o ("\n".intercalate ls.toList ++ "\n"))
    if let .error e := w then
      return ⟨3, [s!"ERROR: cannot write {o}: {e}"]⟩
    pure ⟨0, [msg, s!"WROTE: {o} ({ls.size} lines)"]⟩

def render (s : Check.Summary) : Outcome := ⟨s.code, s.first :: s.detail⟩

/-- `check`: the trusted core over the rewritten declarations (`Check.checkTranslated`). -/
def checkFile (path : String) (list : Bool) (budget : Nat) : IO Outcome := do
  match ← readFile path with
  | .ok (_, _, tr) => pure (render (Check.checkTranslated tr list budget))
  | .error o => pure o

/-- One report line per physical line, no control character raw (`Check.escapeLine`, 0.5.2). -/
def printLines (o : Outcome) : IO Unit := IO.println ("\n".intercalate (o.lines.map Check.escapeLine))

def parseNat? (s : String) : Option Nat :=
  if !s.isEmpty && s.toList.all Char.isDigit then some s.toNat! else none

def defaultBudget : Nat := 20000000

def checkArgs (list : Bool) (budget : Nat) : List String → Option (Bool × Nat × String)
  | ["--list", p] => some (true, budget, p)
  | "--list" :: rest => checkArgs true budget rest
  | "--budget" :: n :: rest => do checkArgs list (← parseNat? n) rest
  | [p] => if p.startsWith "--" then none else some (list, budget, p)
  | _ => none

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--version"] =>
    IO.println version
    pure 0
  | "check" :: rest =>
    match checkArgs false defaultBudget rest with
    | some (list, budget, path) =>
      let o ← checkFile path list budget
      printLines o
      pure o.code
    | none =>
      IO.eprintln usage
      pure 4
  | ["parse", path] =>
    let o ← process path none
    printLines o
    pure o.code
  | ["translate", path, outPath] =>
    let o ← process path (some outPath)
    printLines o
    pure o.code
  | _ =>
    IO.eprintln usage
    pure 4
