/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the small checker.
-/
import Checker

/-!
# The command line

`checker check [--list] [--budget N] FILE` reads a lean4export 3.1
stream, runs the front door, rewrites projections, and checks the
definitions and theorems in file order with the trusted core
(`Check.lean`), stopping at the first rejection. In this
version inductive blocks are not checked: their constants are taken as
assumptions, so a file with one is never accepted. `--list` prints a
line for each declaration processed, except when the projection
rewrite fails: then the earlier declarations are checked only if the
rewrite reports a projection fault the core can judge; an earlier
rejection prints the list through that declaration, and otherwise only
the projection verdict is printed. `--budget` sets the
work budget per declaration.

`checker parse FILE` reads, runs the front door and rewrites
projections, and checks no proof. `checker translate FILE OUT` does the
same and writes the rewritten stream to `OUT`.

Exit codes follow con-leche's: 0 accepted (`check`) or read (`parse`,
`translate`); 1 rejected, a definite violation of a rule (`check` only);
2 declined, no claim; 3 an error, malformed input or a file that could
not be read or written; 4 a usage error.
-/

open Checker

def version : String := "checker 0.2.0 (released 2026-11-29)"

def usage : String :=
  version ++ "\nusage: checker check [--list] [--budget N] FILE\n       checker parse FILE\n" ++
    "       checker translate FILE OUT\n       checker --version"

structure Outcome where
  code : UInt32
  message : String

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

/-- Read, run the front door and the projection rewrite. -/
def readFile (path : String) : IO (Except Outcome (Export.File × Array String × Except Translate.Failure Translate.Result)) := do
  let bytes ← match ← EIO.toBaseIO (IO.FS.readBinFile path) with
    | .ok b => pure b
    | .error e => return .error ⟨3, s!"ERROR: cannot read {path}: {e}"⟩
  let f ← match Export.parseBytes bytes with
    | .ok f => pure f
    | .error msg => return .error ⟨3, s!"ERROR: malformed input: {msg}"⟩
  let rs := Filter.reasons f
  unless rs.isEmpty do
    return .error ⟨2, s!"DECLINED: outside the supported part: {" ".intercalate rs}"⟩
  let (names, clash) := Read.nameStrings f.names
  if let some (s, _, _) := clash then
    return .error ⟨2, s!"DECLINED: two different names both render as {s}"⟩
  pure (.ok (f, names, Translate.run f names))

def process (path : String) (out : Option String) : IO Outcome := do
  let (f, _, tr) ← match ← readFile path with
    | .ok x => pure x
    | .error o => return o
  let r ← match tr with
    | .ok r => pure r
    | .error fl => return ⟨2, s!"DECLINED: a projection could not be rewritten: {fl.msg}"⟩
  let msg := summary f r.rewritten (Filter.notes f)
  match out with
  | none => pure ⟨0, msg⟩
  | some o =>
    let ls := Emit.lines f.header f.names f.nameIx r.levels r.exprs r.records
    let w ← EIO.toBaseIO (IO.FS.writeFile o ("\n".intercalate ls.toList ++ "\n"))
    if let .error e := w then
      return ⟨3, s!"ERROR: cannot write {o}: {e}"⟩
    pure ⟨0, msg ++ s!"\nWROTE: {o} ({ls.size} lines)"⟩

def render (s : Check.Summary) : Outcome := ⟨s.code, "\n".intercalate (s.first :: s.detail)⟩

/-- `check`: the trusted core over the rewritten declarations. When the
rewrite stopped at a projection of a kind Lean's projection rule
rejects, the declarations before it are checked and the core judges the
projection itself (`Check.judgeProj`): 1 when it finds it invalid, 2
otherwise. -/
def checkFile (path : String) (list : Bool) (budget : Nat) : IO Outcome := do
  let (_, _, tr) ← match ← readFile path with
    | .ok x => pure x
    | .error o => return o
  match tr with
  | .ok r => pure (render (Check.summarize (Check.runDecls r.decls budget) list))
  | .error fl =>
    let declinedMsg := s!"DECLINED: a projection could not be rewritten: {fl.msg}"
    match fl.fault with
    | none => pure ⟨2, declinedMsg⟩
    | some pf =>
      let rep := Check.runDecls fl.done budget
      if rep.rejected then return render (Check.summarize rep list)
      match Check.runCM budget (Check.judgeProj rep.env pf) with
      | .error (.reject m) =>
        pure ⟨1, s!"REJECTED: declaration {fl.done.size + 1} in file order: an invalid projection: {m} (the core's projection rule)"⟩
      | .error e => pure ⟨2, declinedMsg ++ s!"; the core's projection rule: {e.msg}"⟩
      | .ok () => pure ⟨2, declinedMsg⟩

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
      IO.println o.message
      pure o.code
    | none =>
      IO.eprintln usage
      pure 4
  | ["parse", path] =>
    let o ← process path none
    IO.println o.message
    pure o.code
  | ["translate", path, outPath] =>
    let o ← process path (some outPath)
    IO.println o.message
    pure o.code
  | _ =>
    IO.eprintln usage
    pure 4
