/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core (2026-11-30). Adapted from the small checker
0.3.2's `checker/Main.lean` at 65a990d (`readFile`, `render`,
`checkFile`, `checkArgs`, `main`); first written (0.2.0, 2026-11-29)
from the same file at a87db5ac1.
-/
import Checker.Export
import Checker.Filter
import Checker.Read
import Checker.Translate
import ProvedCore

/-!
# The command line

`proved-core check [--list] [--budget N] FILE` reads a lean4export 3.1
stream with the small checker 0.3.2's reader (vendored from commit
65a990d, its code unchanged: `Export`, `Filter`, `Read`, `Translate`, which rewrites
the projections), then checks the translated declarations in order with
the proved core (`ProvedCore.run`), stopping at the first rejection. The reader is not covered
by the theorems: they are about the declarations it produces. Output and
exit codes are 0.3.2's: 0 accepted, 1 rejected, 2 declined (a
declaration declined, or an inductive block whose check was declined,
stored as holes), 3 malformed input, 4 usage. Every message line is
printed through `ProvedCore.escapeLine` (since 0.3.2): a line feed or
carriage return inside a name or a message is written `\n` or `\r`, so
one report line is one physical line, and (since 0.3.3) a backslash is
written `\\`, so the escape is one-to-one and two different names never
print the same; nothing else changes.

When the projection rewrite stops at a projection Lean's projection rule
may reject, the declarations before it are checked and the projection is
judged as 0.3.2 judges it (`ProvedCore.Proj.judgeProj`, plain code over
the proved core's functions, which only rejects or declines): exit 1
with 0.3.2's line when it rejects, 2 otherwise.
-/

open Checker

def version : String := "proved-core 0.4.1 (released 2026-12-02)"

def usage : String :=
  version ++ "\nusage: proved-core check [--list] [--budget N] FILE\n       proved-core --version"

structure Outcome where
  code : UInt32
  /-- the lines of the message, unescaped (`main` prints each through `ProvedCore.escapeLine`) -/
  lines : List String

/-- Read, run the front door and the projection rewrite. -/
def readFile (path : String) :
    IO (Except Outcome (Export.File × Array String × Except Translate.Failure Translate.Result)) := do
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
  pure (.ok (f, names, Translate.run f names))

def render (s : ProvedCore.Summary) : Outcome := ⟨s.code, s.first :: s.detail⟩

/-- `check`: the proved core over the rewritten declarations. When the
rewrite stopped at a projection of a kind Lean's projection rule
rejects, the declarations before it are checked and the projection is
judged (`ProvedCore.Proj.judgeProj`): 1 when it finds it invalid, 2
otherwise (0.3.2's `checkFile`, `checker/Main.lean` 94-111). -/
def checkFile (path : String) (list : Bool) (budget : Nat) : IO Outcome := do
  let (_, _, tr) ← match ← readFile path with
    | .ok x => pure x
    | .error o => return o
  match tr with
  | .ok r => pure (render (ProvedCore.summarize (ProvedCore.run r.decls.toList budget) list))
  | .error fl =>
    let declinedMsg := s!"DECLINED: a projection could not be rewritten: {fl.msg}"
    match fl.fault with
    | none => pure ⟨2, [declinedMsg]⟩
    | some pf =>
      let st := ProvedCore.run fl.done.toList budget
      if st.rejected then return render (ProvedCore.summarize st list)
      match ProvedCore.runCM budget (ProvedCore.Proj.judgeProj st.env pf) with
      | .error (.reject m) =>
        pure ⟨1, [s!"REJECTED: declaration {fl.done.size + 1} in file order: an invalid projection: {m} (the core's projection rule)"]⟩
      | .error e => pure ⟨2, [declinedMsg ++ s!"; the core's projection rule: {e.msg}"]⟩
      | .ok () => pure ⟨2, [declinedMsg]⟩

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
      -- one report line per physical line: line breaks inside a line are escaped
      IO.println ("\n".intercalate (o.lines.map ProvedCore.escapeLine))
      pure o.code
    | none =>
      IO.eprintln usage
      pure 4
  | _ =>
    IO.eprintln usage
    pure 4
