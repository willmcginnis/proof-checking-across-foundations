/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.2.0 (2026-11-29). Adapted from the small checker's
`checker/Main.lean` at commit a87db5ac1.
-/
import Checker.Export
import Checker.Filter
import Checker.Read
import Checker.Translate
import ProvedCore

/-!
# The command line

`proved-core check [--list] [--budget N] FILE` reads a lean4export 3.1
stream with the small checker's reader at commit a87db5ac1 (vendored,
its code unchanged: `Export`, `Filter`, `Read`, `Translate`, which rewrites the
projections), then checks every definition and theorem with the proved
core (`ProvedCore.run`). The reader is not covered by the theorems: they
are about the declarations it produces. Output and exit codes are the
small checker's: 0 accepted, 1 rejected, 2 declined (an inductive block
stored as holes, or a declaration declined), 3 malformed input, 4 usage.

Differences from the small checker: when the projection rewrite stops
at a projection Lean's projection rule may reject, the small checker
judges that projection with its core (`Check.judgeProj`, which can only
reject or decline); this driver checks the declarations before it and
then declines. And (0.2.0) an inductive block with no members exits 2
here, where the small checker at a87db5ac1 can exit 0 (`summarize`).
-/

open Checker

def version : String := "proved-core 0.2.0 (released 2026-11-29)"

def usage : String :=
  version ++ "\nusage: proved-core check [--list] [--budget N] FILE\n       proved-core --version"

structure Outcome where
  code : UInt32
  message : String

/-- Read, run the front door and the projection rewrite. -/
def readFile (path : String) :
    IO (Except Outcome (Export.File × Array String × Except Translate.Failure Translate.Result)) := do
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

def render (s : ProvedCore.Summary) : Outcome := ⟨s.code, "\n".intercalate (s.first :: s.detail)⟩

def checkFile (path : String) (list : Bool) (budget : Nat) : IO Outcome := do
  let (_, _, tr) ← match ← readFile path with
    | .ok x => pure x
    | .error o => return o
  match tr with
  | .ok r => pure (render (ProvedCore.summarize (ProvedCore.run r.decls.toList budget) list))
  | .error fl =>
    let declinedMsg := s!"DECLINED: a projection could not be rewritten: {fl.msg}"
    match fl.fault with
    | none => pure ⟨2, declinedMsg⟩
    | some _ =>
      let st := ProvedCore.run fl.done.toList budget
      if st.rejected then return render (ProvedCore.summarize st list)
      pure ⟨2, declinedMsg ++ "; the proved core does not judge projections"⟩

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
  | _ =>
    IO.eprintln usage
    pure 4
