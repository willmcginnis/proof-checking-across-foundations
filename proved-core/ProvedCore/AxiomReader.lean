/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.11.2 (2026-12-23). First written for 0.10.0, the same day. New: the reader and the report for a file that may contain axioms and
quotient constants.
-/
import ProvedCore.Reader
import ProvedCore.AxiomFile
import ProvedCore.Report

/-!
# Reading a file that may contain axioms and quotient constants, and saying why one was refused

**Outside every theorem**, like the reader it wraps (`Reader.lean`), and not trusted by `verifyBytes` (VerifyBytes.lean), which compares what is found with the bytes of the file. Only `verify` takes a file with an
axiom or a quotient constant. (Until 0.12.0 it was trusted: the theorems were about the records it hands over.)

An axiom's record holds a name, level parameters and a statement, and so does each of the four records of Lean's quotient constants, with a type for
the statement. The statement is a term like any other, and may hold projections and literals. So that it is read by the same code, by the same rules
and at the same cost as a theorem's, the record goes through the reader as a theorem's whose proof is its own statement (`standIn`), and is turned back
afterwards (`toRecs`): it never reaches the core as a theorem. A file with neither is read as before (`standIns` changes nothing in it).

What declines a file here, with one line: an axiom of a name that is not covered (`coveredAxioms`); quotient records that are not the four, one after
the other (`quotRuns`), in one of the two orders of `quotOrders`; and, in a file with an axiom or a quotient record, a constant with one of the two names that the core
keeps for itself (`auxNameLine`). Whether an axiom of a covered name, or the quotient constants, are Lean's own is asked by the check
(`BoundedFragment.givenB`), not here. Each of these passes goes once through the file's records, names or terms.
-/

namespace ProvedCore.Reader

open Checker

/-- What a record of the file is: a declaration, an axiom, or one of the quotient constants, with its kind. -/
inductive Mark where
  | decl
  | ax
  | quot (kind : String)
  deriving DecidableEq

/-- The record's mark. An axiom marked unsafe is no axiom here, and the front door declines it. -/
def markOf : Export.DeclEnt → Mark
  | .axiomD _ false => .ax
  | .quotD _ kind => .quot kind
  | _ => .decl

/-- An axiom's or a quotient constant's record as a theorem's, its statement in the place of the proof. -/
def standIn : Export.DeclEnt → Export.DeclEnt
  | .axiomD cv false => .thmD cv cv.type (some [cv.name])
  | .quotD cv _ => .thmD cv cv.type (some [cv.name])
  | d => d

/-- The file, with stand-ins for its axioms and quotient constants. -/
def standIns (f : Export.File) : Export.File := { f with decls := f.decls.map fun (d, i) => (standIn d, i) }

/-- (0.18.0) The file, each safe opaque constant's record as a definition's. For the guards of `verify` alone, which go through a file's records: none of them asks which of the two a record is but the front door, which takes a definition and no opaque constant. The declarations are made from the
file's own records (`ExportFile.sayDecl`). `check` does not take such a file. -/
def opaquesIn (f : Export.File) : Export.File :=
  { f with decls := f.decls.map fun (d, i) => (match d with | .opaqueD cv v false all => .defnD cv v none "safe" all | d => d, i) }

/-- The kinds of the four quotient records, in the order of `leansQuot`, in which Lean's exporter writes them. (The parser refuses any other kind.) -/
def quotOrder : List String := ["type", "ctor", "lift", "ind"]

/-- The orders the four records may stand in: `Quot`, `Quot.mk`, then `Quot.lift` and `Quot.ind` either way. These are the two orders nanoda takes. (Lean's exporter writes them in
the first. `Quot, Quot.lift, Quot.mk, Quot.ind` is not taken, though no type there names a later constant: `Quot.lift`'s does not name `Quot.mk`.
Until 0.11.0 any order was taken; the constants were compared with Lean's all the same.) -/
def quotOrders : List (List String) := [quotOrder, ["type", "ctor", "ind", "lift"]]

/-- Do the quotient records stand in runs of four, each in one of these orders? -/
def quotRuns : List Mark → Bool
  | .quot a :: .quot b :: .quot c :: .quot d :: ms => quotOrders.contains [a, b, c, d] && quotRuns ms
  | .quot _ :: _ => false
  | _ :: ms => quotRuns ms
  | [] => true

def constOf? : Translate.FDecl → Option Translate.FConst
  | .thm c _ => some c
  | _ => none

/-- The declarations read, those of the marked records turned back: into axioms, and each run of four quotient records into one, in the order of
`quotOrder` (so `Quot.lift` comes before `Quot.ind` there, also where the file has them the other way round). (When the list ends early, which is a file that gets a no, a run that is not whole is left out.) -/
def toRecs : List Mark → List Translate.FDecl → List Rec
  | .ax :: ms, .thm c _ :: ds => .ax c :: toRecs ms ds
  | .quot k₁ :: .quot k₂ :: .quot k₃ :: .quot k₄ :: ms, d₁ :: d₂ :: d₃ :: d₄ :: ds =>
    let xs := [(k₁, d₁), (k₂, d₂), (k₃, d₃), (k₄, d₄)]
    .quot (quotOrder.filterMap fun k => (xs.lookup k).bind constOf?) :: toRecs ms ds
  | .quot _ :: _, _ => []
  | _ :: ms, d :: ds => .decl d :: toRecs ms ds
  | [], d :: ds => .decl d :: toRecs [] ds
  | _, [] => []

/-- The line that declines a file for an axiom that is not covered. -/
def otherAxiomLine (n : Fragment.Name) : String :=
  s!"DECLINED: the file's axioms are not all covered: {n} (covered: Lean's own {", ".intercalate coveredAxioms})"

def quotRunsLine : String :=
  "DECLINED: the file's quotient records are not the four of Lean's quotient constants, one after the other: Quot, Quot.mk, then Quot.lift and Quot.ind"

/-- The line that declines a file that declares or uses a constant with one of the core's two names. Names of binders and of level parameters do not
count. -/
def auxNameLine (f : Export.File) (names : Array String) : Option String :=
  let ours := names.map BoundedFragment.auxNames.contains
  if !ours.any id then none else
  let isOurs (n : Nat) : Bool := ours.getD n false
  if f.exprs.any (fun | .const n _ => isOurs n | .proj n _ _ => isOurs n | _ => false) || f.decls.any (fun (d, _) => (recordNames d).any isOurs)
    then some ("DECLINED: a constant of the file has a name this program keeps for itself, beside axioms and quotient constants: " ++ auxWords)
  else none

/-- What `readBytesA` gives: the file, what the rewrite made of it (with stand-ins), and what each of its records is, in file order; and, when the file's last record
is a quotient constant's, its name, which `toRecs` does not keep: it puts the four in one order. -/
structure ReadA where
  file : Export.File
  tr : Except Translate.Failure Rewrite.Result
  marks : List Mark
  lastQuot : Option String

/-- Has the file an axiom or a quotient constant? -/
def ReadA.hasGiven (r : ReadA) : Bool := r.marks.any (· != .decl)

/-- `readBytes`, for a file that may contain axioms and quotient constants: the same steps in the same order, on the file with stand-ins; and what
declines it here comes after everything but the literal pins. -/
def readBytesA (bytes : ByteArray) (units : Nat := Rewrite.rewriteBudget) : Except Outcome ReadA := do
  let (f, names, tr) ← readBytesUnpinnedWith frontDoorReasons bytes standIns units
  let marks := f.decls.toList.map fun (d, _) => markOf d
  for (d, _) in f.decls do
    if markOf d == .ax then
      let n := recordName names d
      unless coveredAxioms.contains n do throw (Outcome.mk 2 [otherAxiomLine n])
  unless quotRuns marks do throw (Outcome.mk 2 [quotRunsLine])
  if marks.any (· != .decl) then
    if let some line := auxNameLine f names then throw (Outcome.mk 2 [line])
  if let some line := pinDecline? (standIns f) tr then
    throw (Outcome.mk 2 [line])
  let lastQuot := f.decls.back?.bind fun (d, _) => match markOf d with
    | .quot _ => some (recordName names d)
    | _ => none
  pure ⟨f, tr, marks, lastQuot⟩

/-- `readBytesA` on a file (exit 3 when it cannot be read). -/
def readFileA (path : String) : IO (Except Outcome ReadA) := do
  match ← EIO.toBaseIO (IO.FS.readBinFile path) with
  | .ok b => pure (readBytesA b)
  | .error e => pure (.error (Outcome.mk 3 [s!"ERROR: cannot read {path}: {e}"]))

end ProvedCore.Reader

namespace ProvedCore

/-- **Why a run over a file with given constants is no yes**: the first line, the details and the exit code of `summarize` for its declarations; and
when an axiom or the quotient constants were not accepted, a line that says why in front of them. A rejected one comes before a declined one, wherever they stand, as `summarizeItems` has it for
declarations (0.11.2; before, the first of either kind was reported, and a file with a declined axiom that is then declared again got exit code 2). Reporting only: no theorem reads it. -/
def summarizeA (r : RunA) (list : Bool) : Summary :=
  let decls := r.items.filterMap fun it => match it.src with
    | .decl d => some ⟨d, it.outcome⟩
    | _ => none
  let s := summarizeItems decls list
  let rejected := r.items.findSome? fun it => match it.src, it.outcome with
    | .ax c, .rejected _ w => some (Summary.mk 1 s!"REJECTED: axioms: {c.name}: {w}" [])
    | .quot _, .rejected n w => some (Summary.mk 1 s!"REJECTED: quotient constants: {n}: {w}" [])
    | _, _ => none
  let declined := r.items.findSome? fun it => match it.src, it.outcome with
    | .ax c, .declined w => some (Summary.mk 2 s!"DECLINED: axioms: {c.name}: {w}" [])
    | .quot _, .declined w => some (Summary.mk 2 s!"DECLINED: quotient constants: {w}" [])
    | _, _ => none
  match rejected <|> declined with
  | some b => if s.code == 1 then ⟨1, s.first, b.first :: s.detail⟩ else ⟨b.code, b.first, s.detail⟩
  | none => s

end ProvedCore
