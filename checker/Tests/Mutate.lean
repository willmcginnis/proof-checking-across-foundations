/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the small checker. Test tooling, not part of the
checker.
-/
import Std.Data.HashSet
import Checker

/-!
# Mutants of the first subject

`mutate SUBJECT OUTDIR` writes one-change copies of the subject, each a
definite violation the checker must reject, and one positive control (a
correct extra theorem, a copy of `PM.t2_01` under a new name). Each file
is written with the reader's own tables (`Emit.lean`), so it is a
well-formed stream; the change is to one declaration record or to one
term node, with the nodes above it rebuilt. A line per file:
`MUTANT <id> <expect> <file> <what changed>`. Exit 1 when a mutant
cannot be built (a name it looks for is missing).
-/

open Checker Checker.Export

namespace Mutate

structure M where
  f : File
  names : Array String

def nameIx (m : M) (s : String) : Except String Nat :=
  match m.names.findIdx? (· == s) with
  | some i => .ok i
  | none => .error s!"no name {s}"

def cvOf : DeclEnt → Option CV
  | .defnD cv .. => some cv
  | .thmD cv .. => some cv
  | _ => none

def declIx (m : M) (s : String) : Except String Nat := do
  let n ← nameIx m s
  match m.f.decls.findIdx? fun (d, _) => (cvOf d).map (·.name) == some n with
  | some i => .ok i
  | none => .error s!"no definition or theorem {s}"

def push (f : File) (e : ExprEnt) : File × Nat := ({ f with exprs := f.exprs.push e }, f.exprs.size)

def valueOf : DeclEnt → Option Nat
  | .defnD _ v .. => some v
  | .thmD _ v _ => some v
  | _ => none

def setValue (d : DeclEnt) (v : Nat) : DeclEnt :=
  match d with
  | .defnD cv _ h sf al => .defnD cv v h sf al
  | .thmD cv _ al => .thmD cv v al
  | d => d

def setType (d : DeclEnt) (t : Nat) : DeclEnt :=
  match d with
  | .defnD cv v h sf al => .defnD { cv with type := t } v h sf al
  | .thmD cv v al => .thmD { cv with type := t } v al
  | d => d

/-- The first node under `i` (depth first, children in order) for which
`pick` builds a replacement, and the nodes above it rebuilt. -/
partial def replaceFirst (pick : File → ExprEnt → Option (File × Nat)) (i : Nat) :
    StateM (File × Std.HashSet Nat) (Option Nat) := do
  let (f, seen) ← get
  if seen.contains i then return none
  let e := f.exprs.getD i (.bvar 0)
  if let some (f', j) := pick f e then
    set (f', seen)
    return some j
  let rebuild (mk : Nat → ExprEnt) (child : Nat) : StateM (File × Std.HashSet Nat) (Option Nat) := do
    match ← replaceFirst pick child with
    | some j =>
      let (f, s) ← get
      let (f', k) := push f (mk j)
      set (f', s)
      return some k
    | none => return none
  let r ← match e with
    | .app a b => do
      match ← rebuild (fun j => .app j b) a with
      | some k => pure (some k)
      | none => rebuild (fun j => .app a j) b
    | .lam nm bi t b => do
      match ← rebuild (fun j => .lam nm bi j b) t with
      | some k => pure (some k)
      | none => rebuild (fun j => .lam nm bi t j) b
    | .forallE nm bi t b => do
      match ← rebuild (fun j => .forallE nm bi j b) t with
      | some k => pure (some k)
      | none => rebuild (fun j => .forallE nm bi t j) b
    | .letE nm nd t v b => do
      match ← rebuild (fun j => .letE nm nd j v b) t with
      | some k => pure (some k)
      | none =>
        match ← rebuild (fun j => .letE nm nd t j b) v with
        | some k => pure (some k)
        | none => rebuild (fun j => .letE nm nd t v j) b
    | .proj tn idx s => rebuild (fun j => .proj tn idx j) s
    | _ => pure none
  if r.isNone then modify fun (f, s) => (f, s.insert i)
  return r

def rewrite (f : File) (root : Nat) (pick : File → ExprEnt → Option (File × Nat)) :
    Except String (File × Nat) :=
  match (replaceFirst pick root).run (f, {}) with
  | (some j, (f', _)) => .ok (f', j)
  | (none, _) => .error "no node to change"

def withDecl (f : File) (k : Nat) (d : DeclEnt) : File :=
  { f with decls := f.decls.set! k (d, (f.decls.getD k (d, 0)).2) }

def insertAfter (f : File) (k : Nat) (d : DeclEnt) : File :=
  { f with decls := ((f.decls.extract 0 (k + 1)).push (d, 0)) ++ f.decls.extract (k + 1) f.decls.size }

def levelIx (f : File) (e : LevelEnt) : File × Nat :=
  match f.levels.findIdx? (· == e) with
  | some i => (f, i)
  | none => ({ f with levels := f.levels.push e }, f.levels.size)

/-! Picks: what `rewrite` replaces, and with what. -/

def pickBVarWith (target : ExprEnt) (g : File) (e : ExprEnt) : Option (File × Nat) :=
  match e with
  | .bvar _ => some (push g target)
  | _ => none

def pickListLevel (iList one : Nat) (g : File) (e : ExprEnt) : Option (File × Nat) :=
  match e with
  | .const n [_] => if n == iList then some (push g (.const iList [one])) else none
  | _ => none

def pickLet (g : File) (e : ExprEnt) : Option (File × Nat) :=
  match e with
  | .letE .. => some (g, 0)
  | _ => none

def pickLetAnnotation (iF : Nat) (g : File) (e : ExprEnt) : Option (File × Nat) :=
  match e with
  | .letE nm nd _ v b =>
    let (g1, t) := push g (.const iF [])
    some (push g1 (.letE nm nd t v b))
  | _ => none

def pickSwap (g : File) (e : ExprEnt) : Option (File × Nat) :=
  match e with
  | .app fx y =>
    match g.exprs.getD fx (.bvar 0) with
    | .app fn x =>
      if x == y then none
      else
        let (g1, j) := push g (.app fn y)
        some (push g1 (.app j x))
    | _ => none
  | _ => none

structure Mutant where
  id : String
  expect : String
  what : String
  file : File

def build (m : M) : Except String (List Mutant) := do
  let f := m.f
  let iF ← nameIx m "PM.F"
  let iList ← nameIx m "List"
  let kImp ← declIx m "PM.F.imp"
  let kPf ← declIx m "PM.Pf"
  let k201 ← declIx m "PM.t2_01"
  let k202 ← declIx m "PM.t2_02"
  let k203 ← declIx m "PM.t2_03"
  let dImp := (f.decls.getD kImp default).1
  let dPf := (f.decls.getD kPf default).1
  let d201 := (f.decls.getD k201 default).1
  let d202 := (f.decls.getD k202 default).1
  let d203 := (f.decls.getD k203 default).1
  let some vImp := valueOf dImp | throw "PM.F.imp has no value"
  let some v202 := valueOf d202 | throw "PM.t2_02 has no value"
  let some v203 := valueOf d203 | throw "PM.t2_03 has no value"
  let some cvPf := cvOf dPf | throw "PM.Pf"
  let some cvImp := cvOf dImp | throw "PM.F.imp"
  let some cv203 := cvOf d203 | throw "PM.t2_03"
  let constF (f : File) : File × Nat := push f (.const iF [])
  -- 1. a wrong proof term for a theorem
  let m1 := withDecl f k202 (setValue d202 v203)
  -- 2. a type mismatch in an application: the first bound variable in PM.F.imp's value becomes PM.F
  let (f2, vImp2) ← rewrite f vImp (pickBVarWith (.const iF []))
  let m2 := withDecl f2 kImp (setValue dImp vImp2)
  -- 3. a universe level error: List.{0} becomes List.{1} in PM.Pf's type
  let (f3a, one) := levelIx f (.succ 0)
  let (f3, tPf3) ← rewrite f3a cvPf.type (pickListLevel iList one)
  let m3 := withDecl f3 kPf (setType dPf tPf3)
  -- 4. an unbound variable: the first bound variable in PM.t2_02's value gets index 1000
  let (f4, v4) ← rewrite f v202 (pickBVarWith (.bvar 1000))
  let m4 := withDecl f4 k202 (setValue d202 v4)
  -- 5. a definition whose value has the wrong type: PM.F.imp := fun (p : PM.F) => p
  let binderName := match f.exprs.getD vImp (.bvar 0) with
    | .lam nm .. => nm
    | _ => 0
  let (f5a, nF) := constF f
  let (f5b, b0) := push f5a (.bvar 0)
  let (f5, lam5) := push f5b (.lam binderName .default nF b0)
  let m5 := withDecl f5 kImp (setValue dImp lam5)
  -- 6. a let with a wrong annotation: in the first PM.t… theorem with a let, the first let's type becomes PM.F
  let isLetThm (d : DeclEnt) : Bool := match d with
    | .thmD cv v _ => (m.names.getD cv.name "").startsWith "PM.t" && (rewrite f v pickLet).toBool
    | _ => false
  let some k6 := f.decls.findIdx? (fun (d, _) => isLetThm d) | throw "no PM.t theorem with a let"
  let d6 := (f.decls.getD k6 default).1
  let some v6 := valueOf d6 | throw "no value"
  let (f6, v6') ← rewrite f v6 (pickLetAnnotation iF)
  let m6 := withDecl f6 k6 (setValue d6 v6')
  let name6 := m.names.getD ((cvOf d6).map (·.name) |>.getD 0) ""
  -- 7. a theorem whose statement is not a proposition: PM.F.imp recorded as a theorem
  let m7 := withDecl f kImp (.thmD cvImp vImp none)
  -- 8. a swapped argument: the first application of an application in PM.t2_02's value has its last two arguments swapped
  let (f8, v8) ← rewrite f v202 pickSwap
  let m8 := withDecl f8 k202 (setValue d202 v8)
  -- 9. a name declared twice: a second PM.t2_01 right after the first
  let m9 := insertAfter f k201 d201
  -- 10. a constant used before it is declared: PM.t2_02's value is the constant PM.t2_03
  let (f10, c10) := push f (.const cv203.name [])
  let m10 := withDecl f10 k202 (setValue d202 c10)
  -- the positive control: PM.t2_01 copied under the new name PM.t2_01_copy
  let iPM ← nameIx m "PM"
  let fc := { f with names := f.names.push (.str iPM "t2_01_copy") }
  let some cv201 := cvOf d201 | throw "PM.t2_01"
  let dCopy := match d201 with
    | .thmD _ v al => DeclEnt.thmD { cv201 with name := f.names.size } v al
    | d => d
  let mc := insertAfter fc k201 dCopy
  pure [
    ⟨"swap-proof", "reject", "PM.t2_02 has PM.t2_03's proof", m1⟩,
    ⟨"app-arg-type", "reject", "in PM.F.imp's value, the first bound variable is replaced by the type PM.F", m2⟩,
    ⟨"level", "reject", "List.{0} replaced by List.{1} in PM.Pf's type", m3⟩,
    ⟨"unbound-var", "reject", "the first bound variable in PM.t2_02's value has index 1000", m4⟩,
    ⟨"def-value-type", "reject", "PM.F.imp's value is fun (p : PM.F) => p", m5⟩,
    ⟨"let-annotation", "reject", s!"in {name6}'s value, the first let's annotation is PM.F", m6⟩,
    ⟨"thm-not-prop", "reject", "PM.F.imp recorded as a theorem", m7⟩,
    ⟨"swap-args", "reject", "PM.t2_02's value: the last two arguments of its first application of an application swapped", m8⟩,
    ⟨"dup-name", "reject", "a second PM.t2_01 right after the first", m9⟩,
    ⟨"use-before-decl", "reject", s!"PM.t2_02's value is the constant PM.t2_03, declared {if k203 > k202 then "after" else "before"} it", m10⟩,
    ⟨"control", "accept", "PM.t2_01 copied as PM.t2_01_copy (a correct extra theorem)", mc⟩
  ]

end Mutate

open Mutate in
def main (args : List String) : IO UInt32 := do
  match args with
  | [subj, out] =>
    let bytes ← IO.FS.readBinFile subj
    match Export.parseBytes bytes with
    | .error e =>
      IO.eprintln s!"cannot parse {subj}: {e}"
      return 3
    | .ok f =>
      let (names, _) := Read.nameStrings f.names
      match build ⟨f, names⟩ with
      | .error e =>
        IO.println s!"MUTATE-ERROR {e}"
        return 1
      | .ok ms =>
        IO.FS.createDirAll out
        for mu in ms do
          let path := s!"{out}/{mu.id}.ndjson"
          let ls := Emit.lines mu.file.header mu.file.names mu.file.nameIx mu.file.levels mu.file.exprs
            (mu.file.decls.map (·.1))
          IO.FS.writeFile path ("\n".intercalate ls.toList ++ "\n")
          IO.println s!"MUTANT {mu.id} {mu.expect} {path} {mu.what}"
        return 0
  | _ =>
    IO.eprintln "usage: mutate SUBJECT OUTDIR"
    return 4
