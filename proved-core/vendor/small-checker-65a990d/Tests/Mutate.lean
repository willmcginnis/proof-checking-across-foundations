/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the small checker. Test tooling, not part
of the checker.
-/
import Std.Data.HashSet
import Checker

/-!
# Mutants of the first subject

`mutate SUBJECT OUTDIR` writes one-change copies of the subject, each a
definite violation the checker must reject (in a definition or theorem,
or in an inductive block: a constructor's index or result,
the recursor's type, level parameters, rules or counts, a non-positive
field, a projection out of range, a proof of `False`), and positive
controls: a correct extra theorem (a copy of `PM.t2_01` under a new
name), a correct extra block (`False`), and type-record fields Lean's
kernel never reads, changed. Each file is written with the reader's own
tables (`Emit.lean`), hash-consed (no two equal entries), so it is a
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

/-- Add an expression node, or find the identical one already there: the
table stays hash-consed (no two equal entries; nanoda refuses a stream
with duplicate expressions, "Attempted to insert duplicate Expr"). -/
def push (f : File) (e : ExprEnt) : File × Nat :=
  match f.exprs.findIdx? (· == e) with
  | some i => (f, i)
  | none => ({ f with exprs := f.exprs.push e }, f.exprs.size)

/-- Add a name, or find the identical one already there. -/
def pushName (f : File) (e : NameEnt) : File × Nat :=
  match f.names.findIdx? (· == e) with
  | some i => (f, i)
  | none => ({ f with names := f.names.push e }, f.names.size)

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

/-! The inductive-block mutants. -/

def blockIx (m : M) (s : String) : Except String Nat := do
  let n ← nameIx m s
  let isIt (d : DeclEnt) : Bool := match d with
    | .indD b => b.types.any (·.cv.name == n)
    | _ => false
  match m.f.decls.findIdx? fun (d, _) => isIt d with
  | some i => .ok i
  | none => .error s!"no inductive block {s}"

def blockAt (f : File) (k : Nat) : Except String IndBlock :=
  match (f.decls.getD k default).1 with
  | .indD b => .ok b
  | _ => .error "not an inductive block"

/-- Rebuild the type at node `i` with its body after all its Π binders
replaced (`pick` builds the replacement). -/
partial def onResult (pick : File → ExprEnt → Option (File × Nat)) (f : File) (i : Nat) :
    Option (File × Nat) :=
  match f.exprs.getD i (.bvar 0) with
  | .forallE nm bi t b => do
    let (f', b') ← onResult pick f b
    pure (push f' (.forallE nm bi t b'))
  | e => pick f e

/-- Rebuild the type at node `i` with the domain of its last Π binder
replaced by node `d`. -/
partial def onLastDomain (d : Nat) (f : File) (i : Nat) : Option (File × Nat) :=
  match f.exprs.getD i (.bvar 0) with
  | .forallE nm bi t b =>
    match f.exprs.getD b (.bvar 0) with
    | .forallE .. => do
      let (f', b') ← onLastDomain d f b
      pure (push f' (.forallE nm bi t b'))
    | _ => some (push f (.forallE nm bi d b))
  | _ => none

/-- Rebuild the type at node `i` with the domain of its first Π binder
rebuilt by `g`. -/
def onFirstDomain (g : File → Nat → Option (File × Nat)) (f : File) (i : Nat) : Option (File × Nat) :=
  match f.exprs.getD i (.bvar 0) with
  | .forallE nm bi t b => do
    let (f', t') ← g f t
    pure (push f' (.forallE nm bi t' b))
  | _ => none

def pickIndexToBVar0 (g : File) (e : ExprEnt) : Option (File × Nat) :=
  match e with
  | .app fn _ =>
    let (g1, v) := push g (.bvar 0)
    some (push g1 (.app fn v))
  | _ => none

def pickSortTo (l : Nat) (g : File) (e : ExprEnt) : Option (File × Nat) :=
  match e with
  | .sort _ => some (push g (.sort l))
  | _ => none

def pickConstTo (src dst : Nat) (g : File) (e : ExprEnt) : Option (File × Nat) :=
  match e with
  | .const n us => if n == src then some (push g (.const dst us)) else none
  | _ => none

def pickProjIdx (k : Nat) (g : File) (e : ExprEnt) : Option (File × Nat) :=
  match e with
  | .proj tn _ s => some (push g (.proj tn k s))
  | _ => none

def setBlock (f : File) (k : Nat) (b : IndBlock) : File := withDecl f k (.indD b)

def mapCtor (b : IndBlock) (n : Nat) (g : IndCtor → IndCtor) : IndBlock :=
  { b with ctors := b.ctors.map fun c => if c.cv.name == n then g c else c }

def mapRec (b : IndBlock) (g : IndRec → IndRec) : IndBlock := { b with recs := b.recs.map g }

def mapType (b : IndBlock) (g : IndType → IndType) : IndBlock := { b with types := b.types.map g }

def ctorType (b : IndBlock) (n : Nat) : Except String Nat :=
  match b.ctors.find? (·.cv.name == n) with
  | some c => .ok c.cv.type
  | none => .error "no such constructor"

def opt {α : Type} (what : String) : Option α → Except String α
  | some a => .ok a
  | none => .error s!"cannot build {what}"

/-- `False : Prop` with no constructors and its recursor
`False.rec.{u} : (motive : False → Sort u) → (t : False) → motive t`, as
Lean exports it. -/
def falseBlock (f : File) : File × IndBlock × Nat :=
  let (f, iFalse) := pushName f (.str 0 "False")
  let (f, iRec) := pushName f (.str iFalse "rec")
  let (f, iU) := pushName f (.str 0 "u")
  let (f, lU) := levelIx f (.param iU)
  let (f, prop) := push f (.sort 0)
  let (f, sU) := push f (.sort lU)
  let (f, cFalse) := push f (.const iFalse [])
  let (f, motTy) := push f (.forallE 0 .default cFalse sU)
  let (f, b0) := push f (.bvar 0)
  let (f, b1) := push f (.bvar 1)
  let (f, ap) := push f (.app b1 b0)
  let (f, inner) := push f (.forallE 0 .default cFalse ap)
  let (f, recTy) := push f (.forallE 0 .implicit motTy inner)
  let ty : IndType :=
    { cv := ⟨iFalse, [], prop⟩, all := some [iFalse], ctors := [], isRec := false,
      isReflexive := false, isUnsafe := false, numIndices := 0, numNested := 0, numParams := 0 }
  let rc : IndRec :=
    { cv := ⟨iRec, [iU], recTy⟩, all := some [iFalse], isUnsafe := false, k := false,
      numIndices := 0, numMinors := 0, numMotives := 1, numParams := 0, rules := [] }
  (f, { all := none, isUnsafe := none, types := [ty], ctors := [], recs := [rc] }, cFalse)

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
  let iPM ← nameIx m "PM"
  -- the inductive blocks
  let iTaut ← nameIx m "PM.Thm.taut"
  let iNeg ← nameIx m "PM.F.neg"
  let iVar ← nameIx m "PM.F.var"
  let iNat ← nameIx m "Nat"
  let kThm ← blockIx m "PM.Thm"
  let kF ← blockIx m "PM.F"
  let bThm ← blockAt f kThm
  let bF ← blockAt f kF
  let rThm ← opt "PM.Thm's recursor" bThm.recs.head?
  let rF ← opt "PM.F's recursor" bF.recs.head?
  -- 11. PM.Thm.taut's result index replaced by its own field, the recursor record left as it was
  let tTaut ← ctorType bThm iTaut
  let (f11, tTaut') ← opt "the index mutant" (onResult pickIndexToBVar0 f tTaut)
  let m11 := setBlock f11 kThm (mapCtor bThm iTaut fun c => { c with cv := { c.cv with type := tTaut' } })
  -- 12. PM.Thm.rec's motive into Sort u_mut (a new level parameter), not Prop
  let (f12a, iU) := pushName f (.str 0 "u_mut")
  let (f12b, lU) := levelIx f12a (.param iU)
  let (f12, recTy12) ← opt "the large-elimination mutant"
    (onFirstDomain (fun g t => onResult (pickSortTo lU) g t) f12b rThm.cv.type)
  let m12 := setBlock f12 kThm (mapRec bThm fun r => { r with cv := { r.cv with levelParams := [iU], type := recTy12 } })
  -- 13. PM.F.rec's rules for PM.F.var and PM.F.neg exchange their right-hand sides
  let rules13 ← match rF.rules with
    | r0 :: r1 :: rest => pure ({ r0 with rhs := r1.rhs } :: { r1 with rhs := r0.rhs } :: rest)
    | _ => throw "PM.F.rec has fewer than two rules"
  let m13 := setBlock f kF (mapRec bF fun r => { r with rules := rules13 })
  -- 14. a field PM.F → PM.F added in front of PM.F.neg's field
  let tNeg ← ctorType bF iNeg
  let (f14a, cF) := push f (.const iF [])
  let (f14b, fToF) := push f14a (.forallE 0 .default cF cF)
  let (f14, tNeg') := push f14b (.forallE 0 .default fToF tNeg)
  let m14 := setBlock f14 kF (mapCtor bF iNeg fun c =>
    { c with cv := { c.cv with type := tNeg' }, numFields := c.numFields + 1 })
  -- 15. PM.F.var's result is Nat, not PM.F
  let tVar ← ctorType bF iVar
  let (f15, tVar') ← opt "the result mutant" (onResult (pickConstTo iF iNat) f tVar)
  let m15 := setBlock f15 kF (mapCtor bF iVar fun c => { c with cv := { c.cv with type := tVar' } })
  -- 16. in PM.F.rec's type, the major premise's domain is Nat, not PM.F
  let (f16a, cNat) := push f (.const iNat [])
  let (f16, rTy16) ← opt "the recursor-type mutant" (onLastDomain cNat f16a rF.cv.type)
  let m16 := setBlock f16 kF (mapRec bF fun r => { r with cv := { r.cv with type := rTy16 } })
  -- 17. the first projection on PProd gets index 2 (PProd has two fields)
  let hasProj (d : DeclEnt) : Bool := match valueOf d with
    | some v => (rewrite f v (pickProjIdx 2)).toBool
    | none => false
  let some k17 := f.decls.findIdx? (fun (d, _) => hasProj d) | throw "no value with a projection"
  let d17 := (f.decls.getD k17 default).1
  let some v17 := valueOf d17 | throw "no value"
  let (f17, v17') ← rewrite f v17 (pickProjIdx 2)
  let m17 := withDecl f17 k17 (setValue d17 v17')
  let name17 := m.names.getD ((cvOf d17).map (·.name) |>.getD 0) ""
  -- 18. a proof of False: False : Prop with no constructors, and PM.bad : False := PM.t2_01's proof
  let (f18a, bFalse, cFalse) := falseBlock f
  let (f18b, iBad) := pushName f18a (.str iPM "bad")
  let some v201 := valueOf d201 | throw "PM.t2_01 has no value"
  let m18 := insertAfter (insertAfter f18b k201 (.indD bFalse)) (k201 + 1) (.thmD ⟨iBad, [], cFalse⟩ v201 none)
  let mFalse := insertAfter f18a k201 (.indD bFalse)
  -- 19. PM.Thm.rec's record declares 0 indices (PM.Thm has one)
  let m19 := setBlock f kThm (mapRec bThm fun r => { r with numIndices := 0 })
  -- a control: PM.Thm's type record declares 0 indices and isRec false, fields Lean's kernel never reads
  let mFlags := setBlock f kThm (mapType bThm fun t => { t with numIndices := 0, isRec := false })
  -- the positive control: PM.t2_01 copied under the new name PM.t2_01_copy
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
    ⟨"ctor-index", "reject", "PM.Thm.taut's result is PM.Thm φ (its own field); the recursor record left as it was", m11⟩,
    ⟨"large-elim", "reject", "PM.Thm.rec's motive into Sort u_mut (a new level parameter), not Prop", m12⟩,
    ⟨"rec-rule", "reject", "PM.F.rec's rules for PM.F.var and PM.F.neg exchange their right-hand sides", m13⟩,
    ⟨"non-positive", "reject", "a field PM.F → PM.F added in front of PM.F.neg's field", m14⟩,
    ⟨"ctor-result", "reject", "PM.F.var's result is Nat, not PM.F", m15⟩,
    ⟨"rec-type", "reject", "in PM.F.rec's type, the major premise's domain is Nat, not PM.F", m16⟩,
    ⟨"proj-range", "reject", s!"in {name17}'s value, the first projection on PProd has index 2", m17⟩,
    ⟨"false-proof", "reject", "False : Prop with no constructors, and a theorem PM.bad : False whose value is PM.t2_01's proof", m18⟩,
    ⟨"flags-rec-indices", "reject", "PM.Thm.rec's record declares 0 indices (PM.Thm has one)", m19⟩,
    ⟨"control", "accept", "PM.t2_01 copied as PM.t2_01_copy (a correct extra theorem)", mc⟩,
    ⟨"false-block", "accept", "the False block alone (a correct extra block)", mFalse⟩,
    ⟨"flags-type-ignored", "accept", "PM.Thm's type record declares 0 indices and isRec false (fields Lean's kernel never reads)", mFlags⟩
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
