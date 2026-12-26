/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.9.0 (2026-12-23). New in 0.7.1: the check of a whole file, one computable function, which `verifyBytes`
(VerifyBytes.lean), what the command `verify` calls, asks of a file's declarations, and which the theorems of bounded-fragment/link/ (`BoundedFragmentLink/EveryFile.lean`) are about.
-/
import ProvedCore.Check
import BoundedFragment.Census
import ProvedCore.LevelSearch

/-!
# The check of a whole file

`checkFile bounds decls budget levelBudget` answers for a file's declarations as the reader hands them over: yes at a
bound (`bound? = some N`), or no (`none`). A yes at `N` means that two things were found to hold:

1. the proved core (`run`) accepted **every** declaration;
2. the file's universe levels stay below `N` (`levelsBelow`): start from every stored constant with all its level
   parameters set to 0, follow every constant each statement, value, proof and recursor rule uses at the level values it
   is used at, and every sort met on the way is `Sort k` with `k < N`.

What a yes implies is proved, for every list of declarations, in the package `bounded-fragment/link/`, module `BoundedFragmentLink.EveryFile`. This module proves
the two checking functions below equal (`checkFile_eq`). The command `proved-core verify` (`ProvedCoreMain.lean`) calls `verifyBytes`, which asks `checkFile` of the declarations that the file's records say,
when there is neither an axiom, nor a quotient constant, nor (0.18.0) an opaque constant among them (else `checkFileA` or `checkFileH`: `checkHiding`, VerifyBytes.lean); and the theorems of that module are about `checkFile`.
(Since 0.15.0 the command has a second kind of yes, with structure eta, which is not a yes of `checkFile`: EtaFile.lean.)

The list of level values (`levelPairs`) is found by an unproved search and then checked, so the theorems need nothing
of the search. It is no part of what a yes means: it only makes sure that every constant is covered at level values 0. The
model speaks of each constant at every choice of level values at which it, and everything it is built from, stays below
the bound (`BoundedFragmentLink.StaysBelow`). Until 0.7.1 it was asked only at the listed values, which could leave a
type's elements identified (`BoundedFragmentLinkTests/EveryFileDegenerate.lean`).

(0.8.2) The definitions here are the ones the theorems speak of, and Lean's kernel can run them on a small file. The compiled
program does not run `levelsBelow` as it is written, since it walks terms and levels as trees: `checkFile_eq` proves `checkFile` equal to `checkFileFast`, which
remembers the larger stored parts (`LevelSearch.lean`), and its attribute `csimp` has Lean's compiler put the second for the first, which it does only with such a
proof.

A file has definitions, theorems and inductive blocks here and nothing else (`Checker.Translate.FDecl` has these three
constructors): a file with an opaque constant is declined by `check`, and (0.18.0) goes to `checkFileH` (`HiddenFile.lean`) by `verify`; without opaque constants, one with an axiom
or a quotient constant is declined by `check` and goes to `checkFileA` (`AxiomFile.lean`) by `verify`: none of them reaches `checkFile`.
-/

namespace ProvedCore

open Fragment

/-- The fragment declarations a fully accepted file stores: a definition, a theorem with its proof, or an inductive
block generated from the specification read off its records. -/
def fileDecls (decls : List Checker.Translate.FDecl) : List Decl :=
  decls.flatMap fun d => toDecls d .accepted

/-- Every declaration the run handled was accepted. -/
def allAccepted (st : St) : Bool :=
  st.items.all fun it => match it.outcome with
    | .accepted => true
    | _ => false

/-- The pairs (constant, level values) the file reaches from every stored constant at level values 0. Found by a
search of at most `levelBudget` steps (`LevelSearch.pairs`; none at all when it is not done by then); checked afterwards by
`levelsBelow`. -/
def levelPairs (decls : List Checker.Translate.FDecl) (levelBudget : Nat) : List (Name × List Nat) :=
  LevelSearch.pairs levelBudget (fileDecls decls) (LevelSearch.sums (fileDecls decls))

/-- Did the search for the level values run out of its budget? (For the report.) -/
def levelsUndecided (decls : List Checker.Translate.FDecl) (levelBudget : Nat) : Bool :=
  !(fileDecls decls).isEmpty && (levelPairs decls levelBudget).isEmpty

/-- Every stored constant is in the list at level values 0. -/
def coversZero (A : List (Name × List Nat)) (ds : List Decl) : Bool :=
  let T := BoundedFragment.censusTrie A
  ds.all fun d => d.stores.all fun p => BoundedFragment.trieMem T p.1 (p.2.lparams.map fun _ => 0)

/-- The level check at the bound `N`: the list `A` is closed under what the declarations use, every sort met is below
`N`, and every stored constant is in `A` at level values 0. -/
def levelsBelow (N : Nat) (A : List (Name × List Nat)) (ds : List Decl) : Bool :=
  BoundedFragment.levelCensus N A ds && coversZero A ds

/-- The search's budget when the caller names none. In the search with tables, each pair taken off the
list of work costs one step, and a new one what `LevelSearch.Maps.cost` says besides. The check of what was found is not
charged to it. (Until 0.8.1 it was 10^9, of steps that could each walk a declaration as a tree.)
-/
def defaultLevelBudget : Nat := 20000000

/-- The answer of `checkFile`, with the run it rests on (kept for the report). -/
structure FileCheck where
  /-- The proved core's run over the declarations: the reasons, when the answer is no. -/
  st : St
  /-- `some N`: yes, at the bound `N`. `none`: no. -/
  bound? : Option Nat

/-- **The check of a file.** Run the proved core on the declarations, each with the work budget `budget`; if it accepted
every one of them, find the first bound in `bounds` below which the file's universe levels stay. The answer is yes at
that bound, and no when a declaration was not accepted or no bound of the list fits. -/
def checkFile (bounds : List Nat) (decls : List Checker.Translate.FDecl) (budget : Nat)
    (levelBudget : Nat := defaultLevelBudget) : FileCheck :=
  let st := run decls budget
  { st := st
    bound? := if allAccepted st then
        let ds := fileDecls decls
        let A := levelPairs decls levelBudget
        bounds.find? fun N => levelsBelow N A ds
      else none }

/-- `checkFile`, the larger stored parts of the file's terms and levels remembered in the level check. -/
def checkFileFast (bounds : List Nat) (decls : List Checker.Translate.FDecl) (budget : Nat)
    (levelBudget : Nat := defaultLevelBudget) : FileCheck :=
  let st := run decls budget
  { st := st
    bound? := if allAccepted st then
        let ds := fileDecls decls
        let xs := LevelSearch.sums ds
        let ix := LevelSearch.Index.make (LevelSearch.pairs levelBudget ds xs)
        bounds.find? fun N => LevelSearch.below N ix ds xs
      else none }

/-- **The function compiled for `checkFile` equals it.** `verifyBytes`, what `verify` calls, asks it of the declarations that a file's records say, when there is neither an axiom, nor a quotient constant, nor an opaque constant among them. -/
@[csimp] theorem checkFile_eq : @checkFile = @checkFileFast := by
  funext bounds decls budget levelBudget
  unfold checkFile checkFileFast
  have h : ∀ N, levelsBelow N (levelPairs decls levelBudget) (fileDecls decls) =
      LevelSearch.below N (LevelSearch.Index.make (LevelSearch.pairs levelBudget (fileDecls decls) (LevelSearch.sums (fileDecls decls))))
        (fileDecls decls) (LevelSearch.sums (fileDecls decls)) := fun N => (LevelSearch.below_eq N _ _).symm
  simp only [h]

/-- The bounds the command line tries, in order: the two at which the theorems have a model with no assumption. -/
def verifyBounds : List Nat := [3, 4]

/-- The file's inductive types without a constructor, whatever their level parameters, parameters and indices: Lean's own
`False`, `Empty` and `PEmpty` are such. (0.7.2; in 0.7.1 only those without level parameters, parameters and indices.) That
no theorem of an accepted file states one of them, at any arguments, is `BoundedFragmentLink.Good.no_own_empty`. -/
def emptyTypes (decls : List Checker.Translate.FDecl) : List Name :=
  decls.filterMap fun d => match d with
    | .induct [t] _ _ => if t.ctors.isEmpty then some t.c.name else none
    | _ => none

/-- The shape of Lean's `Eq`: parameters `α` and `a : α`, one index of type `α`, one constructor, which has no field and
whose index is `a`. (`BoundedFragmentLink.IsEquality`, decided.) -/
def isEqualityShape (S : IndSpec) : Bool :=
  match S.params, S.indices, S.ctors with
  | [.bvar 0, _], [.bvar 1], [c] => decide (c.fields = []) && decide (c.idx = [.bvar 0])
  | _, _, _ => false

/-- The file's inductive types with the shape of Lean's `Eq`, found by shape and never by name: the equalities the theorem
speaks of (0.7.3). A type that is only called `Eq` is not among them, and of an equation stated with such a type the theorem
says nothing. That these are all and only those is `BoundedFragmentLink.equalityTypes_iff`. -/
def equalityTypes (decls : List Checker.Translate.FDecl) : List Name :=
  (fileDecls decls).filterMap fun d => match d with
    | .ind S => if isEqualityShape S then some S.name else none
    | _ => none

/-- The names of the file's theorems, in file order. -/
def theoremNames (decls : List Checker.Translate.FDecl) : List Name :=
  decls.filterMap fun d => match d with
    | .thm c _ => some c.name
    | _ => none

end ProvedCore
