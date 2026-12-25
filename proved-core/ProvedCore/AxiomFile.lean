/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.11.0 (2026-12-23). First written for 0.10.0, the same day. New: the check of a file that may contain Lean's own axioms and Lean's
quotient constants, which `verifyBytes` (VerifyBytes.lean), what the command `verify` calls, asks of the declarations of a file that has one, and which the theorems of bounded-fragment/link/
(`BoundedFragmentLink/Axioms/GoodWith.lean`) are about.
-/
import ProvedCore.EndToEnd
import ProvedCore.EveryFile
import ProvedCore.AuxFree
import BoundedFragment.Axioms.Given

/-!
# The check of a file with given constants

`checkFileA` is `checkFile` (`ProvedCore/EveryFile.lean`) for a file whose records are declarations, **axioms, or Lean's quotient constants**. A
declaration is judged by the proved core as before (`judge`), in the environment of all the records before it. An axiom is stored without a proof if it is
one of Lean's own, over Lean's own constants, in that environment (`BoundedFragment.givenB`); any other is not accepted, and the file gets a no.
The four records of `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` are one record here; if they are Lean's (`leansQuot`), the quotient block is stored
(`BoundedFragment.quotBlock`): these four, with `Quot.lift` as a definition over a recursor of ours whose rule fires on `Quot.mk`, so the core
computes `Quot.lift f h (Quot.mk r a)` with the rules it has; and the statement of `Quot.sound` under a name of ours. A declaration after
them that names one of these two names is not accepted (`auxFree`).

On a file with declarations alone it is `checkFile` (`checkFileA_bound_decls`).
-/

namespace ProvedCore

open Fragment
open BoundedFragment (Given givenB quotBlock isQuotBlock auxFree)

/-- **A record of a file**: a declaration; an axiom with its name, level parameters and statement; or the quotient constants, each with its name,
level parameters and type. -/
inductive Rec where
  | decl (d : Checker.Translate.FDecl)
  | ax (c : Checker.Translate.FConst)
  | quot (cs : List Checker.Translate.FConst)

/-- What an axiom is stored as: its statement, with no value. -/
abbrev axInfo (c : Checker.Translate.FConst) : ConstInfo := ⟨c.lparams, c.type, .assumed⟩

/-- The declarations an accepted record stores. An axiom `c` is `.defn c.name ⟨_, _, .assumed⟩`: it stores the constant with its type and no
value, and con-leche's check never accepts such a declaration (`BoundedFragment.ChecksGiven`). The quotient constants are the quotient block. -/
def recDecls : Rec → List Decl
  | .decl d => toDecls d .accepted
  | .ax c => [.defn c.name (axInfo c)]
  | .quot _ => quotBlock

/-- The declarations a fully accepted file stores. -/
def fileDeclsA (fs : List Rec) : List Decl := fs.flatMap recDecls

/-- The names of Lean's quotient constants, in the order of `leansQuot`. -/
def quotNames : List Name := ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"]

/-- **The quotient constants as Lean declares them**: names, level parameters, types. -/
def leansQuot : List Checker.Translate.FConst :=
  [("Quot", quotCI), ("Quot.mk", mkCI), ("Quot.lift", liftCI), ("Quot.ind", indCI)].map fun p => ⟨p.1, p.2.lparams, p.2.type⟩

/-- What a constant's record says. -/
def recordOf (c : Checker.Translate.FConst) : Name × List Name × Expr := (c.name, c.lparams, c.type)

/-- Are the records Lean's quotient constants? The comparison ends at the first difference, so it costs no more than Lean's four take. -/
def isLeansQuot (cs : List Checker.Translate.FConst) : Bool := decide (cs.map recordOf = leansQuot.map recordOf)

theorem isLeansQuot_iff {cs : List Checker.Translate.FConst} : isLeansQuot cs = true ↔ cs = leansQuot := by
  unfold isLeansQuot
  rw [decide_eq_true_eq]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  refine (List.map_inj_right fun a b h => ?_).1 h
  obtain ⟨n, ps, T⟩ := a
  obtain ⟨n', ps', T'⟩ := b
  simp only [recordOf, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

/-- **The names of what the file has without a proof or a definition of its own**, in the order of the records: its axioms, and, where it has them, the four
quotient constants, always as `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`. -/
def givenNames (fs : List Rec) : List Name :=
  fs.flatMap fun f => match f with
    | .ax c => [c.name]
    | .quot _ => quotNames
    | .decl _ => []

/-- Is the record the quotient constants'? -/
def Rec.isQuot : Rec → Bool
  | .quot _ => true
  | _ => false

/-- Has the file the quotient constants? -/
def hasQuot (fs : List Rec) : Bool := fs.any Rec.isQuot

/-- The declarations among a file's records. -/
def declsOf (fs : List Rec) : List Checker.Translate.FDecl :=
  fs.filterMap fun f => match f with
    | .decl d => some d
    | _ => none

/-- A record with what became of it. -/
structure RecItem where
  src : Rec
  outcome : Outcome

/-- The run over a file with given constants: what became of each record. -/
structure RunA where
  items : List RecItem
  /-- (0.15.0) The names of the declined definitions and theorems whose check came to a place where structure eta would have been asked (`St.askedR`). -/
  asked : List Name := []

/-- The state of the run: the core's, over the environment `B` it started from; and whether the quotient block is stored. -/
structure StA where
  {B : Env}
  st : St B
  q : Bool

/-- The axioms there is a case of `Given` for. -/
def coveredAxioms : List Name := ["propext", "Quot.sound", "Classical.choice"]

/-- The reason an axiom that is not Lean's own is declined. -/
def notLeansAxiom (n : Name) : String :=
  s!"{n} is not one of the axioms covered: a covered one has Lean's own statement, over Lean's own constants (covered: {", ".intercalate coveredAxioms})"

/-- The reason quotient constants that are not Lean's own are declined. -/
def notLeansQuot : String :=
  s!"the file's quotient constants are not Lean's own {", ".intercalate quotNames}, over Lean's own Eq"

/-- Our two constants' names, in quotes, for a message. -/
def auxWords : String :=
  let quoted := BoundedFragment.auxNames.map fun n => "\"" ++ n ++ "\""
  " or ".intercalate quoted

/-- The reason a declaration that names one of our two constants is declined. -/
def auxWhy : String := "it names a constant this program keeps for itself, beside Lean's quotient constants: " ++ auxWords

/-- The core's own word for a constant it stores without a check: it knows it as an assumption. (`RunA.items` has what became of the record.) -/
def storedAxiom : String := "one of the axioms, stored without a proof"

def declaredTwice (n : Name) : String := s!"{n} is declared twice"

def notInScope : String := "its statement speaks of a constant that is not declared before it, or is not closed"

/-- `c`, stored by the core as an assumption, as a declaration whose check was declined is; or why not. -/
def assume {B : Env} (st : St B) (c : Checker.Translate.FConst) : St B × Option String :=
  let j := Judged.hole st (.thm c c.type) c storedAxiom .thm rfl rfl
  (st.step (.thm c c.type) j,
    if j.outcome.isRejected then some (if (st.env.env.find? c.name).isSome then declaredTwice c.name else notInScope) else none)

/-- The quotient block stored: `BoundedFragment.quotBlock`, in order. `Quot.lift` is a definition, `Quot.mk` a constructor, our constant a
recursor; the other three are rigid. -/
def PEnv.addQuot (E : PEnv) : PEnv :=
  (((((E.add "Quot" quotCI .thm).add "Quot.mk" mkCI .block).add liftAux liftAuxCI .block).add "Quot.lift" liftCI .defn).add "Quot.ind" indCI .thm).add
    soundAux soundCI .thm

theorem PEnv.addQuot_env (E : PEnv) : E.addQuot.env = applyAll quotBlock E.env := rfl

/-- One record. An axiom is accepted only if it is one of Lean's own where it stands, and the quotient constants only if they are Lean's; when they are not,
they are stored as assumptions, so that the rest of the file is still looked at. After the quotient constants an accepted declaration that names one
of our two constants is not accepted. -/
def stepA (budget : Nat) (s : StA) : Rec → StA × Outcome
  | .decl d =>
    let j := judge s.st budget d
    (⟨s.st.step d j, s.q⟩, match j.outcome with
      | .accepted => if s.q && !(toDecls d .accepted).all (auxFreeFast s.st.env.pool) then .declined auxWhy else .accepted
      | oc => oc)
  | .ax c =>
    let r := assume s.st c
    (⟨r.1, s.q⟩, match r.2 with
      | some why => .rejected c.name why
      | none => if givenB s.q s.st.env.env [.defn c.name (axInfo c)] then .accepted else .declined (notLeansAxiom c.name))
  | .quot cs =>
    if isLeansQuot cs && givenB s.q s.st.env.env quotBlock then (⟨{ St.start s.st.env.addQuot with askedR := s.st.askedR }, true⟩, .accepted)
    else
      let r := cs.foldl (fun (r : St s.B × Option (Name × String)) c => match r.2 with
        | some _ => r
        | none => let a := assume r.1 c; (a.1, a.2.map (c.name, ·))) (s.st, none)
      (⟨r.1, s.q⟩, match r.2 with
        | some (n, why) => .rejected n why
        | none => .declined notLeansQuot)

/-- Handle the records in order, each declaration with `budget` ticks, stopping at the first reject. `acc`: the items so far, last first. -/
def goA (budget : Nat) : StA → List RecItem → List Rec → RunA
  | s, acc, [] => ⟨acc.reverse, s.st.askedR⟩
  | s, acc, f :: fs =>
    if s.st.rejected then ⟨acc.reverse, s.st.askedR⟩
    else let r := stepA budget s f; goA budget r.1 (⟨f, r.2⟩ :: acc) fs

/-- `judge`, with the pool handed through: an argument, so that Lean's compiler reads it out of the state before the call and not after it, for which it would keep the whole environment. -/
@[noinline] def judgeWith {B : Env} (st : St B) (budget : Nat) (d : Checker.Translate.FDecl) (pool : SPool) : Judged st d × SPool := (judge st budget d, pool)

/-- (0.15.0) `goA`, the lists and the pool taken out of the state before a declaration is judged, as in `goFast` (Check.lean): nothing else holds the state then, so the environment's table can take the new constant in place. (Where `goA` holds it, the table is
copied for each declaration.) An axiom and the quotient constants go by `stepA`: they are few. -/
def goAFast (budget : Nat) : StA → List RecItem → List Rec → RunA
  | s, acc, [] => ⟨acc.reverse, s.st.askedR⟩
  | s, acc, .decl d :: fs =>
    if s.st.rejected then ⟨acc.reverse, s.st.askedR⟩
    else match s with
      | ⟨st, q⟩ =>
        let itemsR := st.itemsR
        let declsR := st.declsR
        let askedR := st.askedR
        let r := judgeWith st budget d st.env.pool
        let j := r.1
        let oc := match j.outcome with
          | .accepted => if q && !(toDecls d .accepted).all (auxFreeFast r.2) then .declined auxWhy else .accepted
          | oc => oc
        goAFast budget ⟨st.stepOn itemsR declsR askedR rfl rfl d j, q⟩ (⟨.decl d, oc⟩ :: acc) fs
  | s, acc, .ax c :: fs =>
    if s.st.rejected then ⟨acc.reverse, s.st.askedR⟩
    else let r := stepA budget s (.ax c); goAFast budget r.1 (⟨.ax c, r.2⟩ :: acc) fs
  | s, acc, .quot cs :: fs =>
    if s.st.rejected then ⟨acc.reverse, s.st.askedR⟩
    else let r := stepA budget s (.quot cs); goAFast budget r.1 (⟨.quot cs, r.2⟩ :: acc) fs

/-- The compiled program runs the second for the first. -/
@[csimp] theorem goA_eq : @goA = @goAFast := by
  funext budget s acc fs
  induction fs generalizing s acc with
  | nil => rfl
  | cons f fs ih =>
    cases f <;> unfold goA goAFast <;> split
    all_goals first | rfl | exact ih _ _

/-- The run over a file with given constants. -/
def runA (fs : List Rec) (budget : Nat) : RunA := goA budget ⟨St.empty, false⟩ [] fs

/-- Every record was handled and accepted. -/
def allAcceptedA (n : Nat) (r : RunA) : Bool :=
  decide (r.items.length = n) && r.items.all fun it => match it.outcome with
    | .accepted => true
    | _ => false

/-- The answer of `checkFileA`. -/
structure FileCheckA where
  /-- The run it rests on: the reasons, when the answer is no. -/
  run : RunA
  /-- `some N`: yes, at the bound `N`. `none`: no. -/
  bound? : Option Nat
  /-- The names of the axioms and quotient constants in the file: a yes covers proofs that use them. -/
  given : List Name

/-- The first of the bounds below which the declarations' levels stay (as in `checkFile`). -/
def firstBound (bounds : List Nat) (ds : List Decl) (levelBudget : Nat) : Option Nat :=
  let A := LevelSearch.pairs levelBudget ds (LevelSearch.sums ds)
  bounds.find? fun N => levelsBelow N A ds

/-- `firstBound`, the larger stored parts of the terms and levels remembered. -/
def firstBoundFast (bounds : List Nat) (ds : List Decl) (levelBudget : Nat) : Option Nat :=
  let xs := LevelSearch.sums ds
  let ix := LevelSearch.Index.make (LevelSearch.pairs levelBudget ds xs)
  bounds.find? fun N => LevelSearch.below N ix ds xs

/-- The compiled program runs the second for the first. -/
@[csimp] theorem firstBound_eq : @firstBound = @firstBoundFast := by
  funext bounds ds levelBudget
  unfold firstBound firstBoundFast
  simp only [LevelSearch.below_eq]
  rfl

/-- Did the search for the level values run out of its budget? (For the report.) -/
def levelsUndecidedA (fs : List Rec) (levelBudget : Nat) : Bool :=
  !(fileDeclsA fs).isEmpty && (LevelSearch.pairs levelBudget (fileDeclsA fs) (LevelSearch.sums (fileDeclsA fs))).isEmpty

/-- **The check of a file that may contain Lean's axioms and quotient constants.** The answer is yes at a bound when every record was accepted (each
declaration by the proved core, each axiom as one of Lean's own, the quotient constants as Lean's) and the file's universe levels stay below that bound. -/
def checkFileA (bounds : List Nat) (fs : List Rec) (budget : Nat) (levelBudget : Nat := defaultLevelBudget) : FileCheckA :=
  let r := runA fs budget
  { run := r
    bound? := if allAcceptedA fs.length r then firstBound bounds (fileDeclsA fs) levelBudget else none
    given := givenNames fs }

/-! ## What a yes was found to be -/

/-- **An accepted record, in the environment `E` of the records before it**; `q`: are the quotient constants among them? A declaration passes con-leche's
check there, at every level oracle, its records are what is stored (`Faithful`, `AnnOk`), and after the quotient constants it names none of ours; an axiom
is one of Lean's own there; the quotient constants are Lean's, over Lean's `Eq`. -/
def RecOk (q : Bool) (E : Env) : Rec → Prop
  | .decl d => (∀ o : LevelOracle, @Checks o E (toDecls d .accepted)) ∧ Faithful d .accepted ∧ AnnOk E d .accepted ∧
      (q = true → ∀ x ∈ toDecls d .accepted, auxFree x = true)
  | .ax c => Given q E [.defn c.name (axInfo c)]
  | .quot cs => cs = leansQuot ∧ Given q E quotBlock

/-- Every record is accepted in the environment of the ones before it. -/
inductive FileOk : Bool → Env → List Rec → Prop
  | nil {q : Bool} {E : Env} : FileOk q E []
  | cons {q : Bool} {E : Env} {f : Rec} {fs : List Rec} : RecOk q E f → FileOk (q || f.isQuot) (applyAll (recDecls f) E) fs → FileOk q E (f :: fs)

theorem toDecls_accepted_shape (d : Checker.Translate.FDecl) :
    toDecls d .accepted = [] ∨ ∃ x, toDecls d .accepted = [x] ∧ ∀ c ps T, x ≠ .hole c ps T := by
  cases d with
  | defn c v => exact .inr ⟨_, rfl, fun _ _ _ h => by cases h⟩
  | thm c v => exact .inr ⟨_, rfl, fun _ _ _ h => by cases h⟩
  | induct types ctors recs =>
    simp only [toDecls]
    split
    · exact .inr ⟨_, rfl, fun _ _ _ h => by cases h⟩
    · exact .inl rfl

/-- What the core stores for an assumption it takes. -/
theorem hole_env {B : Env} {st : St B} {d : Checker.Translate.FDecl} {c : Checker.Translate.FConst} {why : String} {role : Role}
    {hd : toDecls d (.declined why) = [.hole c.name c.lparams c.type]}
    {hr : toDecls d (.rejected c.name "the type of a declaration stored as an assumption is not in scope") = []}
    (h : (Judged.hole st d c why role hd hr).outcome.isRejected = false) :
    (Judged.hole st d c why role hd hr).env.env = st.env.env.add c.name (axInfo c) := by
  unfold Judged.hole at h ⊢
  split
  · rfl
  · rename_i hn
    split at h
    · rename_i h1 h2
      exact (hn _ _ h1 h2).elim
    · simp [Judged.reject, Outcome.isRejected] at h

theorem assume_env {B : Env} {st : St B} {c : Checker.Translate.FConst} (h : (assume st c).2 = none) :
    (assume st c).1.env.env = st.env.env.add c.name (axInfo c) := by
  simp only [assume] at h ⊢
  split at h
  · cases h
  · rename_i hr
    exact hole_env (by simpa using hr)

/-- One step: an accepted record is `RecOk`, and the core's environment afterwards is the one with what it stores. -/
theorem stepA_ok {budget : Nat} {s : StA} {f : Rec} (h : (stepA budget s f).2 = .accepted) :
    RecOk s.q s.st.env.env f ∧ (stepA budget s f).1.st.env.env = applyAll (recDecls f) s.st.env.env ∧ (stepA budget s f).1.q = (s.q || f.isQuot) := by
  obtain ⟨st, q⟩ := s
  cases f with
  | decl d =>
    simp only [stepA] at h ⊢
    have haux : (judge st budget d).outcome = .accepted ∧ (q = true → ∀ x ∈ toDecls d .accepted, auxFree x = true) := by
      revert h
      cases (judge st budget d).outcome with
      | accepted =>
        simp only
        split
        · intro h; cases h
        · rename_i hq
          intro _
          refine ⟨trivial, fun hq' x hx => ?_⟩
          simp only [hq', Bool.true_and, Bool.not_eq_true', Bool.not_eq_false] at hq
          exact auxFreeFast_sound (List.all_eq_true.1 hq x hx)
      | _ => intro h; cases h
    obtain ⟨h, haux⟩ := haux
    generalize judge st budget d = j at h ⊢
    obtain ⟨oc, env, henv, hok, hfaith, hann⟩ := j
    simp only at h
    subst h
    have happ : ∀ (xs ys : List Decl) (E : Env), applyAll (xs ++ ys) E = applyAll ys (applyAll xs E) := by
      intro xs
      induction xs with
      | nil => intro _ _; rfl
      | cons x xs ih => intro ys E; exact ih ys _
    refine ⟨⟨fun o => ?_, hfaith, hann, haux⟩, ?_, by simp [Rec.isQuot]⟩
    · have h1 := hok o
      rcases toDecls_accepted_shape d with h2 | ⟨x, h2, h3⟩
      · rw [h2]; exact .nil
      · rw [h2] at h1 ⊢
        have h4 := @ChecksH.mid o _ _ _ _ h1
        rw [← st.henv] at h4
        refine .cons ?_ .nil
        cases x with
        | defn _ _ => exact h4
        | thm _ _ _ => exact h4
        | ind _ => exact h4
        | hole c ps T => exact absurd rfl (h3 c ps T)
    · show env.env = _
      rw [henv, happ, ← st.henv]
      rfl
  | ax c =>
    simp only [stepA] at h ⊢
    split at h
    · cases h
    · rename_i hr
      split at h
      · rename_i hg
        exact ⟨BoundedFragment.givenB_iff.1 hg, assume_env hr, by simp [Rec.isQuot]⟩
      · cases h
  | quot cs =>
    by_cases hg : (isLeansQuot cs && givenB q st.env.env quotBlock) = true
    · have h1 : stepA budget ⟨st, q⟩ (.quot cs) = (⟨{ St.start st.env.addQuot with askedR := st.askedR }, true⟩, .accepted) := by
        unfold stepA
        exact ite_eq_left hg
      rw [h1]
      rw [Bool.and_eq_true] at hg
      exact ⟨⟨isLeansQuot_iff.1 hg.1, BoundedFragment.givenB_iff.1 hg.2⟩, rfl, by simp [Rec.isQuot]⟩
    · simp only [stepA] at h
      rw [ite_eq_right hg] at h
      simp only at h
      split at h <;> cases h

theorem goA_ok {budget : Nat} : ∀ (fs : List Rec) (s : StA) (acc : List RecItem),
    (goA budget s acc fs).items.length = acc.length + fs.length → (∀ it ∈ (goA budget s acc fs).items, it.outcome = .accepted) →
      FileOk s.q s.st.env.env fs
  | [], _, _, _, _ => .nil
  | f :: fs, s, acc, hl, h => by
    have hmem : ∀ (fs : List Rec) (s : StA) (acc : List RecItem), ∀ it ∈ acc, it ∈ (goA budget s acc fs).items := by
      intro fs
      induction fs with
      | nil => intro s acc it hit; simpa [goA] using hit
      | cons f fs ih =>
        intro s acc it hit
        simp only [goA]
        split
        · simpa using hit
        · exact ih _ _ it (List.mem_cons_of_mem _ hit)
    simp only [goA] at hl h
    split at hl
    · simp at hl
    · rename_i hr
      simp only [hr] at h
      obtain ⟨h1, h2, h3⟩ := stepA_ok (h ⟨f, (stepA budget s f).2⟩ (hmem _ _ _ _ List.mem_cons_self))
      refine .cons h1 ?_
      rw [← h2, ← h3]
      exact goA_ok fs _ _ (by simpa [Nat.add_assoc, Nat.add_comm 1] using hl) h

/-- **What a yes is**: the bound is one of those asked for, every record is accepted where it stands, the level census passes at that bound on
some list of level values, and every stored constant is listed at level values 0. -/
theorem checkFileA_yes {bounds : List Nat} {fs : List Rec} {budget levelBudget N : Nat}
    (h : (checkFileA bounds fs budget levelBudget).bound? = some N) :
    N ∈ bounds ∧ FileOk false Env.empty fs ∧
      ∃ A, BoundedFragment.levelCensus N A (fileDeclsA fs) = true ∧ coversZero A (fileDeclsA fs) = true := by
  simp only [checkFileA] at h
  split at h
  · rename_i hacc
    simp only [allAcceptedA, Bool.and_eq_true, decide_eq_true_eq] at hacc
    unfold firstBound at h
    have h1 := List.find?_some h
    simp only [levelsBelow, Bool.and_eq_true] at h1
    refine ⟨List.mem_of_find?_eq_some h, ?_, _, h1.1, h1.2⟩
    refine goA_ok (budget := budget) fs ⟨St.empty, false⟩ [] (by simpa [runA] using hacc.1) fun it hit => ?_
    have h2 := List.all_eq_true.1 hacc.2 it hit
    revert h2
    cases it.outcome <;> simp
  · simp at h

/-! ## A file of declarations alone -/

theorem fileDeclsA_decls (ds : List Checker.Translate.FDecl) : fileDeclsA (ds.map .decl) = fileDecls ds := by
  simp [fileDeclsA, fileDecls, List.flatMap_map, recDecls]

theorem givenNames_decls (ds : List Checker.Translate.FDecl) : givenNames (ds.map .decl) = [] := by
  induction ds with
  | nil => rfl
  | cons d ds ih => exact ih

theorem hasQuot_decls (ds : List Checker.Translate.FDecl) : hasQuot (ds.map .decl) = false := by
  simp [hasQuot, Rec.isQuot]

/-- A file for which no name is given is a list of declarations. -/
theorem eq_decls_of_givenNames : ∀ {fs : List Rec}, givenNames fs = [] → ∃ ds : List Checker.Translate.FDecl, fs = ds.map .decl
  | [], _ => ⟨[], rfl⟩
  | .ax c :: fs, h => by simp [givenNames] at h
  | .quot cs :: fs, h => by simp [givenNames, quotNames] at h
  | .decl d :: fs, h => by
    obtain ⟨ds, rfl⟩ := eq_decls_of_givenNames (fs := fs) (by simpa [givenNames] using h)
    exact ⟨d :: ds, rfl⟩

theorem goA_decls (budget : Nat) : ∀ (ds : List Checker.Translate.FDecl) (st : St) (acc : List RecItem),
    acc.reverse.map (·.outcome) = st.items.map (·.outcome) →
      (goA budget ⟨st, false⟩ acc (ds.map .decl)).items.map (·.outcome) = (go budget st ds).items.map (·.outcome)
  | [], _, _, h => h
  | d :: ds, st, acc, h => by
    have h1 : stepA budget ⟨st, false⟩ (.decl d) = (⟨st.step d (judge st budget d), false⟩, (judge st budget d).outcome) := by
      simp only [stepA, Bool.false_and, Bool.false_eq_true, ite_false, Prod.mk.injEq, true_and]
      split <;> simp_all
    simp only [List.map_cons, goA, go]
    split
    · exact h
    · rw [h1]
      exact goA_decls budget ds _ _ (by simp [St.step_items, h])

/-- **On a file of declarations alone `checkFileA` answers what `checkFile` does.** -/
theorem checkFileA_bound_decls (bounds : List Nat) (ds : List Checker.Translate.FDecl) (budget levelBudget : Nat) :
    (checkFileA bounds (ds.map .decl) budget levelBudget).bound? = (checkFile bounds ds budget levelBudget).bound? := by
  have h2 := goA_decls budget ds St.empty [] rfl
  have h3 : allAcceptedA (ds.map Rec.decl).length (runA (ds.map .decl) budget) = allAccepted (run ds budget) := by
    have key : ∀ (xs : List RecItem) (ys : List Item), xs.map (·.outcome) = ys.map (·.outcome) →
        (xs.all fun it => match it.outcome with | .accepted => true | _ => false) =
          ys.all fun it => match it.outcome with | .accepted => true | _ => false := by
      intro xs ys h
      have h' := congrArg (fun l : List Outcome => l.all fun o => match o with | .accepted => true | _ => false) h
      simpa [List.all_map, Function.comp_def] using h'
    unfold allAcceptedA allAccepted runA run
    rw [key _ _ h2]
    cases hall : (go budget St.empty ds).items.all fun it => match it.outcome with | .accepted => true | _ => false with
    | false => simp
    | true =>
      have h4 := run_all_items ds budget (fun it hit => by
        have h5 := List.all_eq_true.1 hall it hit
        revert h5
        cases it.outcome <;> simp)
      have h6 := congrArg List.length h2
      have h7 := congrArg List.length h4
      simp only [List.length_map, run] at h6 h7
      simp [h6, h7]
  simp only [checkFileA, checkFile, h3, fileDeclsA_decls]
  rfl

end ProvedCore
