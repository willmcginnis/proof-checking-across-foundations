/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.18.0 (2026-12-25). New: the check of a file with opaque constants.
-/
import ProvedCore.Hidden

/-!
# The check of a file with opaque constants

`checkFileH H` is `checkFileA` (AxiomFile.lean) for a file in which `H` names some definitions, the opaque constants. Such a definition is judged by the proved core as every other (`judge`): its type is a type, and its value has that type. Then it is stored
**without its value** (`assume`, as an axiom is), so no check after it can use the value. All else is `stepA`.

`checkFileH_yes`: what a yes is. `FileOkH.fileOk` (Hidden.lean) makes `FileOk` of it, with every value there.

The levels are counted with the values (`firstBound` on `fileDeclsA`): the model's member for `c` is the value of `v`, so `v` has to stay below the bound too.
-/

namespace ProvedCore

open Fragment
open BoundedFragment (Given quotBlock)

/-- Does `H` name the record: a definition, to be stored without its value? -/
def Rec.hiddenBy (H : Name → Bool) : Rec → Bool
  | .decl (.defn c _) => H c.name
  | _ => false

/-- One record. A definition that `H` names is judged as every declaration is, and then stored as an axiom is: its name, its level parameters and its type, whether it was accepted or declined. -/
def stepH (H : Name → Bool) (budget : Nat) (s : StA) : Rec → StA × Outcome
  | .decl (.defn c v) =>
    if H c.name then
      let r := stepA budget s (.decl (.defn c v))
      match r.2 with
      | .accepted =>
        let a := assume s.st c
        (⟨a.1, s.q⟩, match a.2 with
          | some why => .rejected c.name why
          | none => .accepted)
      | .declined why =>
        let a := assume s.st c
        (⟨{ a.1 with askedR := r.1.st.askedR }, s.q⟩, match a.2 with
          | some why' => .rejected c.name why'
          | none => .declined why)
      | _ => r
    else stepA budget s (.decl (.defn c v))
  | f => stepA budget s f

/-- `goA`, with `stepH` for `stepA`. -/
def goH (H : Name → Bool) (budget : Nat) : StA → List RecItem → List Rec → RunA
  | s, acc, [] => ⟨acc.reverse, s.st.askedR⟩
  | s, acc, f :: fs =>
    if s.st.rejected then ⟨acc.reverse, s.st.askedR⟩
    else let r := stepH H budget s f; goH H budget r.1 (⟨f, r.2⟩ :: acc) fs

theorem recDeclsH_defn {H : Name → Bool} {c : Checker.Translate.FConst} {v : Expr} (h : H c.name = true) : recDeclsH H (.decl (.defn c v)) = [.defn c.name (axInfo c)] := by simp [recDeclsH, h]

theorem recDeclsH_other {H : Name → Bool} {f : Rec} (h : f.hiddenBy H = false) : recDeclsH H f = recDecls f := by
  unfold recDeclsH
  split
  · rename_i c v
    rw [show H c.name = false from h]; rfl
  · rfl

theorem stepH_other {H : Name → Bool} {budget : Nat} {s : StA} {f : Rec} (h : f.hiddenBy H = false) : stepH H budget s f = stepA budget s f := by
  unfold stepH
  split
  · rename_i c v
    rw [show H c.name = false from h]; rfl
  · rfl

/-- The step of a definition that is hidden, written out. -/
theorem stepH_eq {H : Name → Bool} {budget : Nat} {s : StA} {c : Checker.Translate.FConst} {v : Expr} (hc : H c.name = true) :
    stepH H budget s (.decl (.defn c v)) = match (stepA budget s (.decl (.defn c v))).2 with
      | .accepted => (⟨(assume s.st c).1, s.q⟩, match (assume s.st c).2 with
          | some why => .rejected c.name why
          | none => .accepted)
      | .declined why => (⟨{ (assume s.st c).1 with askedR := (stepA budget s (.decl (.defn c v))).1.st.askedR }, s.q⟩, match (assume s.st c).2 with
          | some why' => .rejected c.name why'
          | none => .declined why)
      | _ => stepA budget s (.decl (.defn c v)) := by
  simp only [stepH, hc, ite_true]

/-! ### The same, in place

`stepH` judges a hidden definition as every other, which stores it, value and all, and then stores it again, without its value, in the environment it had before: that keeps two environments, and the table of the constants is copied for each opaque constant.
`stepHFast` asks for the judgement alone (`judgeDefn`) and then stores once, in a state that nothing else holds. -/

/-- Can `c` be stored as an assumption: is its name new and its type in scope? -/
def storable {B : Env} (st : St B) (c : Checker.Translate.FConst) : Bool := (st.env.isFresh c.name).isSome && (st.env.scoped? c.lparams 0 c.type).isSome

theorem hole_outcome {B : Env} (st : St B) (d : Checker.Translate.FDecl) (c : Checker.Translate.FConst) (why : String) (role : Role) (hd) (hr) :
    (Judged.hole st d c why role hd hr).outcome = if storable st c then .declined why else .rejected c.name "the type of a declaration stored as an assumption is not in scope" := by
  unfold Judged.hole storable
  cases st.env.isFresh c.name with
  | none => rfl
  | some _ => cases st.env.scoped? c.lparams 0 c.type <;> rfl

theorem hole_asked {B : Env} (st : St B) (d : Checker.Translate.FDecl) (c : Checker.Translate.FConst) (why : String) (role : Role) (hd) (hr) :
    (Judged.hole st d c why role hd hr).asked = false := by
  unfold Judged.hole
  cases st.env.isFresh c.name with
  | none => rfl
  | some _ => cases st.env.scoped? c.lparams 0 c.type <;> rfl

/-- What `judge` says of a definition, with nothing stored: the outcome; whether its check came to a place where structure eta would have been asked; and whether it can be stored as an assumption. The pool is handed through, as in `judgeWith`. -/
@[noinline] def judgeDefn {B : Env} (st : St B) (budget : Nat) (c : Checker.Translate.FConst) (v : Expr) (pool : SPool) : (Outcome × Bool × Bool) × SPool :=
  let can := storable st c
  let hole := fun (why : String) => if can then Outcome.declined why else .rejected c.name "the type of a declaration stored as an assumption is not in scope"
  let scan := if (st.env.lookup c.name).1.isNone then declinedRecScan st.env budget [c.type, v] else none
  let r : Outcome × Bool := match scan with
    | some why => (hole why, false)
    | none => match runCMAsked budget (checkDefOk st.env c v false) with
      | (.ok _, _) => (.accepted, false)
      | (.error (.reject m), _) => (.rejected c.name m, false)
      | (.error e, asked) => (hole e.msg, asked)
  ((r.1, r.2, can), pool)

theorem hole_defn {B : Env} (st : St B) (c : Checker.Translate.FConst) (v : Expr) (why : String) :
    (Judged.hole st (.defn c v) c why .declined rfl rfl).outcome = (if storable st c then Outcome.declined why else .rejected c.name "the type of a declaration stored as an assumption is not in scope") ∧
      (Judged.hole st (.defn c v) c why .declined rfl rfl).asked = false := ⟨hole_outcome _ _ _ _ _ _ _, hole_asked _ _ _ _ _ _ _⟩

theorem judgeDefn_eq {B : Env} (st : St B) (budget : Nat) (c : Checker.Translate.FConst) (v : Expr) (pool : SPool) :
    judgeDefn st budget c v pool = (((judge st budget (.defn c v)).outcome, (judge st budget (.defn c v)).asked, storable st c), pool) := by
  simp only [judgeDefn, judge]
  cases (if (st.env.lookup c.name).val.isNone = true then declinedRecScan st.env budget [c.type, v] else none) with
  | some why => simp only [(hole_defn st c v why).1, (hole_defn st c v why).2]
  | none =>
    rcases runCMAsked budget (checkDefOk st.env c v false) with ⟨r, asked⟩
    cases r with
    | ok h => rfl
    | error e =>
      have h := (hole_defn st c v e.msg).1
      cases e with
      | reject m => rfl
      | _ => simp only [Judged.withAsked, h]

/-- `stepH` for a definition that is hidden, stored once and in place. (One that is not accepted and not declined ends the run; it goes by `stepH`.) -/
def stepHFast (H : Name → Bool) (budget : Nat) (s : StA) (c : Checker.Translate.FConst) (v : Expr) : StA × Outcome :=
  match s with
  | ⟨st, q⟩ =>
    let itemsR := st.itemsR
    let declsR := st.declsR
    let askedR := st.askedR
    let r := judgeDefn st budget c v st.env.pool
    if r.1.2.2 then
      match r.1.1 with
      | .accepted =>
        let oc := if q && !(toDecls (.defn c v) .accepted).all (auxFreeFast r.2) then Outcome.declined auxWhy else .accepted
        (⟨st.stepOn itemsR declsR askedR rfl rfl (.thm c c.type) (Judged.hole st (.thm c c.type) c storedAxiom .thm rfl rfl), q⟩, oc)
      | .declined why =>
        let askedR' := if r.1.2.1 then c.name :: askedR else askedR
        (⟨{ st.stepOn itemsR declsR askedR rfl rfl (.thm c c.type) (Judged.hole st (.thm c c.type) c storedAxiom .thm rfl rfl) with askedR := askedR' }, q⟩, .declined why)
      | _ => stepH H budget ⟨st, q⟩ (.decl (.defn c v))
    else stepH H budget ⟨st, q⟩ (.decl (.defn c v))

theorem hole_thm {B : Env} (st : St B) (c : Checker.Translate.FConst) :
    (Judged.hole st (.thm c c.type) c storedAxiom .thm rfl rfl).outcome = (if storable st c then Outcome.declined storedAxiom else .rejected c.name "the type of a declaration stored as an assumption is not in scope") ∧
      (Judged.hole st (.thm c c.type) c storedAxiom .thm rfl rfl).asked = false := ⟨hole_outcome _ _ _ _ _ _ _, hole_asked _ _ _ _ _ _ _⟩

theorem assume_storable {B : Env} {st : St B} {c : Checker.Translate.FConst} (h : storable st c = true) : (assume st c).2 = none := by
  simp only [assume, (hole_thm st c).1, h, ite_true, Outcome.isRejected, Bool.false_eq_true, ite_false]

theorem assume_asked {B : Env} {st : St B} {c : Checker.Translate.FConst} : (assume st c).1.askedR = st.askedR := by
  simp only [assume, St.step, (hole_thm st c).2, Bool.false_eq_true, ite_false]

/-- An accepted definition is not among those a second look asks for. -/
theorem judge_defn_asked {B : Env} {st : St B} {budget : Nat} {c : Checker.Translate.FConst} {v : Expr} (h : (judge st budget (.defn c v)).outcome = .accepted) : (judge st budget (.defn c v)).asked = false := by
  revert h
  simp only [judge]
  cases (if (st.env.lookup c.name).val.isNone = true then declinedRecScan st.env budget [c.type, v] else none) with
  | some why => exact fun _ => (hole_defn st c v why).2
  | none =>
    rcases runCMAsked budget (checkDefOk st.env c v false) with ⟨r, asked⟩
    cases r with
    | ok h => exact fun _ => rfl
    | error e =>
      have h := (hole_defn st c v e.msg).1
      cases e with
      | reject m => exact fun h => by cases h
      | _ => simp only [Judged.withAsked, h]; split <;> exact fun h => by cases h

/-- A state whose list of names asked for is replaced by its own. -/
theorem St.askedR_self {B : Env} (st : St B) {l : List Name} (h : st.askedR = l) : { st with askedR := l } = st := by subst h; rfl

theorem stepHFast_eq {H : Name → Bool} {budget : Nat} {s : StA} {c : Checker.Translate.FConst} {v : Expr} (hc : H c.name = true) :
    stepHFast H budget s c v = stepH H budget s (.decl (.defn c v)) := by
  obtain ⟨st, q⟩ := s
  simp only [stepHFast, judgeDefn_eq]
  cases hs : storable st c with
  | false => rfl
  | true =>
    simp only [ite_true]
    have ha := assume_storable hs
    split
    · rename_i ho
      simp only [stepH_eq hc, stepA, ho]
      cases (q && !(toDecls (.defn c v) .accepted).all (auxFreeFast st.env.pool)) with
      | false => simp only [Bool.false_eq_true, ite_false, ha]; rfl
      | true =>
        simp only [ite_true, ha, St.step, judge_defn_asked ho, Bool.false_eq_true, ite_false]
        rw [St.askedR_self _ assume_asked]; rfl
    · rename_i why ho
      simp only [stepH_eq hc, stepA, ho, ha]
      rfl
    · rfl

/-- `goH`, as `goAFast` is `goA`: nothing else holds the state when the environment's table takes a new constant, one that `H` names (`stepHFast`) or another. (An axiom and the quotient constants go by `stepA`: they are few.) -/
def goHFast (H : Name → Bool) (budget : Nat) : StA → List RecItem → List Rec → RunA
  | s, acc, [] => ⟨acc.reverse, s.st.askedR⟩
  | s, acc, .decl d :: fs =>
    if s.st.rejected then ⟨acc.reverse, s.st.askedR⟩
    else if (Rec.decl d).hiddenBy H then
      match d with
      | .defn c v => let r := stepHFast H budget s c v; goHFast H budget r.1 (⟨.decl (.defn c v), r.2⟩ :: acc) fs
      | d => let r := stepH H budget s (.decl d); goHFast H budget r.1 (⟨.decl d, r.2⟩ :: acc) fs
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
        goHFast H budget ⟨st.stepOn itemsR declsR askedR rfl rfl d j, q⟩ (⟨.decl d, oc⟩ :: acc) fs
  | s, acc, .ax c :: fs =>
    if s.st.rejected then ⟨acc.reverse, s.st.askedR⟩
    else let r := stepA budget s (.ax c); goHFast H budget r.1 (⟨.ax c, r.2⟩ :: acc) fs
  | s, acc, .quot cs :: fs =>
    if s.st.rejected then ⟨acc.reverse, s.st.askedR⟩
    else let r := stepA budget s (.quot cs); goHFast H budget r.1 (⟨.quot cs, r.2⟩ :: acc) fs

/-- The compiled program runs the second for the first. -/
@[csimp] theorem goH_eq : @goH = @goHFast := by
  funext H budget s acc fs
  induction fs generalizing s acc with
  | nil => rfl
  | cons f fs ih =>
    cases f with
    | decl d =>
      unfold goH goHFast
      split
      · rfl
      · split
        · rename_i h
          cases d with
          | defn c v =>
            simp only [stepHFast_eq (show H c.name = true from h)]
            exact ih _ _
          | _ => exact ih _ _
        · rename_i h
          rw [stepH_other (by simpa using h)]
          exact ih _ _
    | _ =>
      unfold goH goHFast
      split
      · rfl
      · exact ih _ _

/-- The run over a file with opaque constants. -/
def runH (H : Name → Bool) (fs : List Rec) (budget : Nat) : RunA := goH H budget ⟨St.empty, false⟩ [] fs

/-- **The check of a file with opaque constants.** The answer is yes at a bound when every record was accepted, those that `H` names stored without their values, and the file's universe levels, the values' among them, stay below that bound. -/
def checkFileH (H : Name → Bool) (bounds : List Nat) (fs : List Rec) (budget : Nat) (levelBudget : Nat := defaultLevelBudget) : FileCheckA :=
  let r := runH H fs budget
  { run := r
    bound? := if allAcceptedA fs.length r then firstBound bounds (fileDeclsA fs) levelBudget else none
    given := givenNames fs }

/-- An accepted definition that is hidden: the core accepted it, and what is stored is what an axiom of its name and type stores. -/
theorem stepH_hidden {H : Name → Bool} {budget : Nat} {s : StA} {c : Checker.Translate.FConst} {v : Expr} (hc : H c.name = true) (h : (stepH H budget s (.decl (.defn c v))).2 = .accepted) :
    (stepA budget s (.decl (.defn c v))).2 = .accepted ∧ (assume s.st c).2 = none ∧ stepH H budget s (.decl (.defn c v)) = (⟨(assume s.st c).1, s.q⟩, .accepted) := by
  have h0 := stepH_eq (budget := budget) (s := s) (v := v) hc
  rw [h0] at h ⊢
  cases h1 : (stepA budget s (.decl (.defn c v))).2 with
  | accepted =>
    simp only [h1] at h ⊢
    cases h2 : (assume s.st c).2 with
    | some why => simp only [h2] at h; cases h
    | none => exact ⟨trivial, rfl, rfl⟩
  | declined why =>
    simp only [h1] at h
    cases h2 : (assume s.st c).2 with
    | some why => simp only [h2] at h; cases h
    | none => simp only [h2] at h; cases h
  | _ => simp only [h1] at h; cases h

/-- A declined one: the state is that after an assumption, but for the names kept for a second look. -/
theorem stepH_declined {H : Name → Bool} {budget : Nat} {s : StA} {c : Checker.Translate.FConst} {v : Expr} {w : String} (hc : H c.name = true) (h : (stepH H budget s (.decl (.defn c v))).2 = .declined w) :
    ∃ asked, (stepH H budget s (.decl (.defn c v))).1 = ⟨{ (assume s.st c).1 with askedR := asked }, s.q⟩ ∧ (assume s.st c).2 = none := by
  have h0 := stepH_eq (budget := budget) (s := s) (v := v) hc
  rw [h0] at h ⊢
  cases h1 : (stepA budget s (.decl (.defn c v))).2 with
  | accepted =>
    simp only [h1] at h
    cases h2 : (assume s.st c).2 with
    | some why => simp only [h2] at h; cases h
    | none => simp only [h2] at h; cases h
  | declined why =>
    simp only [h1] at h ⊢
    cases h2 : (assume s.st c).2 with
    | some why => simp only [h2] at h; cases h
    | none => exact ⟨_, rfl, rfl⟩
  | _ => simp only [h1] at h; cases h

/-- One step: an accepted record is `RecOk`, and the core's environment afterwards is the one with what it stores, hidden values left out. -/
theorem stepH_ok {H : Name → Bool} {budget : Nat} {s : StA} {f : Rec} (h : (stepH H budget s f).2 = .accepted) :
    RecOk s.q s.st.env.env f ∧ (stepH H budget s f).1.st.env.env = applyAll (recDeclsH H f) s.st.env.env ∧ (stepH H budget s f).1.q = (s.q || f.isQuot) := by
  cases hf : f.hiddenBy H with
  | false =>
    rw [stepH_other hf] at h ⊢
    rw [recDeclsH_other hf]
    exact stepA_ok h
  | true =>
    cases f with
    | ax c => cases hf
    | quot cs => cases hf
    | decl d =>
      cases d with
      | thm c v => cases hf
      | induct ts cs rs => cases hf
      | defn c v =>
        have hc : H c.name = true := hf
        rw [recDeclsH_defn hc]
        obtain ⟨h1, h2, h3⟩ := stepH_hidden hc h
        rw [h3]
        exact ⟨(stepA_ok h1).1, assume_env h2, by simp [Rec.isQuot]⟩

theorem goH_ok {H : Name → Bool} {budget : Nat} : ∀ (fs : List Rec) (s : StA) (acc : List RecItem),
    (goH H budget s acc fs).items.length = acc.length + fs.length → (∀ it ∈ (goH H budget s acc fs).items, it.outcome = .accepted) →
      FileOkH H s.q s.st.env.env fs
  | [], _, _, _, _ => .nil
  | f :: fs, s, acc, hl, h => by
    have hmem : ∀ (fs : List Rec) (s : StA) (acc : List RecItem), ∀ it ∈ acc, it ∈ (goH H budget s acc fs).items := by
      intro fs
      induction fs with
      | nil => intro s acc it hit; simpa [goH] using hit
      | cons f fs ih =>
        intro s acc it hit
        simp only [goH]
        split
        · simpa using hit
        · exact ih _ _ it (List.mem_cons_of_mem _ hit)
    simp only [goH] at hl h
    split at hl
    · simp at hl
    · rename_i hr
      simp only [hr] at h
      obtain ⟨h1, h2, h3⟩ := stepH_ok (h ⟨f, (stepH H budget s f).2⟩ (hmem _ _ _ _ List.mem_cons_self))
      refine .cons h1 ?_
      rw [← h2, ← h3]
      exact goH_ok fs _ _ (by simpa [Nat.add_assoc, Nat.add_comm 1] using hl) h

/-- **What a yes is**: the bound is one of those asked for; every record is accepted where it stands, the values of the definitions that `H` names hidden from what follows; and the level census passes at that bound, the values included. -/
theorem checkFileH_yes {H : Name → Bool} {bounds : List Nat} {fs : List Rec} {budget levelBudget N : Nat} (h : (checkFileH H bounds fs budget levelBudget).bound? = some N) :
    N ∈ bounds ∧ FileOkH H false Env.empty fs ∧ ∃ A, BoundedFragment.levelCensus N A (fileDeclsA fs) = true ∧ coversZero A (fileDeclsA fs) = true := by
  simp only [checkFileH] at h
  split at h
  · rename_i hacc
    simp only [allAcceptedA, Bool.and_eq_true, decide_eq_true_eq] at hacc
    unfold firstBound at h
    have h1 := List.find?_some h
    simp only [levelsBelow, Bool.and_eq_true] at h1
    refine ⟨List.mem_of_find?_eq_some h, ?_, _, h1.1, h1.2⟩
    refine goH_ok (budget := budget) fs ⟨St.empty, false⟩ [] (by simpa [runH] using hacc.1) fun it hit => ?_
    have h2 := List.all_eq_true.1 hacc.2 it hit
    revert h2
    cases it.outcome <;> simp
  · simp at h

end ProvedCore
