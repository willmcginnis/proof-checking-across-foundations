/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.15.0 (2026-12-24). New: a second look at a file that con-leche's rules alone do not settle, with structure eta.
-/
import ProvedCore.AxiomFile

/-!
# A file checked with structure eta

`checkFile` and `checkFileA` check a file by con-leche's rules, and nothing here changes them or their answers. When their answer is no, and all that stands against a yes is definitions and theorems that were declined, `etaRun` looks at the file
once more:

* a record that was accepted, in the environment it has now, is not checked again: what the first run found of it is used (`Known`);
* a declined definition or theorem is checked with the switch on (`checkDefOkSw`): by con-leche's rules and structure eta. If it is accepted, its name is kept for the report. The first one that is not accepted ends the run: the answer stays no;
* a theorem is stored as its statement whether it was accepted or not, so what comes after it had the right environment in the first run. A definition that was declined was stored without its value: after one that is accepted now, every record is checked again,
  first by con-leche's rules and then, if it is a definition or a theorem and is declined, with the switch on.

The reason a definition or a theorem was declined for is not a guide to whether the rule may help (it can be the budget, or that of an outer step). So the core notes, with the switch off, that it reached a place where the rule would have been asked, and the
run keeps the names of the declined ones for which it did (`St.askedR`). A declined definition or theorem that is not among them would be declined again in the same environment, and there is no second look then (`mayPass`). After a declined definition the environment
is another one: what follows it is checked again, and any of it may pass that was not rejected, an inductive type included.

What a yes then is, is `FileOkE`: `FileOk` with `BoundedFragment.Eta.DeclOk` for con-leche's `Decl.Ok`. An inductive type is always checked by con-leche's own rules.
-/

namespace ProvedCore

open Fragment hiding Infer Red DefEq DefEqLams DefEqIn
open BoundedFragment (Given quotBlock auxFree)

/-! ## What it finds -/

/-- `RecOk` with structure eta: an accepted record in the environment `E` of the ones before it; `q`: are the quotient constants among them? -/
def RecOkE (q : Bool) (E : Env) : Rec → Prop
  | .decl d => (∀ o : LevelOracle, ∀ x ∈ toDecls d .accepted, @BoundedFragment.Eta.DeclOk o E x) ∧ Faithful d .accepted ∧ AnnOk E d .accepted ∧
      (q = true → ∀ x ∈ toDecls d .accepted, auxFree x = true)
  | .ax c => Given q E [.defn c.name (axInfo c)]
  | .quot cs => cs = leansQuot ∧ Given q E quotBlock

/-- `FileOk` with structure eta. -/
inductive FileOkE : Bool → Env → List Rec → Prop
  | nil {q : Bool} {E : Env} : FileOkE q E []
  | cons {q : Bool} {E : Env} {f : Rec} {fs : List Rec} : RecOkE q E f → FileOkE (q || f.isQuot) (applyAll (recDecls f) E) fs → FileOkE q E (f :: fs)

/-- What con-leche's rules accept is accepted. -/
theorem RecOkE.of {q : Bool} {E : Env} {f : Rec} (h : RecOk q E f) : RecOkE q E f := by
  cases f with
  | decl d =>
    refine ⟨fun o x hx => ?_, h.2⟩
    have h1 := h.1 o
    rcases toDecls_accepted_shape d with h2 | ⟨y, h2, -⟩
    · rw [h2] at hx; cases hx
    · rw [h2] at hx h1
      obtain rfl := List.mem_singleton.1 hx
      cases h1 with
      | cons h1 _ => exact @BoundedFragment.Eta.DeclOk.of_fragment o _ _ h1
  | ax c => exact h
  | quot cs => exact h

theorem applyAll_app : ∀ (xs ys : List Decl) (E : Env), applyAll (xs ++ ys) E = applyAll ys (applyAll xs E)
  | [], _, _ => rfl
  | x :: xs, ys, E => applyAll_app xs ys (x.apply E)

/-- One record more, at the end. -/
theorem FileOkE.snoc : ∀ {fs : List Rec} {q : Bool} {E : Env} {f : Rec}, FileOkE q E fs → RecOkE (q || hasQuot fs) (applyAll (fileDeclsA fs) E) f → FileOkE q E (fs ++ [f])
  | [], q, E, f, _, h => .cons (by simpa [hasQuot, fileDeclsA, applyAll] using h) .nil
  | g :: fs, q, E, f, .cons h1 h2, h => by
    refine .cons h1 (h2.snoc ?_)
    simpa [hasQuot, fileDeclsA, applyAll_app, Bool.or_assoc] using h

/-! ## What the first run found -/

/-- What the first run stored for a record. (Said of a record that is a declaration, or accepted.) -/
def itemDeclsA (it : RecItem) : List Decl :=
  match it.src with
  | .decl d => toDecls d it.outcome
  | f => recDecls f

/-- **May a second look help?** `asked`: did the check of a declined definition or theorem come to a place where the rule would have been asked? The records are gone through up to the first definition that was declined. Up to there the environment is the same
in both runs, so each declined one has to be one that asked: another one would be declined again, and an inductive type is checked without the rule. After it everything is checked again, and any record may pass but a rejected one. -/
def mayPass (asked : Name → Bool) : List RecItem → Bool
  | [] => true
  | it :: its => match it.outcome, it.src with
    | .accepted, _ => mayPass asked its
    | .declined _, .decl (.thm c _) => asked c.name && mayPass asked its
    | .declined _, .decl (.defn c _) => asked c.name && its.all (!·.outcome.isRejected)
    | _, _ => false

/-- Is the environment after the record the one a run has that accepts it? For an accepted record, and for a declined theorem, which is stored as its statement either way. -/
def steady (it : RecItem) : Bool :=
  match it.outcome, it.src with
  | .accepted, _ => true
  | .declined _, .decl (.thm _ _) => true
  | _, _ => false

/-- **What a run by con-leche's rules says of its accepted records**: as long as all before it is `steady`, each passes, in the environment that the run stored before it. -/
def Known (items : List RecItem) : Prop :=
  ∀ pre it post, items = pre ++ it :: post → (∀ x ∈ pre, steady x = true) → it.outcome = .accepted →
    RecOk (hasQuot (pre.map (·.src))) (applyAll (pre.flatMap itemDeclsA) Env.empty) it.src

/-- The records of a run over declarations alone. -/
def itemsOfRun (st : St) : List RecItem := st.items.map fun it => ⟨.decl it.src, it.outcome⟩

theorem hasQuot_srcs (l : List Item) : hasQuot ((l.map fun it => (⟨.decl it.src, it.outcome⟩ : RecItem)).map (·.src)) = false := by
  simp [hasQuot, Rec.isQuot]

theorem known_run (st : St) : Known (itemsOfRun st) := by
  intro pre it post h _ hacc
  obtain ⟨pre', rest, h1, rfl, h2⟩ := List.map_eq_append_iff.1 h
  obtain ⟨it', post', rfl, rfl, -⟩ := List.map_eq_cons_iff.1 h2
  have henv : applyAll ((pre'.map fun it => (⟨.decl it.src, it.outcome⟩ : RecItem)).flatMap itemDeclsA) Env.empty = applyAll (pre'.flatMap itemDecls) Env.empty := by
    rw [List.flatMap_map]; rfl
  rw [henv, hasQuot_srcs]
  have hf := st.hfaith it' (by rw [h1]; simp)
  have ha := st.hann pre' it' post' h1
  have hacc : it'.outcome = .accepted := hacc
  rw [hacc] at hf ha
  refine ⟨fun o => ?_, hf, ha, fun h => by cases h⟩
  have hc := st.hok o
  rw [st.hdecls, h1, List.flatMap_append, List.flatMap_cons] at hc
  have hi : itemDecls it' = toDecls it'.src .accepted := by unfold itemDecls; rw [hacc]
  rcases toDecls_accepted_shape it'.src with h2 | ⟨x, h2, h3⟩
  · rw [h2]; exact .nil
  · rw [hi, h2] at hc
    have h4 := @ChecksH.mid o _ _ _ _ hc
    rw [h2]
    refine .cons ?_ .nil
    cases x with
    | defn _ _ => exact h4
    | thm _ _ _ => exact h4
    | ind _ => exact h4
    | hole c ps T => exact absurd rfl (h3 c ps T)

/-- A theorem is stored as its statement, accepted or declined. -/
theorem itemDeclsA_thm {it : RecItem} {c : Checker.Translate.FConst} {v : Expr} {w : String} (hs : it.src = .decl (.thm c v)) (ho : it.outcome = .declined w) (E : Env) :
    applyAll (itemDeclsA it) E = applyAll (recDecls it.src) E := by
  unfold itemDeclsA
  rw [hs, ho]
  rfl

/-- What a step of `goA` stores, for a record that is `steady`. -/
theorem stepA_env {budget : Nat} {s : StA} {f : Rec} (h : steady ⟨f, (stepA budget s f).2⟩ = true) :
    (stepA budget s f).1.st.env.env = applyAll (itemDeclsA ⟨f, (stepA budget s f).2⟩) s.st.env.env ∧ (stepA budget s f).1.q = (s.q || f.isQuot) := by
  by_cases hacc : (stepA budget s f).2 = .accepted
  · have h1 := (stepA_ok hacc).2
    rw [hacc]
    refine ⟨h1.1.trans ?_, h1.2⟩
    cases f <;> rfl
  · obtain ⟨st, q⟩ := s
    cases f with
    | ax c => simp only [steady] at h; split at h <;> simp_all
    | quot cs => simp only [steady] at h; split at h <;> simp_all
    | decl d =>
      refine ⟨?_, by simp [stepA, Rec.isQuot]⟩
      cases d with
      | defn c v => simp only [steady] at h; split at h <;> simp_all
      | induct ts cs rs => simp only [steady] at h; split at h <;> simp_all
      | thm c v =>
        have ho : ∃ w, (stepA budget ⟨st, q⟩ (.decl (.thm c v))).2 = .declined w := by
          simp only [steady] at h
          split at h
          · rename_i h1; exact absurd h1 hacc
          · rename_i w _ _ h1 _; exact ⟨w, h1⟩
          · cases h
        obtain ⟨w, ho⟩ := ho
        rw [itemDeclsA_thm rfl ho]
        show (judge st budget (.thm c v)).env.env = applyAll (recDecls (.decl (.thm c v))) st.env.env
        rw [(judge st budget (.thm c v)).henv, applyAll_app, ← st.henv]
        simp only [stepA] at ho
        cases hj : (judge st budget (.thm c v)).outcome with
        | accepted => rfl
        | declined _ => rfl
        | assumed _ => rw [hj] at ho; cases ho
        | rejected _ _ => rw [hj] at ho; cases ho

theorem known_goA {budget : Nat} : ∀ (fs : List Rec) (s : StA) (acc : List RecItem), Known acc.reverse →
    ((∀ it ∈ acc, steady it = true) → s.st.env.env = applyAll (acc.reverse.flatMap itemDeclsA) Env.empty ∧ s.q = hasQuot (acc.reverse.map (·.src))) → Known (goA budget s acc fs).items
  | [], _, _, hk, _ => hk
  | f :: fs, s, acc, hk, he => by
    simp only [goA]
    split
    · exact hk
    · refine known_goA fs _ _ ?_ ?_
      · intro pre it post h hs hacc
        rw [List.reverse_cons] at h
        rcases split_snoc_eq h with ⟨rfl, rfl⟩ | ⟨post', h3⟩
        · have h1 := he fun it hit => hs it (List.mem_reverse.2 hit)
          rw [← h1.1, ← h1.2]
          exact (stepA_ok hacc).1
        · exact hk pre it post' h3 hs hacc
      · intro hs
        have h1 := he fun it hit => hs it (List.mem_cons_of_mem _ hit)
        have h2 := stepA_env (hs _ List.mem_cons_self)
        refine ⟨?_, ?_⟩
        · rw [h2.1, h1.1, List.reverse_cons, List.flatMap_append, applyAll_app]; simp
        · rw [h2.2, h1.2]; simp [hasQuot]

theorem known_runA {fs : List Rec} {budget : Nat} : Known (runA fs budget).items :=
  known_goA fs _ _ (fun pre _ _ h => by cases pre <;> simp at h) fun _ => ⟨rfl, rfl⟩

/-! ## The second run -/

/-- An accepted record stored, without a check. -/
def PEnv.store (E : PEnv) : Rec → PEnv
  | .decl (.defn c v) => E.add c.name ⟨c.lparams, c.type, .defn v⟩ .defn
  | .decl (.thm c _) => E.add c.name ⟨c.lparams, c.type, .assumed⟩ .thm
  | .decl (.induct types ctors recs) => match specOfE types ctors recs with
    | .ok S => E.installInd S
    | .error _ => E
  | .ax c => E.add c.name (axInfo c) .thm
  | .quot _ => E.addQuot

theorem PEnv.store_env (E : PEnv) (f : Rec) : (E.store f).env = applyAll (recDecls f) E.env := by
  cases f with
  | ax c => rfl
  | quot cs => exact E.addQuot_env
  | decl d =>
    cases d with
    | defn c v => rfl
    | thm c v => rfl
    | induct types ctors recs =>
      cases hS : specOfE types ctors recs with
      | ok S =>
        simp only [PEnv.store, recDecls, toDecls, hS]
        exact PEnv.installInd_env _ _ (specOfE_nest hS)
      | error e => simp only [PEnv.store, recDecls, toDecls, hS]; rfl

/-- A definition or a theorem with the switch on, in the environment `E`: accepted, or why not; and the work budget it leaves. -/
def tryWithEta (budget : Nat) (q : Bool) (E : PEnv) (d : Checker.Translate.FDecl) : Except String (PLift (RecOkE q E.env (.decl d))) × Nat :=
  if haux : (q && !(toDecls d .accepted).all (auxFreeFast E.pool)) = true then (.error auxWhy, budget) else
  have ha : q = true → ∀ x ∈ toDecls d .accepted, auxFree x = true := fun hq x hx => by
    simp only [hq, Bool.true_and, Bool.not_eq_true', Bool.not_eq_false] at haux
    exact auxFreeFast_sound (List.all_eq_true.1 haux x hx)
  match d, ha with
  | .defn c v, ha =>
    match @runCMLeft Switch.withEta E.env _ budget (@checkDefOkSw Switch.withEta E c v false) (Squash.mk {}) with
    | (.ok ⟨h⟩, left) => (.ok ⟨⟨fun o x hx => by
        obtain rfl := List.mem_singleton.1 hx
        exact @Sw.DefOk.to_eta Switch.withEta o _ _ _ (h.1 o), trivial, h.2.2, ha⟩⟩, left)
    | (.error e, left) => (.error e.msg, left)
  | .thm c v, ha =>
    match @runCMLeft Switch.withEta E.env _ budget (@checkDefOkSw Switch.withEta E c v true) (Squash.mk {}) with
    | (.ok ⟨h⟩, left) => (.ok ⟨⟨fun o x hx => by
        obtain rfl := List.mem_singleton.1 hx
        exact ⟨rfl, @Sw.DefOk.to_eta Switch.withEta o _ _ _ (h.1 o), @Sw.PropSort.to_eta Switch.withEta o _ _ (h.2.1 rfl o)⟩, trivial, h.2.2, ha⟩⟩, left)
    | (.error e, left) => (.error e.msg, left)
  | .induct _ _ _, _ => (.error "an inductive type is checked without structure eta", budget)

/-- What the second run has cost: the steps of work spent on definitions and theorems with the switch on, how many they were, and how many records were checked again by con-leche's rules. For the report. -/
structure EtaCost where
  steps : Nat := 0
  tried : Nat := 0
  again : Nat := 0

/-- One record more checked again, whatever came of it. -/
def EtaCost.oneAgain (c : EtaCost) : EtaCost := { c with again := c.again + 1 }

/-- Why the second run stopped: at which record, and what it had cost by then. -/
structure EtaStop where
  who : Name
  why : String
  cost : EtaCost

/-- The state of the second run after the records `preR` (last first) of the first. -/
structure EtaSt (preR : List RecItem) where
  env : PEnv
  /-- Are the quotient constants stored? -/
  q : Bool
  /-- Is the environment the one the first run had here? -/
  same : Bool
  /-- The names of the definitions and theorems accepted with the switch on alone, last first. -/
  needed : List Name
  cost : EtaCost
  hq : q = hasQuot (preR.reverse.map (·.src))
  henv : env.env = applyAll (fileDeclsA (preR.reverse.map (·.src))) Env.empty
  hsame : same = true → (∀ x ∈ preR, steady x = true) ∧ env.env = applyAll (preR.reverse.flatMap itemDeclsA) Env.empty
  hok : FileOkE false Env.empty (preR.reverse.map (·.src))

def EtaSt.empty : EtaSt [] where
  env := PEnv.empty
  q := false
  same := true
  needed := []
  cost := {}
  hq := rfl
  henv := rfl
  hsame := fun _ => ⟨fun _ h => (List.not_mem_nil h).elim, rfl⟩
  hok := .nil

/-- One record more, accepted. -/
def EtaSt.snoc {preR : List RecItem} (st : EtaSt preR) (it : RecItem) (E : PEnv) (same : Bool) (needed : List Name) (cost : EtaCost) (h : RecOkE st.q st.env.env it.src)
    (hE : E.env = applyAll (recDecls it.src) st.env.env) (hs : same = true → st.same = true ∧ steady it = true ∧ applyAll (itemDeclsA it) st.env.env = applyAll (recDecls it.src) st.env.env) :
    EtaSt (it :: preR) where
  env := E
  q := st.q || it.src.isQuot
  same := same
  needed := needed
  cost := cost
  hq := by rw [st.hq]; simp [hasQuot]
  henv := by rw [hE, st.henv, List.reverse_cons, List.map_append, fileDeclsA, fileDeclsA, List.flatMap_append, applyAll_app]; simp
  hsame := fun h => by
    obtain ⟨h1, h2, h3⟩ := hs h
    refine ⟨fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ h2) ((st.hsame h1).1 x), ?_⟩
    rw [hE, ← h3, (st.hsame h1).2, List.reverse_cons, List.flatMap_append, applyAll_app]; simp
  hok := by
    rw [List.reverse_cons, List.map_append]
    refine st.hok.snoc ?_
    rw [Bool.false_or, ← st.hq, ← st.henv]
    exact h

/-- `EtaSt.snoc`, what it reads of the state given beside it: so the state is held by nobody while the next environment is made, and its table can take the new constant in place (that it does is up to Lean's compiler). -/
@[inline] def EtaSt.snocOn {preR : List RecItem} (st : EtaSt preR) (q : Bool) (hq : q = st.q) (it : RecItem) (E : PEnv) (same : Bool) (needed : List Name) (cost : EtaCost) (h : RecOkE st.q st.env.env it.src)
    (hE : E.env = applyAll (recDecls it.src) st.env.env) (hs : same = true → st.same = true ∧ steady it = true ∧ applyAll (itemDeclsA it) st.env.env = applyAll (recDecls it.src) st.env.env) :
    EtaSt (it :: preR) where
  env := E
  q := q || it.src.isQuot
  same := same
  needed := needed
  cost := cost
  hq := by subst hq; exact (st.snoc it E same needed cost h hE hs).hq
  henv := (st.snoc it E same needed cost h hE hs).henv
  hsame := (st.snoc it E same needed cost h hE hs).hsame
  hok := (st.snoc it E same needed cost h hE hs).hok

theorem itemDeclsA_accepted {it : RecItem} (h : it.outcome = .accepted) : itemDeclsA it = recDecls it.src := by
  unfold itemDeclsA
  split
  · rename_i d hd
    rw [h, hd]; rfl
  · rfl

def declOf : Checker.Translate.FDecl → Name
  | .defn c _ => c.name
  | .thm c _ => c.name
  | .induct ts _ _ => (ts.head?.map (·.c.name)).getD ""

/-- A definition or a theorem tried with the switch on. -/
def EtaSt.try (budget : Nat) {preR : List RecItem} (st : EtaSt preR) (it : RecItem) (again : Nat) : Except EtaStop (EtaSt (it :: preR)) :=
  match hs : it.src with
  | .decl d => match tryWithEta budget st.q st.env d with
    | (.error why, left) => .error ⟨declOf d, why, ⟨st.cost.steps + (budget - left), st.cost.tried + 1, st.cost.again + again⟩⟩
    | (.ok ⟨h⟩, left) =>
      let keep : {b : Bool // b = true → st.same = true ∧ steady it = true ∧ applyAll (itemDeclsA it) st.env.env = applyAll (recDecls it.src) st.env.env} :=
        match d, hs, ho : it.outcome with
        | .thm _ _, hs, .declined _ => ⟨st.same, fun h => ⟨h, by simp only [steady, hs, ho], itemDeclsA_thm hs ho _⟩⟩
        | _, _, _ => ⟨false, fun h => by cases h⟩
      .ok (st.snoc it (st.env.store it.src) keep.1 (declOf d :: st.needed) ⟨st.cost.steps + (budget - left), st.cost.tried + 1, st.cost.again + again⟩ (by rw [hs]; exact h) (st.env.store_env _) keep.2)
  | _ => .error ⟨"", "", st.cost⟩

/-- **One record in the second run.** -/
def EtaSt.step (budget : Nat) {preR : List RecItem} (st : EtaSt preR) (it : RecItem)
    (hk : (∀ x ∈ preR.reverse, steady x = true) → it.outcome = .accepted → RecOk (hasQuot (preR.reverse.map (·.src))) (applyAll (preR.reverse.flatMap itemDeclsA) Env.empty) it.src) :
    Except EtaStop (EtaSt (it :: preR)) :=
  if hsame : st.same = true then
    match ho : it.outcome with
    | .accepted =>
      let q := st.q
      let needed := st.needed
      let cost := st.cost
      .ok (st.snocOn q rfl it (st.env.store it.src) true needed cost (.of (by rw [st.hq, (st.hsame hsame).2]; exact hk (fun x hx => (st.hsame hsame).1 x (List.mem_reverse.1 hx)) ho)) (st.env.store_env _)
        fun _ => ⟨hsame, by simp only [steady, ho], by rw [itemDeclsA_accepted ho]⟩)
    | _ => st.try budget it 0
  else
    match h : stepA budget ⟨St.start st.env, st.q⟩ it.src with
    | (s, .accepted) =>
      have h1 := stepA_ok (budget := budget) (s := ⟨St.start st.env, st.q⟩) (f := it.src) (by rw [h])
      .ok (st.snoc it s.st.env false st.needed st.cost.oneAgain (.of h1.1) (by have h2 := h1.2.1; rw [h] at h2; exact h2) fun h => by cases h)
    | (_, .declined why) => match it.src with
      | .decl _ => st.try budget it 1
      | .ax c => .error ⟨c.name, why, st.cost.oneAgain⟩
      | .quot cs => .error ⟨(cs.head?.map (·.name)).getD "", why, st.cost.oneAgain⟩
    | (_, .assumed why) => .error ⟨match it.src with | .decl d => declOf d | _ => "", why, st.cost.oneAgain⟩
    | (_, .rejected who why) => .error ⟨who, why, st.cost.oneAgain⟩

def etaGo (budget : Nat) (items : List RecItem) (hk : Known items) : (preR rest : List RecItem) → preR.reverse ++ rest = items → EtaSt preR →
    Except EtaStop {_ns : List Name × EtaCost // FileOkE false Env.empty (items.map (·.src))}
  | preR, [], h, st => .ok ⟨(st.needed.reverse, st.cost), by rw [← h, List.append_nil]; exact st.hok⟩
  | preR, it :: rest, h, st => match st.step budget it (hk preR.reverse it rest h.symm) with
    | .error e => .error e
    | .ok st => etaGo budget items hk (it :: preR) rest (by rw [← h]; simp) st

/-- **The second run**: the names of the definitions and theorems that need structure eta, with the finding that the file passes with it; or the first record that does not pass, and why. -/
def etaRun (budget : Nat) (items : List RecItem) (hk : Known items) : Except EtaStop {_ns : List Name × EtaCost // FileOkE false Env.empty (items.map (·.src))} :=
  etaGo budget items hk [] items rfl EtaSt.empty

/-! ## The records of the first run are the file's -/

theorem goA_srcs {budget : Nat} : ∀ (fs : List Rec) (s : StA) (acc : List RecItem),
    ∃ n, (goA budget s acc fs).items.map (·.src) = acc.reverse.map (·.src) ++ fs.take n
  | [], _, _ => ⟨0, by simp [goA]⟩
  | f :: fs, s, acc => by
    simp only [goA]
    split
    · exact ⟨0, by simp⟩
    · obtain ⟨n, h⟩ := goA_srcs fs (stepA budget s f).1 (⟨f, (stepA budget s f).2⟩ :: acc)
      exact ⟨n + 1, by rw [h]; simp⟩

theorem runA_srcs {fs : List Rec} {budget : Nat} (h : (runA fs budget).items.length = fs.length) : (runA fs budget).items.map (·.src) = fs := by
  obtain ⟨n, h1⟩ := goA_srcs (budget := budget) fs ⟨St.empty, false⟩ []
  have h2 : (runA fs budget).items.map (·.src) = fs.take n := by simpa [runA] using h1
  have h3 := congrArg List.length h2
  rw [List.length_map, h, List.length_take] at h3
  rw [h2, List.take_of_length_le (by omega)]

theorem run_srcs {ds : List Checker.Translate.FDecl} {budget : Nat} (h : (run ds budget).items.length = ds.length) :
    (itemsOfRun (run ds budget)).map (·.src) = ds.map .decl := by
  obtain ⟨pre, rest, h1, h2, -⟩ := go_items budget St.empty ds
  have h2 : (run ds budget).items.map Item.src = pre := by simpa [run, St.empty, St.start, St.items] using h2
  have h3 := congrArg List.length h2
  rw [List.length_map, h, h1, List.length_append] at h3
  have h4 : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [h4, List.append_nil] at h1
  have h5 : (itemsOfRun (run ds budget)).map (·.src) = ((run ds budget).items.map Item.src).map .decl := by
    rw [itemsOfRun, List.map_map, List.map_map]; rfl
  rw [h5, h2, h1]

end ProvedCore
