/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.2.0 (2026-11-29). Adapted from the small checker's
`checker/Checker/Check.lean` at commit a87db5ac1 (`checkDefOk`, `runDecls`).
-/
import Checker.Translate
import Fragment.Modular
import ProvedCore.Typing

/-!
# Checking declarations, and the run's judgement

A definition is checked by the fragment's `DefOk`, a theorem by its
`ThmOk` (`Decl.lean`), and `checkDefOk` returns the derivation of the one
it checked. What is stored is what the fragment stores (`Decl.apply`).

**Holes.** An inductive block is not checked: each of its type formers,
constructors and recursors is stored as an assumption of the type the
file gives it, which is the fragment's hole (`Decl.hole`,
`Modular.lean`). So is a definition or theorem whose check was declined.
The fragment's `Checks` admits no hole (`Decl.Ok` of a hole is `False`);
`ChecksH` below is `Checks` with a hole accepted when its name is fresh
and its type in scope, which is exactly the premise the fragment's
challenge check (`ChallengeChecks.hole`, `Compare.lean`) asks besides its
justification.

**The run** (`run`) checks the declarations in order, each against the
environment the ones before it leave, and stops at the first reject. Its
state carries, by construction, the fragment declarations so far
(`decls`, a definition or theorem for each accepted declaration, a hole
for each other stored constant), their derivation (`hok`), and that the
environment is theirs (`henv`). `run_checksH` states that derivation for
the whole run; `accepted_thm_ok` and `accepted_defn_ok` state it for one
accepted theorem or definition, against the items before it.
-/

namespace ProvedCore

open Fragment

/-- The bound on the depth of a derivation. -/
def fuel : Nat := 4000

/-- `DefOk` at every level oracle. -/
abbrev DefOkAll (env : Env) (c : Name) (ci : ConstInfo) : Prop := ∀ o : LevelOracle, @DefOk o env c ci

/-- `ThmOk`'s last conjunct at every level oracle: the statement's sort
is `0`. -/
abbrev PropSortAll (env : Env) (T : Expr) : Prop :=
  ∀ o : LevelOracle, ∃ s u, @Infer o env [] T s ∧ @Red o env [] s (.sort u) ∧ @LevelOracle.eq o u .zero = true

/-- **`DefOk`** (`Decl.lean`), and with `isThm` the sort part of
**`ThmOk`**: the name is fresh; both terms use only the declared universe
parameters; the type's type reduces to a sort (for a theorem, `Prop`);
the value's inferred type is definitionally the type. That the
parameters are distinct is not a premise of the fragment's checks; Lean's
kernel requires it, and it is kept as a guard. -/
def checkDefOk (env : PEnv) (c : Checker.Translate.FConst) (v : Expr) (isThm : Bool) :
    CM (PLift (DefOkAll env.env c.name ⟨c.lparams, c.type, .defn v⟩ ∧
      (isThm = true → PropSortAll env.env c.type))) := do
  let some ⟨hfresh⟩ := env.isFresh c.name | reject s!"{c.name} is declared twice"
  unless distinct c.lparams do reject "a universe parameter is named twice"
  let ⟨lt, hlt⟩ ← lparamsIn c.lparams c.type
  let ⟨hlt'⟩ ← need lt "the type uses an undeclared universe parameter"
  let ⟨lv, hlv⟩ ← lparamsIn c.lparams v
  let ⟨hlv'⟩ ← need lv "the value uses an undeclared universe parameter"
  let ⟨u, hu⟩ ← sortOf env fuel [] c.type
  let hthm : PLift (isThm = true → ProvedCore.Level.eq u .zero = true) ←
    if hi : isThm = true then do
      let ⟨h⟩ ← need (ProvedCore.Level.eq u .zero) "a theorem's statement is not a proposition"
      pure ⟨fun _ => h⟩
    else pure ⟨fun h => absurd h hi⟩
  let ⟨T, hT⟩ ← infer env fuel [] v
  match ← defEq env fuel [] T c.type false with
  | .yes hd =>
    pure ⟨⟨fun o => by
        obtain ⟨s, h1, h2⟩ := hu
        exact ⟨hfresh, ⟨s, u, h1 o, h2 o⟩, ⟨v, T, rfl, hT o, hd o, hlv hlv'⟩, hlt hlt'⟩,
      fun hi o => by
        obtain ⟨s, h1, h2⟩ := hu
        exact ⟨s, u, h1 o, h2 o, LevelFacts.oracle_eq (hthm.down hi)⟩⟩⟩
  | .no => reject "the value's type is not the declared type"
  | .unk why => decline why

/-! ## Declarations with holes -/

section ChecksH

variable [LevelOracle]

/-- What a declaration passes: `Decl.Ok` for a definition, a theorem or a
block; for a hole, a fresh name and a type in scope. -/
def OkH (E : Env) : Decl → Prop
  | .defn c ci => DefOk E c ci
  | .thm c ci v => ThmOk E c ci v
  | .ind S => IndOk E S
  | .hole c ps T => E.find? c = none ∧ Expr.Scoped E ps 0 T

/-- **A list of declarations checks, holes allowed**: each declaration
passes `OkH` on top of the environment and the declarations before it. -/
inductive ChecksH : Env → List Decl → Prop
  | nil {E : Env} : ChecksH E []
  | cons {E : Env} {d : Decl} {ds : List Decl} : OkH E d → ChecksH (d.apply E) ds → ChecksH E (d :: ds)

omit [LevelOracle] in
theorem applyAll_append : ∀ (ds : List Decl) (d : Decl) (E : Env),
    applyAll (ds ++ [d]) E = d.apply (applyAll ds E)
  | [], _, _ => rfl
  | d' :: ds, d, E => applyAll_append ds d (d'.apply E)

theorem ChecksH.snoc {E : Env} {ds : List Decl} {d : Decl} (hc : ChecksH E ds)
    (h : OkH (applyAll ds E) d) : ChecksH E (ds ++ [d]) := by
  revert h
  induction hc with
  | nil => intro h; exact .cons h .nil
  | cons h1 _ ih => intro h; exact .cons h1 (ih h)

/-- With no hole, `ChecksH` is the fragment's `Checks`. -/
theorem ChecksH.toChecks {E : Env} {ds : List Decl} (hc : ChecksH E ds)
    (hn : ∀ c ps T, Decl.hole c ps T ∉ ds) : Checks E ds := by
  revert hn
  induction hc with
  | nil => intro _; exact .nil
  | @cons E d ds h1 _ ih =>
    intro hn
    refine .cons ?_ (ih fun c ps T hm => hn c ps T (List.mem_cons_of_mem _ hm))
    cases d with
    | defn _ _ => exact h1
    | thm _ _ _ => exact h1
    | ind _ => exact h1
    | hole c ps T => exact absurd (List.mem_cons_self ..) (hn c ps T)

/-- **A declaration inside a checked list passes `OkH` in the environment
the declarations before it leave.** -/
theorem ChecksH.mid (ds : List Decl) : ∀ (E : Env) (d : Decl) (ds' : List Decl),
    ChecksH E (ds ++ d :: ds') → OkH (applyAll ds E) d := by
  induction ds with
  | nil =>
    intro _ _ _ hc
    rw [List.nil_append] at hc
    cases hc with
    | cons h _ => exact h
  | cons d0 ds ih =>
    intro E d ds' hc
    rw [List.cons_append] at hc
    cases hc with
    | cons _ hc' => exact ih (d0.apply E) d ds' hc'

end ChecksH

/-! ## The run -/

open Checker.Translate in
/-- A block's members, in the order they are stored: type formers,
constructors, recursors; each with its role. -/
def blockMembers (types : List FIndType) (ctors : List FCtor) (recs : List FRec) :
    List (FConst × Role) :=
  types.map (fun t => (t.c, Role.blockType (t.ctors.length == 1) t.numParams t.numIndices t.ctors)) ++
  ctors.map (fun k => (k.c, Role.blockCtor k.induct k.numParams)) ++
  recs.map (fun r => (r.c, Role.blockRec (r.numParams + r.numMotives + r.numMinors + r.numIndices + 1)))

def holeOf (m : Checker.Translate.FConst × Role) : Decl := .hole m.1.name m.1.lparams m.1.type

/-- What became of a declaration. -/
inductive Outcome where
  | accepted
  | declined (why : String)
  | assumed
  | rejected (who : String) (why : String)

def Outcome.isRejected : Outcome → Bool
  | .rejected .. => true
  | _ => false

/-- **The fragment declarations a declaration stands for, given what
became of it**: an accepted definition or theorem itself; a declined one
a hole of its declared type; an assumed block a hole for each member; a
rejected declaration nothing. -/
def toDecls : Checker.Translate.FDecl → Outcome → List Decl
  | .defn c v, .accepted => [.defn c.name ⟨c.lparams, c.type, .defn v⟩]
  | .thm c v, .accepted => [.thm c.name ⟨c.lparams, c.type, .assumed⟩ v]
  | .defn c _, .declined _ => [.hole c.name c.lparams c.type]
  | .thm c _, .declined _ => [.hole c.name c.lparams c.type]
  | .induct types ctors recs, .assumed => (blockMembers types ctors recs).map holeOf
  | _, _ => []

structure Item where
  src : Checker.Translate.FDecl
  outcome : Outcome

def itemDecls (it : Item) : List Decl := toDecls it.src it.outcome

/-- The run's state, with its judgement. -/
structure St where
  env : PEnv
  items : List Item
  decls : List Decl
  rejected : Bool
  hdecls : decls = items.flatMap itemDecls
  henv : env.env = applyAll decls Env.empty
  hok : ∀ o : LevelOracle, @ChecksH o Env.empty decls
  hrej : rejected = true → ∃ it ∈ items, it.outcome.isRejected = true

def St.empty : St where
  env := PEnv.empty
  items := []
  decls := []
  rejected := false
  hdecls := rfl
  henv := rfl
  hok := fun _ => .nil
  hrej := fun h => absurd h Bool.false_ne_true

/-- One declaration judged against the state: what became of it, the
environment after it, and the judgement for the declarations so far and
its own. -/
structure Judged (st : St) (d : Checker.Translate.FDecl) where
  outcome : Outcome
  env : PEnv
  henv : env.env = applyAll (st.decls ++ toDecls d outcome) Env.empty
  hok : ∀ o : LevelOracle, @ChecksH o Env.empty (st.decls ++ toDecls d outcome)

def St.step (st : St) (d : Checker.Translate.FDecl) (j : Judged st d) : St where
  env := j.env
  items := st.items ++ [⟨d, j.outcome⟩]
  decls := st.decls ++ toDecls d j.outcome
  rejected := j.outcome.isRejected
  hdecls := by rw [st.hdecls, List.flatMap_append]; simp [itemDecls]
  henv := j.henv
  hok := j.hok
  hrej := fun h => ⟨⟨d, j.outcome⟩, by simp, h⟩

/-- A rejected declaration: nothing is stored. -/
def Judged.reject (st : St) (d : Checker.Translate.FDecl) (who why : String)
    (hd : toDecls d (.rejected who why) = []) : Judged st d where
  outcome := .rejected who why
  env := st.env
  henv := by rw [hd, List.append_nil]; exact st.henv
  hok := by rw [hd, List.append_nil]; exact st.hok

/-- One declaration stored, with its check. -/
def Judged.store (st : St) (d : Checker.Translate.FDecl) (oc : Outcome) (x : Decl)
    (hd : toDecls d oc = [x]) (ci : ConstInfo) (c : Name) (role : Role)
    (hap : ∀ E, x.apply E = E.add c ci) (hx : ∀ o : LevelOracle, @OkH o st.env.env x) : Judged st d where
  outcome := oc
  env := st.env.add c ci role
  henv := by
    rw [hd, applyAll_append, hap, ← st.henv]
    rfl
  hok := fun o => by
    rw [hd]
    exact (st.hok o).snoc (by rw [← st.henv]; exact hx o)

/-- A declaration whose check was declined, stored as a hole of its type
(an assumption, `Decl.hole`), or rejected if that type is not in scope. -/
def Judged.hole (st : St) (d : Checker.Translate.FDecl) (c : Checker.Translate.FConst) (why : String)
    (role : Role) (hd : toDecls d (.declined why) = [.hole c.name c.lparams c.type])
    (hr : toDecls d (.rejected c.name "the type of a declaration stored as an assumption is not in scope") = []) :
    Judged st d :=
  match st.env.isFresh c.name, st.env.scoped? c.lparams 0 c.type with
  | some ⟨hf⟩, some ⟨hs⟩ =>
    Judged.store st d (.declined why) (.hole c.name c.lparams c.type) hd ⟨c.lparams, c.type, .assumed⟩
      c.name role (fun _ => rfl) (fun _ => ⟨hf, hs⟩)
  | _, _ => Judged.reject st d c.name "the type of a declaration stored as an assumption is not in scope" hr

/-- Store a block's members as holes, one after another, each with its
check (a fresh name, a type in scope). -/
def addHoles : (E : PEnv) → (ds : List Decl) → E.env = applyAll ds Env.empty →
    (∀ o : LevelOracle, @ChecksH o Env.empty ds) → (ms : List (Checker.Translate.FConst × Role)) →
    Except (String × String) {E' : PEnv // E'.env = applyAll (ds ++ ms.map holeOf) Env.empty ∧
      ∀ o : LevelOracle, @ChecksH o Env.empty (ds ++ ms.map holeOf)}
  | E, ds, he, hc, [] => .ok ⟨E, by rw [List.map_nil, List.append_nil]; exact he,
      by rw [List.map_nil, List.append_nil]; exact hc⟩
  | E, ds, he, hc, m :: ms =>
    match E.isFresh m.1.name, E.scoped? m.1.lparams 0 m.1.type with
    | some ⟨hf⟩, some ⟨hs⟩ =>
      let E1 := E.add m.1.name ⟨m.1.lparams, m.1.type, .assumed⟩ m.2
      have he1 : E1.env = applyAll (ds ++ [holeOf m]) Env.empty := by
        rw [applyAll_append, ← he]
        rfl
      have hc1 : ∀ o : LevelOracle, @ChecksH o Env.empty (ds ++ [holeOf m]) := fun o =>
        (hc o).snoc (by rw [← he]; exact ⟨hf, hs⟩)
      match addHoles E1 (ds ++ [holeOf m]) he1 hc1 ms with
      | .error e => .error e
      | .ok ⟨E', h1, h2⟩ =>
        have heq : ds ++ [holeOf m] ++ ms.map holeOf = ds ++ (m :: ms).map holeOf := by
          rw [List.map_cons, List.append_assoc, List.singleton_append]
        .ok ⟨E', heq ▸ h1, heq ▸ h2⟩
    | none, _ => .error (m.1.name, s!"{m.1.name} is declared twice")
    | _, none => .error (m.1.name, "the type of an inductive block's member is not in scope")

/-- The block's names: fresh, and distinct. -/
def blockNames (types : List Checker.Translate.FIndType) (ctors : List Checker.Translate.FCtor)
    (recs : List Checker.Translate.FRec) : List Name :=
  types.map (·.c.name) ++ ctors.map (·.c.name) ++ recs.map (·.c.name)

/-- **One declaration**, checked against the state. -/
def judge (st : St) (budget : Nat) : (d : Checker.Translate.FDecl) → Judged st d
  | .defn c v =>
    match runCM budget (checkDefOk st.env c v false) with
    | .ok ⟨h⟩ =>
      Judged.store st (.defn c v) .accepted (.defn c.name ⟨c.lparams, c.type, .defn v⟩) rfl
        ⟨c.lparams, c.type, .defn v⟩ c.name .defn (fun _ => rfl) (fun o => h.1 o)
    | .error (.reject m) => Judged.reject st (.defn c v) c.name m rfl
    | .error e => Judged.hole st (.defn c v) c e.msg .declined rfl rfl
  | .thm c v =>
    match runCM budget (checkDefOk st.env c v true) with
    | .ok ⟨h⟩ =>
      Judged.store st (.thm c v) .accepted (.thm c.name ⟨c.lparams, c.type, .assumed⟩ v) rfl
        ⟨c.lparams, c.type, .assumed⟩ c.name .thm (fun _ => rfl) (fun o => ⟨rfl, h.1 o, h.2 rfl o⟩)
    | .error (.reject m) => Judged.reject st (.thm c v) c.name m rfl
    | .error e => Judged.hole st (.thm c v) c e.msg .thm rfl rfl
  | .induct types ctors recs =>
    let ns := blockNames types ctors recs
    match ns.find? (fun n => (st.env.lookup n).1.isSome), distinct ns with
    | some n, _ => Judged.reject st (.induct types ctors recs) n s!"{n} is declared twice" rfl
    | none, false =>
      Judged.reject st (.induct types ctors recs) (ns.headD "") "an inductive block names one constant twice" rfl
    | none, true =>
      match addHoles st.env st.decls st.henv st.hok (blockMembers types ctors recs) with
      | .ok ⟨E', h1, h2⟩ => ⟨.assumed, E', h1, h2⟩
      | .error (n, m) => Judged.reject st (.induct types ctors recs) n m rfl

/-- Check the declarations in order, each with `budget` ticks, stopping
at the first reject. -/
def go (budget : Nat) : St → List Checker.Translate.FDecl → St
  | st, [] => st
  | st, d :: ds => if st.rejected then st else go budget (st.step d (judge st budget d)) ds

def run (decls : List Checker.Translate.FDecl) (budget : Nat) : St := go budget St.empty decls

/-- **What the run's items are**: the input's first declarations, in
order; all of them unless the run stopped at a reject. -/
theorem go_items (budget : Nat) : ∀ (st : St) (ds : List Checker.Translate.FDecl),
    ∃ pre rest, ds = pre ++ rest ∧ (go budget st ds).items.map Item.src = st.items.map Item.src ++ pre ∧
      ((go budget st ds).rejected = false → rest = [])
  | st, [] => ⟨[], [], rfl, by simp [go], fun _ => rfl⟩
  | st, d :: ds => by
    by_cases hr : st.rejected = true
    · refine ⟨[], d :: ds, rfl, by simp [go, hr], fun h => ?_⟩
      simp [go, hr] at h
    · obtain ⟨pre, rest, h1, h2, h3⟩ := go_items budget (st.step d (judge st budget d)) ds
      refine ⟨d :: pre, rest, by simp [h1], ?_, ?_⟩
      · simp only [go, hr, Bool.false_eq_true, ↓reduceIte]
        rw [h2]
        simp [St.step]
      · intro h
        simp only [go, hr, Bool.false_eq_true, ↓reduceIte] at h
        exact h3 h

/-- The fragment declarations the run stands for. -/
def St.fragDecls (st : St) : List Decl := st.items.flatMap itemDecls

/-- **The run's soundness** (proved by construction): at every level
oracle, the fragment declarations the run stands for pass `ChecksH` from
the empty environment. -/
theorem run_checksH (decls : List Checker.Translate.FDecl) (budget : Nat) (o : LevelOracle) :
    @ChecksH o Env.empty (run decls budget).fragDecls := by
  unfold St.fragDecls
  rw [← (run decls budget).hdecls]
  exact (run decls budget).hok o

/-- **An accepted theorem is the fragment's `ThmOk`.** If the run's items
are `pre ++ it :: post` and `it` is a theorem `c` with proof `v` that the
run accepted, then at every level oracle `c`'s statement and `v` pass the
fragment's `ThmOk` (`Decl.lean`) in the environment the fragment
declarations of the items before it (`pre`) leave, its statement stored
as an assumption. -/
theorem accepted_thm_ok (decls : List Checker.Translate.FDecl) (budget : Nat)
    {pre post : List Item} {it : Item} {c : Checker.Translate.FConst} {v : Expr}
    (hitems : (run decls budget).items = pre ++ it :: post)
    (hsrc : it.src = .thm c v) (hacc : it.outcome = .accepted) (o : LevelOracle) :
    @ThmOk o (applyAll (pre.flatMap itemDecls) Env.empty) c.name ⟨c.lparams, c.type, .assumed⟩ v := by
  have hc := run_checksH decls budget o
  have hi : itemDecls it = [.thm c.name ⟨c.lparams, c.type, .assumed⟩ v] := by
    unfold itemDecls
    rw [hsrc, hacc] <;> rfl
  unfold St.fragDecls at hc
  rw [hitems, List.flatMap_append, List.flatMap_cons, hi, List.singleton_append] at hc
  have h := @ChecksH.mid o _ _ _ _ hc
  exact h

/-- **An accepted definition is the fragment's `DefOk`.** If the run's
items are `pre ++ it :: post` and `it` is a definition `c` with value `v`
that the run accepted, then at every level oracle `c` with its value
passes the fragment's `DefOk` (`Decl.lean`) in the environment the
fragment declarations of the items before it (`pre`) leave. -/
theorem accepted_defn_ok (decls : List Checker.Translate.FDecl) (budget : Nat)
    {pre post : List Item} {it : Item} {c : Checker.Translate.FConst} {v : Expr}
    (hitems : (run decls budget).items = pre ++ it :: post)
    (hsrc : it.src = .defn c v) (hacc : it.outcome = .accepted) (o : LevelOracle) :
    @DefOk o (applyAll (pre.flatMap itemDecls) Env.empty) c.name ⟨c.lparams, c.type, .defn v⟩ := by
  have hc := run_checksH decls budget o
  have hi : itemDecls it = [.defn c.name ⟨c.lparams, c.type, .defn v⟩] := by
    unfold itemDecls
    rw [hsrc, hacc] <;> rfl
  unfold St.fragDecls at hc
  rw [hitems, List.flatMap_append, List.flatMap_cons, hi, List.singleton_append] at hc
  have h := @ChecksH.mid o _ _ _ _ hc
  exact h

/-- The run's items are the input's first declarations, in order, and
all of them unless the run stopped at a reject. -/
theorem run_items (decls : List Checker.Translate.FDecl) (budget : Nat) :
    ∃ rest, decls = (run decls budget).items.map Item.src ++ rest ∧
      ((run decls budget).rejected = false → rest = []) := by
  obtain ⟨pre, rest, h1, h2, h3⟩ := go_items budget St.empty decls
  refine ⟨rest, ?_, h3⟩
  unfold run
  rw [h2]
  simpa [St.empty] using h1

/-- With every handled declaration accepted, the run did not stop early:
it handled the whole input, in order. -/
theorem run_all_items (decls : List Checker.Translate.FDecl) (budget : Nat)
    (h : ∀ it ∈ (run decls budget).items, it.outcome = .accepted) :
    (run decls budget).items.map Item.src = decls := by
  obtain ⟨rest, h1, h2⟩ := run_items decls budget
  have hr : (run decls budget).rejected = false := by
    cases hb : (run decls budget).rejected with
    | false => rfl
    | true =>
      obtain ⟨it, hit, hrj⟩ := (run decls budget).hrej hb
      rw [h it hit] at hrj
      exact absurd hrj Bool.false_ne_true
  rw [h2 hr, List.append_nil] at h1
  exact h1.symm

end ProvedCore
