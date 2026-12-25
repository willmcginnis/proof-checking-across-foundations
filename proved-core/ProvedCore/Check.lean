/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core (2026-11-30). Adapted from the small checker's
`checker/Checker/Check.lean` at 0.3.2 (65a990d): `checkDefOk`, `runDecls`
and the declined-recursor scan (`assumedRecInGo`, `declinedRecScan`);
first written (0.2.0, 2026-11-29) from the same file at a87db5ac1.
0.5.0 (2026-12-03): the run's state also records each accepted block's
consumed annotations as identities in the environment before it.
0.14.4 (2026-12-24): the state's lists are kept last first, and `goFast` holds no old state (time alone).
0.7.0 (2026-12-21): a declaration of one of Lean's four annotation names that is not the identity is
declined (`annNameWhy`, InductSpec.lean), and the state records that no accepted declaration is one.
-/
import Checker.Translate
import Fragment.Modular
import ProvedCore.Induct
import ProvedCore.Switch.Decl

/-!
# Checking declarations, and the run's judgement

A definition is checked by the fragment's `DefOk`, a theorem by its
`ThmOk`, an inductive block by its `IndOk` (`Decl.lean`): `checkDefOk`
and `checkIndOk` (`Induct.lean`) return the derivation of what they
checked. What is stored is what the fragment stores (`Decl.apply`): an
accepted block as the fragment generates it (`IndSpec.install`), and its
records are shown to agree with those generated constants on the fields
`BlockMatches` names, the recursor's type and rules only after the
consumed annotations are removed from the generated ones
(`compareRecords`; not every field: the type record's `numIndices` is
not among them, as in 0.3.2 and Lean).

**Holes.** An inductive block whose check was declined is stored as
assumptions: each of its type formers, constructors and recursors as an
assumption of the type the file gives it, which is the fragment's hole
(`Decl.hole`, `Modular.lean`). So is a definition or theorem whose check
was declined. The fragment's `Checks` admits no hole (`Decl.Ok` of a hole
is `False`); `ChecksH` below is `Checks` with a hole accepted when its
name is fresh and its type in scope, which is exactly the premise the
fragment's challenge check (`ChallengeChecks.hole`, `Compare.lean`) asks
besides its justification.

**The declined-recursor scan** (0.3.2's): a definition, theorem or block
whose terms mention the recursor of a block that was not accepted
(`Role.assumedRec`) is declined without a check, as 0.3.2 does.

**The run** (`run`) checks the declarations in order, each against the
environment the ones before it leave, and stops at the first reject. Its
state carries, by construction, the fragment declarations so far
(`decls`: a definition, theorem or block for each accepted declaration,
a hole for each other stored constant), their derivation (`hok`), that
the environment is theirs (`henv`), and that every accepted block's
records agree with the generated block on `BlockMatches`'s fields, the recursor up to the consumed
annotations (`hfaith`). `run_checksH` states that
derivation for the whole run; `accepted_thm_ok`, `accepted_defn_ok` and
`accepted_block_ok` state it for one accepted theorem, definition or
block, against the items before it.

(0.5.0) The state also carries, for every item, the fact `AnnOk` in the
environment of the items before it (`hann`): for an accepted block,
every annotation its comparison consumed (`annConsumedRec`) is stored
there as the identity on its type argument (`annIdentB`).
`accepted_block_annotations` states it for one accepted block.
(0.7.0) `AnnOk` also says that an accepted declaration of one of the four
annotation names is a definition with the identity's value;
`accepted_annotation_names` states it for one accepted declaration.
-/

namespace ProvedCore

open Fragment

variable {E : Env}

/-- `DefOk` at every level oracle. -/
abbrev DefOkAll (env : Env) (c : Name) (ci : ConstInfo) : Prop := ∀ o : LevelOracle, @DefOk o env c ci

/-- `ThmOk`'s last conjunct at every level oracle: the statement's sort
is `0`. -/
abbrev PropSortAll (env : Env) (T : Expr) : Prop :=
  ∀ o : LevelOracle, ∃ s u, @Infer o env [] T s ∧ @Red o env [] s (.sort u) ∧ @LevelOracle.eq o u .zero = true

/-- (0.7.0) Declines with `annNameWhy`'s reason when it gives one; otherwise the proof that it gives none. Spends no
work budget. -/
def notAnnName [Switch] (find? : Name → Option ConstInfo) (n : Name) (lps : List Name) (v : Option Expr) :
    CM E (PLift (annNameWhy find? n lps v = none)) :=
  match annNameWhy find? n lps v with
  | some why => decline why
  | none => pure ⟨rfl⟩

/-- **`DefOk`** (`Decl.lean`), and with `isThm` the sort part of
**`ThmOk`**: the name is fresh; both terms use only the declared universe
parameters; the type's type reduces to a sort (for a theorem, `Prop`,
tested through the capped comparison as 0.3.2 does: above the level
procedure's cap a decline); the value's inferred type is definitionally
the type. That the parameters are distinct is not a premise of the
fragment's checks; Lean's kernel requires it, and it is kept as a
guard. Last (0.7.0), once all that has succeeded, a definition or theorem
of one of Lean's four annotation names is declined unless it is a
definition with the identity's value (`annNameWhy`). (0.15.0) By the switched rules. -/
def checkDefOkSw [Switch] (env : PEnv) (c : Checker.Translate.FConst) (v : Expr) (isThm : Bool) :
    CM env.env (PLift ((∀ o : LevelOracle, @Sw.DefOk _ o env.env c.name ⟨c.lparams, c.type, .defn v⟩) ∧
      (isThm = true → ∀ o : LevelOracle, @Sw.PropSort _ o env.env c.type) ∧
      annNameWhy env.env.find? c.name c.lparams (bif isThm then none else some v) = none)) := do
  let some ⟨hfresh⟩ := env.isFresh c.name | reject s!"{c.name} is declared twice"
  unless distinct c.lparams do reject "a universe parameter is named twice"
  usePool env.pool
  -- (0.8.0) the core's terms of both, in one conversion
  let t := toTm2 env.pool c.type v
  let ⟨lt, hlt⟩ ← lparamsIn c.lparams t.1.1
  let ⟨hlt'⟩ ← need lt "the type uses an undeclared universe parameter"
  let ⟨lv, hlv⟩ ← lparamsIn c.lparams t.2.1
  let ⟨hlv'⟩ ← need lv "the value uses an undeclared universe parameter"
  let ⟨u, hu⟩ ← sortOf env fuel .nil t.1.1
  if isThm then chargeLevels u.l .zero
  let hthm : PLift (isThm = true → ProvedCore.Level.eq u.l .zero = true) ←
    if hi : isThm = true then
      match h : ProvedCore.Level.eqD u.l .zero with
      | some true => pure ⟨fun _ => LevelFacts.eqD_sound h⟩
      | some false => reject "a theorem's statement is not a proposition"
      | none => decline levelCapWhy
    else pure ⟨fun h => absurd h hi⟩
  let ⟨T, hT⟩ ← infer env fuel .nil t.2.1
  match ← defEq env fuel .nil T t.1.1 .all with
  | .yes hd =>
    let ⟨hn⟩ ← notAnnName env.env.find? c.name c.lparams (bif isThm then none else some v)
    pure ⟨⟨fun o => by
        obtain ⟨s, h1, h2⟩ := hu
        have h1 := h1 o
        have h2 := h2 o
        have hT := hT o
        have hd := hd o
        have hlv := hlv hlv'
        have hlt := hlt hlt'
        rw [t.1.2] at h1 hd hlt
        rw [t.2.2] at hT hlv
        exact ⟨hfresh, ⟨s.toExpr, u.l, h1, h2⟩, ⟨v, T.toExpr, rfl, hT, hd, hlv⟩, hlt⟩,
      fun hi o => by
        obtain ⟨s, h1, h2⟩ := hu
        have h1 := h1 o
        rw [t.1.2] at h1
        exact ⟨s.toExpr, u.l, h1, h2 o, LevelFacts.oracle_eq (hthm.down hi)⟩, hn⟩⟩
  | .no => reject "the value's type is not the declared type"
  | .unk why => decline why

/-- **The check by con-leche's own rules**: `checkDefOkSw` with the switch off. -/
def checkDefOk (env : PEnv) (c : Checker.Translate.FConst) (v : Expr) (isThm : Bool) :
    CM env.env (PLift (DefOkAll env.env c.name ⟨c.lparams, c.type, .defn v⟩ ∧
      (isThm = true → PropSortAll env.env c.type) ∧
      annNameWhy env.env.find? c.name c.lparams (bif isThm then none else some v) = none)) := do
  let ⟨h⟩ ← checkDefOkSw env c v isThm
  pure ⟨fun o => (h.1 o).to_fragment rfl, fun hi o => (h.2.1 hi o).to_fragment rfl, h.2.2⟩

/-- The block's names (`judge` requires them fresh and distinct). -/
def blockNames (types : List Checker.Translate.FIndType) (ctors : List Checker.Translate.FCtor)
    (recs : List Checker.Translate.FRec) : List Name :=
  types.map (·.c.name) ++ ctors.map (·.c.name) ++ recs.map (·.c.name)

/-- 0.3.2's block check after the specification is read
(`Induct.checkBlock`, `checker/Checker/Induct.lean` 429-438): `IndOk`
(`checkIndOk`), then the records against the generated ones, the recursor
up to the consumed annotations (`compareRecords`), each with its proof;
(0.5.0) with the fact that every
annotation the comparison consumes is stored in `env` as the identity.
Last (0.7.0), once both have succeeded, a block that declares one of
Lean's four annotation names (its type former, a constructor or its
recursor) is declined (`annNameWhy`); the first in `blockNames`' order is
the reason. -/
def checkBlockP (env : PEnv) (S : IndSpec) (types : List Checker.Translate.FIndType)
    (ctors : List Checker.Translate.FCtor) (recs : List Checker.Translate.FRec)
    (hS : specOfE types ctors recs = .ok S) :
    CM E (PLift ((∀ o : LevelOracle, @IndOk o env.env S) ∧ BlockMatches types ctors recs S ∧
      (∀ n ∈ annConsumedRec S, annIdentB env.env.find? n = true) ∧
      ∀ n ∈ blockNames types ctors recs, annNameWhy env.env.find? n [] none = none)) := do
  let ⟨h1⟩ ← checkIndOk env S (specOfE_nest hS)
  let ⟨⟨h2, h3⟩⟩ ← compareRecords env S types ctors recs hS
  let ⟨h4⟩ ← allMem (P := fun n => annNameWhy env.env.find? n [] none = none) (blockNames types ctors recs)
    (fun n _ => notAnnName env.env.find? n [] none)
  pure ⟨⟨h1, h2, h3, h4⟩⟩

/-! ## The declined-recursor scan (0.3.2 `Check.lean` 104-168) -/

/-- The parts already walked, by hash (`scanned`): none of them mentions such a recursor. -/
abbrev Walked := Tbl Tm

def Walked.has (w : Walked) (e : Tm) : Bool := e.worthTable && (w.getD e.hcode []).any fun x => decide (x = e)

/-- Two parts scanned one after the other, by `f`. -/
def scanTwo {E : Env} (f : Tm → Walked → CM E (Option Name × Walked)) (a b : Tm) (w : Walked) :
    CM E (Option Name × Walked) := do
  match ← f a w with
  | (some n, w) => pure (some n, w)
  | (none, w) => f b w

/-- A part that mentions none is remembered. -/
def scanned {E : Env} (e : Tm) : Option Name × Walked → CM E (Option Name × Walked)
  | (some n, w) => pure (some n, w)
  | (none, w) => pure (none, if e.worthTable then w.put e.hcode e else w)

/-- The first constant `e` mentions that is the recursor of a block that
was not accepted (`Role.assumedRec`), looked up in the checker's own
environment; a tick per node. (0.8.0) A part walked before is not walked again. -/
def assumedRecInGo (env : PEnv) : Nat → Tm → Walked → CM E (Option Name × Walked)
  | 0, _, _ => outOfDepth
  | d + 1, e, w => do
    tick
    match e with
    | .bvar _ => pure (none, w)
    | .sort _ => pure (none, w)
    | .const c _ =>
      match env.role? c with
      | some en => match en.role with
        | .assumedRec _ => pure (some c, w)
        | _ => pure (none, w)
      | none => pure (none, w)
    | .app f a => if w.has e then pure (none, w) else scanned e (← scanTwo (assumedRecInGo env d) f a w)
    | .lam A b => if w.has e then pure (none, w) else scanned e (← scanTwo (assumedRecInGo env d) A b w)
    | .pi A B => if w.has e then pure (none, w) else scanned e (← scanTwo (assumedRecInGo env d) A B w)
    | .letE T v b =>
      if w.has e then pure (none, w) else
      match ← scanTwo (assumedRecInGo env d) T v w with
      | (some n, w) => pure (some n, w)
      | (none, w) => scanned e (← assumedRecInGo env d b w)

/-- `assumedRecInGo` over each of the terms, in order. -/
def assumedRecIn (env : PEnv) : List Tm → Walked → CM E (Option Name)
  | [], _ => pure none
  | e :: es, w => do
    match ← assumedRecInGo env termDepth e w with
    | (some n, _) => pure (some n)
    | (none, w) => assumedRecIn env es w

def assumedRecWhy (n : Name) : String :=
  s!"mentions the recursor of a block that was not accepted: {n} belongs to an inductive block whose check was declined, stored as an assumption; a projection out of that block is rewritten with it, and then does not stand for Lean's projection rule"

/-- **The declined-recursor scan**: the reason to decline a declaration
whose translated terms `es` mention the recursor of a block that was not
accepted. It runs on its own `budget`; when it cannot finish (the budget
or the depth bound), the declaration is declined, never checked without
it. Read by no derivation: it only declines. -/
def declinedRecScan (env : PEnv) (budget : Nat) (es : List Expr) : Option String :=
  match runCM (E := env.env) budget (assumedRecIn env (toTms env.pool es).1 {}) env.pool with
  | .ok none => none
  | .ok (some n) => some (assumedRecWhy n)
  | .error e => some e.msg

/-- A block's terms: every member's type, and every rule's right-hand side. -/
def blockTerms (types : List Checker.Translate.FIndType) (ctors : List Checker.Translate.FCtor)
    (recs : List Checker.Translate.FRec) : List Expr :=
  types.map (·.c.type) ++ ctors.map (·.c.type) ++ recs.map (·.c.type) ++
    recs.foldr (fun r acc => r.rules.map (·.rhs) ++ acc) []

/-- (0.8.1) A tick for each node of `e` as a tree, and the levels in it charged (`chargeLevels`). -/
def levelTicks : Nat → Expr → CM E Unit
  | 0, _ => outOfDepth
  | d + 1, e => do
    tick
    match e with
    | .sort u => chargeLevels u .zero
    | .const _ ls => do chargeList ls.length; ls.forM fun l => chargeLevels l .zero
    | .app f a => do levelTicks d f; levelTicks d a
    | .lam A b => do levelTicks d A; levelTicks d b
    | .pi A B => do levelTicks d A; levelTicks d B
    | .letE T v b => do levelTicks d T; levelTicks d v; levelTicks d b
    | .bvar _ => pure ()

/-- (0.8.1) The cost of the levels that reading a block's specification compares as trees, with a tick for the sort and none for its
level: those in the parameters' domains of each constructor (`InductSpec.ctorSpec`). Charged before the specification is read, so
that such a level, small as stored and huge as a tree, ends the check on its budget. (0.9.2) And the lists of levels: of every constant in those
domains, by its length, and of the head of each field's type and of the result, which are compared with the block's own. (0.9.3) With the binders and the
arguments gone through to find that head; and nothing is looked at that the reading stops before (`ctorCap`, `fieldCap`). -/
def chargeParamLevels (types : List Checker.Translate.FIndType) (ctors : List Checker.Translate.FCtor) : CM E Unit :=
  if ctors.length > InductSpec.ctorCap then pure ()
  else ctors.forM fun c =>
    if c.numFields > InductSpec.fieldCap then pure () else go ((types.head?.map (·.numParams)).getD 0) c.c.type
where
  go : Nat → Expr → CM E Unit
    | k + 1, .pi A B => do levelTicks termDepth A; go k B
    | 0, .pi A B => do chargeList (steps A 0); go 0 B
    | _, e => chargeList (steps e 0)
  /-- The binders of a type, the arguments of its head, and the head's levels. -/
  steps : Expr → Nat → Nat
    | .pi _ B, n => steps B (n + 1)
    | .app f _, n => steps f (n + 1)
    | .const _ ls, n => n + ls.length
    | _, n => n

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
/-- A block's members, in the order they are stored when its check is
declined: type formers, constructors, recursors; each with its role
(0.3.2's `assumeBlock`). -/
def blockMembers (types : List FIndType) (ctors : List FCtor) (recs : List FRec) :
    List (FConst × Role) :=
  types.map (fun t => (t.c, Role.assumedType (t.ctors.length == 1) t.numParams t.numIndices t.ctors)) ++
  ctors.map (fun k => (k.c, Role.assumedCtor k.induct k.numParams)) ++
  recs.map (fun r => (r.c, Role.assumedRec (r.numParams + r.numMotives + r.numMinors + r.numIndices + 1)))

def holeOf (m : Checker.Translate.FConst × Role) : Decl := .hole m.1.name m.1.lparams m.1.type

/-- What became of a declaration. A block is `assumed` when its check was
declined (its members stored as holes), with the reason. -/
inductive Outcome where
  | accepted
  | declined (why : String)
  | assumed (why : String)
  | rejected (who : String) (why : String)

def Outcome.isRejected : Outcome → Bool
  | .rejected .. => true
  | _ => false

/-- **The fragment declarations a declaration stands for, given what
became of it**: an accepted definition or theorem itself; an accepted
block the specification read off its records (`Decl.ind`); a declined
definition or theorem a hole of its declared type; an assumed block a
hole for each member; a rejected declaration nothing. -/
def toDecls : Checker.Translate.FDecl → Outcome → List Decl
  | .defn c v, .accepted => [.defn c.name ⟨c.lparams, c.type, .defn v⟩]
  | .thm c v, .accepted => [.thm c.name ⟨c.lparams, c.type, .assumed⟩ v]
  | .induct types ctors recs, .accepted =>
    match specOfE types ctors recs with
    | .ok S => [.ind S]
    | .error _ => []
  | .defn c _, .declined _ => [.hole c.name c.lparams c.type]
  | .thm c _, .declined _ => [.hole c.name c.lparams c.type]
  | .induct types ctors recs, .assumed _ => (blockMembers types ctors recs).map holeOf
  | _, _ => []

theorem toDecls_ind {types : List Checker.Translate.FIndType} {ctors : List Checker.Translate.FCtor}
    {recs : List Checker.Translate.FRec} {S : IndSpec} (hS : specOfE types ctors recs = .ok S) :
    toDecls (.induct types ctors recs) .accepted = [.ind S] := by
  simp only [toDecls, hS]

/-- **What an accepted declaration's records are**: for an accepted
block, the specification read off its records exists, and the records
agree with the constants the fragment generates from it on the fields `BlockMatches` names,
the recursor's type and rules only after the consumed annotations are removed from the
generated ones; nothing for anything else. -/
def Faithful (d : Checker.Translate.FDecl) : Outcome → Prop
  | .accepted =>
    match d with
    | .induct types ctors recs => ∃ S, specOfE types ctors recs = .ok S ∧ BlockMatches types ctors recs S
    | _ => True
  | _ => True

structure Item where
  src : Checker.Translate.FDecl
  outcome : Outcome

def itemDecls (it : Item) : List Decl := toDecls it.src it.outcome

/-- **What an accepted declaration's annotations are**, in the
environment `E` the declarations before it leave. (0.5.0) For a block,
every annotation its records' comparison consumes (`annConsumedRec`) is
stored there as the identity on its type argument (`annIdentB`). (0.7.0)
For every declaration, no constant it declares is one that `annNameWhy`
declines: one of the four annotation names, and not a definition with the
identity's value. Nothing is said for a declaration not accepted. -/
def AnnOk (E : Env) (d : Checker.Translate.FDecl) : Outcome → Prop
  | .accepted =>
    match d with
    | .defn c v => annNameWhy E.find? c.name c.lparams (some v) = none
    | .thm c _ => annNameWhy E.find? c.name c.lparams none = none
    | .induct types ctors recs =>
      (∃ S, specOfE types ctors recs = .ok S ∧ ∀ n ∈ annConsumedRec S, annIdentB E.find? n = true) ∧
        ∀ n ∈ blockNames types ctors recs, annNameWhy E.find? n [] none = none
  | _ => True

/-- The names a declaration declares. -/
def declaredNames : Checker.Translate.FDecl → List Name
  | .defn c _ => [c.name]
  | .thm c _ => [c.name]
  | .induct types ctors recs => blockNames types ctors recs

/-- Where an item of `xs ++ [x]` sits: the new last one, or one of `xs`. -/
theorem split_snoc_eq {α : Type} : ∀ {xs : List α} {x : α} {pre post : List α} {it : α},
    xs ++ [x] = pre ++ it :: post → (pre = xs ∧ it = x) ∨ ∃ post', xs = pre ++ it :: post'
  | [], _, [], _, _, h => by
    simp only [List.nil_append, List.cons.injEq] at h
    exact Or.inl ⟨rfl, h.1.symm⟩
  | a :: xs, _, [], _, _, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact Or.inr ⟨xs, by simp [h.1]⟩
  | [], _, _ :: _, _, _, h => by
    simp at h
  | a :: xs, _, p :: pre, _, _, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rcases split_snoc_eq h2 with ⟨h3, h4⟩ | ⟨post', h3⟩
    · exact Or.inl ⟨by rw [h1, h3], h4⟩
    · exact Or.inr ⟨post', by simp [h1, h3]⟩

/-- The run's state, with its judgement. (0.11.0) It starts from the environment `B`: the empty one for a run over a file's declarations
(`run`), and for a file with Lean's quotient constants the one after them (`AxiomFile.lean`). (0.14.4) The items and the declarations
are kept last first, so that one more costs one step: until 0.14.3 both lists were copied for each declaration of the file. `St.items` and
`St.decls` are the lists in the file's order, and the facts below are said of these (`St.hdecls` and so on). -/
structure St (B : Env := Env.empty) where
  env : PEnv
  /-- The items, last first. -/
  itemsR : List Item
  /-- The declarations, last first. -/
  declsR : List Decl
  rejected : Bool
  /-- (0.15.0) The names of the declined definitions and theorems whose check came to a place where structure eta would have been asked. For the second look (`mayPass`, EtaFile.lean); no theorem reads it. -/
  askedR : List Name := []
  hdecls' : declsR.reverse = itemsR.reverse.flatMap itemDecls
  henv' : env.env = applyAll declsR.reverse B
  hok' : ∀ o : LevelOracle, @ChecksH o B declsR.reverse
  hrej' : rejected = true → ∃ it ∈ itemsR.reverse, it.outcome.isRejected = true
  hfaith' : ∀ it ∈ itemsR.reverse, Faithful it.src it.outcome
  /-- (0.5.0) Each item's annotations (`AnnOk`), in the environment of the items before it. -/
  hann' : ∀ (pre : List Item) (it : Item) (post : List Item), itemsR.reverse = pre ++ it :: post →
    AnnOk (applyAll (pre.flatMap itemDecls) B) it.src it.outcome

/-- What became of each declaration so far, in the file's order. -/
def St.items {B : Env} (st : St B) : List Item := st.itemsR.reverse

/-- The fragment declarations stored so far, in the file's order. -/
def St.decls {B : Env} (st : St B) : List Decl := st.declsR.reverse

theorem St.hdecls {B : Env} (st : St B) : st.decls = st.items.flatMap itemDecls := st.hdecls'
theorem St.henv {B : Env} (st : St B) : st.env.env = applyAll st.decls B := st.henv'
theorem St.hok {B : Env} (st : St B) : ∀ o : LevelOracle, @ChecksH o B st.decls := st.hok'
theorem St.hrej {B : Env} (st : St B) : st.rejected = true → ∃ it ∈ st.items, it.outcome.isRejected = true := st.hrej'
theorem St.hfaith {B : Env} (st : St B) : ∀ it ∈ st.items, Faithful it.src it.outcome := st.hfaith'
theorem St.hann {B : Env} (st : St B) : ∀ (pre : List Item) (it : Item) (post : List Item), st.items = pre ++ it :: post →
    AnnOk (applyAll (pre.flatMap itemDecls) B) it.src it.outcome := st.hann'

/-- The state before any declaration, over the environment of `E`. -/
def St.start (E : PEnv) : St E.env where
  env := E
  itemsR := []
  declsR := []
  rejected := false
  hdecls' := rfl
  henv' := rfl
  hok' := fun _ => .nil
  hrej' := fun h => absurd h Bool.false_ne_true
  hfaith' := fun _ h => by simp at h
  hann' := fun pre _ _ h => by cases pre <;> simp at h

def St.empty : St := St.start PEnv.empty

/-- One declaration judged against the state: what became of it, the
environment after it, and the judgement for the declarations so far and
its own. -/
structure Judged {B : Env} (st : St B) (d : Checker.Translate.FDecl) where
  outcome : Outcome
  env : PEnv
  henv : env.env = applyAll (st.decls ++ toDecls d outcome) B
  hok : ∀ o : LevelOracle, @ChecksH o B (st.decls ++ toDecls d outcome)
  hfaith : Faithful d outcome
  /-- (0.5.0) Its annotations, in the state's environment (the one before it). -/
  hann : AnnOk st.env.env d outcome
  /-- (0.15.0) Declined, after a place was reached where structure eta would have been asked? -/
  asked : Bool := false

def Judged.withAsked {B : Env} {st : St B} {d : Checker.Translate.FDecl} (j : Judged st d) (b : Bool) : Judged st d := { j with asked := b }

/-- One item more at the end of the file's order. -/
theorem St.items_cons {B : Env} (st : St B) (it : Item) : (it :: st.itemsR).reverse = st.items ++ [it] := List.reverse_cons

/-- And its declarations. -/
theorem St.decls_append {B : Env} (st : St B) (ds : List Decl) : (ds.reverse ++ st.declsR).reverse = st.decls ++ ds := by
  rw [List.reverse_append, List.reverse_reverse]; rfl

def St.step {B : Env} (st : St B) (d : Checker.Translate.FDecl) (j : Judged st d) : St B where
  env := j.env
  itemsR := ⟨d, j.outcome⟩ :: st.itemsR
  declsR := (toDecls d j.outcome).reverse ++ st.declsR
  rejected := j.outcome.isRejected
  askedR := if j.asked then declaredNames d ++ st.askedR else st.askedR
  hdecls' := by rw [St.decls_append, St.items_cons, st.hdecls, List.flatMap_append]; simp [itemDecls]
  henv' := by rw [St.decls_append]; exact j.henv
  hok' := by rw [St.decls_append]; exact j.hok
  hrej' := fun h => ⟨⟨d, j.outcome⟩, by simp, h⟩
  hfaith' := fun it hit => by
    rw [St.items_cons] at hit
    rcases List.mem_append.mp hit with h | h
    · exact st.hfaith it h
    · rw [List.mem_singleton] at h
      subst h
      exact j.hfaith
  hann' := fun pre it post h => by
    rw [St.items_cons] at h
    rcases split_snoc_eq h with ⟨h1, h2⟩ | ⟨post', h1⟩
    · subst h1 h2
      rw [← st.hdecls, ← st.henv]
      exact j.hann
    · exact st.hann pre it post' h1

theorem St.step_items {B : Env} (st : St B) (d : Checker.Translate.FDecl) (j : Judged st d) : (st.step d j).items = st.items ++ [⟨d, j.outcome⟩] := st.items_cons _

/-- A rejected declaration: nothing is stored. -/
def Judged.reject {B : Env} (st : St B) (d : Checker.Translate.FDecl) (who why : String)
    (hd : toDecls d (.rejected who why) = []) : Judged st d where
  outcome := .rejected who why
  env := st.env
  henv := by rw [hd, List.append_nil]; exact st.henv
  hok := by rw [hd, List.append_nil]; exact st.hok
  hfaith := trivial
  hann := trivial

/-- One declaration stored, with its check. -/
def Judged.store {B : Env} (st : St B) (d : Checker.Translate.FDecl) (oc : Outcome) (x : Decl)
    (hd : toDecls d oc = [x]) (ci : ConstInfo) (c : Name) (role : Role)
    (hap : ∀ E, x.apply E = E.add c ci) (hx : ∀ o : LevelOracle, @OkH o st.env.env x)
    (hf : Faithful d oc) (ha : AnnOk st.env.env d oc) : Judged st d where
  outcome := oc
  env := st.env.add c ci role
  henv := by
    rw [hd, applyAll_append, hap, ← st.henv]
    rfl
  hok := fun o => by
    rw [hd]
    exact (st.hok o).snoc (by rw [← st.henv]; exact hx o)
  hfaith := hf
  hann := ha

/-- A declaration whose check was declined, stored as a hole of its type
(an assumption, `Decl.hole`), or rejected if that type is not in scope. -/
def Judged.hole {B : Env} (st : St B) (d : Checker.Translate.FDecl) (c : Checker.Translate.FConst) (why : String)
    (role : Role) (hd : toDecls d (.declined why) = [.hole c.name c.lparams c.type])
    (hr : toDecls d (.rejected c.name "the type of a declaration stored as an assumption is not in scope") = []) :
    Judged st d :=
  match st.env.isFresh c.name, st.env.scoped? c.lparams 0 c.type with
  | some ⟨hf⟩, some ⟨hs⟩ =>
    Judged.store st d (.declined why) (.hole c.name c.lparams c.type) hd ⟨c.lparams, c.type, .assumed⟩
      c.name role (fun _ => rfl) (fun _ => ⟨hf, hs⟩) trivial trivial
  | _, _ => Judged.reject st d c.name "the type of a declaration stored as an assumption is not in scope" hr

/-- An accepted block, stored as the fragment stores it
(`IndSpec.install`, through `PEnv.installInd`), with its `IndOk` and
the fact that its records agree with the generated block on `BlockMatches`'s fields,
the recursor up to the consumed annotations;
(0.5.0) and that the annotations the comparison consumed are stored, in
the state's environment, as the identity; (0.7.0) and that it declares
none of the four annotation names. -/
def Judged.ind {B : Env} (st : St B) (types : List Checker.Translate.FIndType) (ctors : List Checker.Translate.FCtor)
    (recs : List Checker.Translate.FRec) (S : IndSpec) (hS : specOfE types ctors recs = .ok S)
    (hok : ∀ o : LevelOracle, @IndOk o st.env.env S) (hm : BlockMatches types ctors recs S)
    (ha : ∀ n ∈ annConsumedRec S, annIdentB st.env.env.find? n = true)
    (hb : ∀ n ∈ blockNames types ctors recs, annNameWhy st.env.env.find? n [] none = none) :
    Judged st (.induct types ctors recs) where
  outcome := .accepted
  env := st.env.installInd S
  henv := by
    rw [toDecls_ind hS, applyAll_append, PEnv.installInd_env _ _ (specOfE_nest hS), st.henv]
    rfl
  hok := fun o => by
    rw [toDecls_ind hS]
    exact (st.hok o).snoc (by rw [← st.henv]; exact hok o)
  hfaith := ⟨S, hS, hm⟩
  hann := ⟨⟨S, hS, ha⟩, hb⟩

/-- Store a block's members as holes, one after another, each with its
check (a fresh name, a type in scope). -/
def addHoles {B : Env} : (E : PEnv) → (ds : List Decl) → E.env = applyAll ds B →
    (∀ o : LevelOracle, @ChecksH o B ds) → (ms : List (Checker.Translate.FConst × Role)) →
    Except (String × String) {E' : PEnv // E'.env = applyAll (ds ++ ms.map holeOf) B ∧
      ∀ o : LevelOracle, @ChecksH o B (ds ++ ms.map holeOf)}
  | E, ds, he, hc, [] => .ok ⟨E, by rw [List.map_nil, List.append_nil]; exact he,
      by rw [List.map_nil, List.append_nil]; exact hc⟩
  | E, ds, he, hc, m :: ms =>
    match E.isFresh m.1.name, E.scoped? m.1.lparams 0 m.1.type with
    | some ⟨hf⟩, some ⟨hs⟩ =>
      let E1 := E.add m.1.name ⟨m.1.lparams, m.1.type, .assumed⟩ m.2
      have he1 : E1.env = applyAll (ds ++ [holeOf m]) B := by
        rw [applyAll_append, ← he]
        rfl
      have hc1 : ∀ o : LevelOracle, @ChecksH o B (ds ++ [holeOf m]) := fun o =>
        (hc o).snoc (by rw [← he]; exact ⟨hf, hs⟩)
      match addHoles E1 (ds ++ [holeOf m]) he1 hc1 ms with
      | .error e => .error e
      | .ok ⟨E', h1, h2⟩ =>
        have heq : ds ++ [holeOf m] ++ ms.map holeOf = ds ++ (m :: ms).map holeOf := by
          rw [List.map_cons, List.append_assoc, List.singleton_append]
        .ok ⟨E', heq ▸ h1, heq ▸ h2⟩
    | none, _ => .error (m.1.name, s!"{m.1.name} is declared twice")
    | _, none => .error (m.1.name, "the type of an inductive block's member is not in scope")

/-- A block whose check was declined (`why`): its members stored as
holes (0.3.2's `assumeBlock`), or a reject if one cannot be. -/
def Judged.assume {B : Env} (st : St B) (types : List Checker.Translate.FIndType) (ctors : List Checker.Translate.FCtor)
    (recs : List Checker.Translate.FRec) (why : String) : Judged st (.induct types ctors recs) :=
  match addHoles st.env st.decls st.henv st.hok (blockMembers types ctors recs) with
  | .ok ⟨E', h1, h2⟩ => ⟨.assumed why, E', h1, h2, trivial, trivial, false⟩
  | .error (n, m) => Judged.reject st (.induct types ctors recs) n m rfl

/-- **One declaration**, checked against the state, in 0.3.2's order
(`runDecls`, `checker/Checker/Check.lean` 176-240). A definition or
theorem with a fresh name is first scanned for a declined block's
recursor (a decline), then checked (`checkDefOk`). A block: its names
fresh and distinct (rejects), the scan (a decline), its specification
read off its records (`specOfE`), `IndOk` (`checkIndOk`) and the records
against the generated block, the recursor up to the consumed annotations
(`compareRecords`); accepted, it is stored
as `IndSpec.install`; declined anywhere, its members are stored as holes
with the reason; a reject ends the run. (0.7.0) Each of the three checks
ends with `annNameWhy`: a declaration that passed everything else is
declined when it declares one of Lean's four annotation names as anything
but the identity. -/
def judge {B : Env} (st : St B) (budget : Nat) : (d : Checker.Translate.FDecl) → Judged st d
  | .defn c v =>
    let scan := if (st.env.lookup c.name).1.isNone then declinedRecScan st.env budget [c.type, v] else none
    match scan with
    | some why => Judged.hole st (.defn c v) c why .declined rfl rfl
    | none =>
      match runCMAsked budget (checkDefOk st.env c v false) with
      | (.ok ⟨h⟩, _) =>
        Judged.store st (.defn c v) .accepted (.defn c.name ⟨c.lparams, c.type, .defn v⟩) rfl
          ⟨c.lparams, c.type, .defn v⟩ c.name .defn (fun _ => rfl) (fun o => h.1 o) trivial h.2.2
      | (.error (.reject m), _) => Judged.reject st (.defn c v) c.name m rfl
      | (.error e, asked) => (Judged.hole st (.defn c v) c e.msg .declined rfl rfl).withAsked asked
  | .thm c v =>
    let scan := if (st.env.lookup c.name).1.isNone then declinedRecScan st.env budget [c.type, v] else none
    match scan with
    | some why => Judged.hole st (.thm c v) c why .thm rfl rfl
    | none =>
      match runCMAsked budget (checkDefOk st.env c v true) with
      | (.ok ⟨h⟩, _) =>
        Judged.store st (.thm c v) .accepted (.thm c.name ⟨c.lparams, c.type, .assumed⟩ v) rfl
          ⟨c.lparams, c.type, .assumed⟩ c.name .thm (fun _ => rfl) (fun o => ⟨rfl, h.1 o, h.2.1 rfl o⟩) trivial h.2.2
      | (.error (.reject m), _) => Judged.reject st (.thm c v) c.name m rfl
      | (.error e, asked) => (Judged.hole st (.thm c v) c e.msg .thm rfl rfl).withAsked asked
  | .induct types ctors recs =>
    let ns := blockNames types ctors recs
    match ns.find? (fun n => (st.env.lookup n).1.isSome), distinct ns with
    | some n, _ => Judged.reject st (.induct types ctors recs) n s!"{n} is declared twice" rfl
    | none, false =>
      Judged.reject st (.induct types ctors recs) (ns.headD "") "an inductive block names one constant twice" rfl
    | none, true =>
      match declinedRecScan st.env budget (blockTerms types ctors recs) with
      | some why => Judged.assume st types ctors recs why
      | none =>
        -- the specification read on the declaration's budget, as 0.3.2's
        -- `blockSpec` (`specTicked`): its failure is the block's outcome, and
        -- `IndOk` and the records get the budget it leaves; the specification
        -- the proofs name and the run stores is the pure `specOfE`
        match runCMLeft (E := st.env.env) budget (do chargeParamLevels types ctors; specTicked types ctors recs) st.env.pool with
        | (.error (.reject m), _) => Judged.reject st (.induct types ctors recs) (ns.headD "") m rfl
        | (.error e, _) => Judged.assume st types ctors recs e.msg
        | (.ok _, left) =>
          match hS : specOfE types ctors recs with
          | .error (.reject m) => Judged.reject st (.induct types ctors recs) (ns.headD "") m rfl
          | .error e => Judged.assume st types ctors recs e.msg
          | .ok S =>
            match runCM (E := st.env.env) left (checkBlockP st.env S types ctors recs hS) st.env.pool with
            | .ok ⟨⟨hok, hm, ha, hb⟩⟩ => Judged.ind st types ctors recs S hS hok hm ha hb
            | .error (.reject m) => Judged.reject st (.induct types ctors recs) (ns.headD "") m rfl
            | .error e => Judged.assume st types ctors recs e.msg

/-- Check the declarations in order, each with `budget` ticks, stopping
at the first reject. -/
def go (budget : Nat) {B : Env} : St B → List Checker.Translate.FDecl → St B
  | st, [] => st
  | st, d :: ds => if st.rejected then st else go budget (st.step d (judge st budget d)) ds

/-- `St.step`, its lists given beside the state. -/
@[inline] def St.stepOn {B : Env} (st : St B) (itemsR : List Item) (declsR : List Decl) (askedR : List Name) (hi : itemsR = st.itemsR) (hd : declsR = st.declsR)
    (d : Checker.Translate.FDecl) (j : Judged st d) : St B where
  env := j.env
  itemsR := ⟨d, j.outcome⟩ :: itemsR
  declsR := (toDecls d j.outcome).reverse ++ declsR
  rejected := j.outcome.isRejected
  askedR := if j.asked then declaredNames d ++ askedR else askedR
  hdecls' := by subst hi hd; exact (st.step d j).hdecls'
  henv' := by subst hd; exact (st.step d j).henv'
  hok' := by subst hd; exact (st.step d j).hok'
  hrej' := by subst hi; exact (st.step d j).hrej'
  hfaith' := by subst hi; exact (st.step d j).hfaith'
  hann' := by subst hi; exact (st.step d j).hann'

/-- `go`, its lists taken out of the state before the declaration is judged: nothing else holds the state then, so the environment's table can take the new constant in place (that it does is up to Lean's compiler). `goAFast` (AxiomFile.lean) is the same for a file with axioms. (Where `go` holds it, the table is copied for each declaration.) -/
def goFast (budget : Nat) {B : Env} : St B → List Checker.Translate.FDecl → St B
  | st, [] => st
  | st, d :: ds => if st.rejected then st else
    let itemsR := st.itemsR
    let declsR := st.declsR
    let askedR := st.askedR
    goFast budget (st.stepOn itemsR declsR askedR rfl rfl d (judge st budget d)) ds

/-- The compiled program runs the second for the first. -/
@[csimp] theorem go_eq : @go = @goFast := by
  funext budget B st ds
  induction ds generalizing st with
  | nil => rfl
  | cons d ds ih =>
    unfold go goFast
    split
    · rfl
    · exact ih _

def run (decls : List Checker.Translate.FDecl) (budget : Nat) : St := go budget St.empty decls

/-- **What the run's items are**: the input's first declarations, in
order; all of them unless the run stopped at a reject. -/
theorem go_items (budget : Nat) {B : Env} : ∀ (st : St B) (ds : List Checker.Translate.FDecl),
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
        simp [St.step_items]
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

/-- **An accepted block is the fragment's `IndOk`, and its records agree
with the generated block, the recursor up to the consumed annotations.**
If the run's items are `pre ++ it :: post` and
`it` is an inductive block the run accepted, then its specification
read off its records (`specOfE`) exists, the records agree with the
constants the fragment generates from it on the fields `BlockMatches`
names (not every field, and the recursor's type and rules only after the
consumed annotations are removed from the generated ones: see
`BlockMatches`), and at every level
oracle it passes the fragment's `IndOk` (`Decl.lean`) in the
environment the fragment declarations of the items before it (`pre`)
leave. -/
theorem accepted_block_ok (decls : List Checker.Translate.FDecl) (budget : Nat)
    {pre post : List Item} {it : Item} {types : List Checker.Translate.FIndType}
    {ctors : List Checker.Translate.FCtor} {recs : List Checker.Translate.FRec}
    (hitems : (run decls budget).items = pre ++ it :: post)
    (hsrc : it.src = .induct types ctors recs) (hacc : it.outcome = .accepted) (o : LevelOracle) :
    ∃ S, specOfE types ctors recs = .ok S ∧ BlockMatches types ctors recs S ∧
      @IndOk o (applyAll (pre.flatMap itemDecls) Env.empty) S := by
  have hf := (run decls budget).hfaith it (by rw [hitems]; simp)
  rw [hsrc, hacc] at hf
  have hf' : ∃ S, specOfE types ctors recs = .ok S ∧ BlockMatches types ctors recs S := hf
  obtain ⟨S, hS, hm⟩ := hf'
  refine ⟨S, hS, hm, ?_⟩
  have hc := run_checksH decls budget o
  have hi : itemDecls it = [.ind S] := by
    unfold itemDecls
    rw [hsrc, hacc]
    exact toDecls_ind hS
  unfold St.fragDecls at hc
  rw [hitems, List.flatMap_append, List.flatMap_cons, hi, List.singleton_append] at hc
  have h := @ChecksH.mid o _ _ _ _ hc
  exact h

/-- (Check.lean) An accepted block's consumed annotations are identities in the environment before it.
Not part of `BlockMatches`, and not said by `accepted_block_ok`. -/
theorem accepted_block_annotations (decls : List Checker.Translate.FDecl) (budget : Nat)
    {pre post : List Item} {it : Item} {types ctors recs}
    (hitems : (run decls budget).items = pre ++ it :: post)
    (hsrc : it.src = .induct types ctors recs) (hacc : it.outcome = .accepted) :
    ∃ S, specOfE types ctors recs = .ok S ∧
      ∀ n ∈ annConsumedRec S, annIdentB (applyAll (pre.flatMap itemDecls) Env.empty).find? n = true := by
  have ha := (run decls budget).hann pre it post hitems
  rw [hsrc, hacc] at ha
  exact And.left ha

/-- (0.7.0) **An accepted declaration declares an annotation name only as the identity.** If the run's items are
`pre ++ it :: post`, `it` was accepted, and one of the names it declares (`declaredNames`: its own, or for a block its
type former's, constructors' and recursor's) is one of Lean's four annotation names (`annArity`), then `it` is a
definition of that name, and its value is the identity `annIdentValB` admits, at its own level parameters, in the
environment the fragment declarations of the items before it (`pre`) leave. -/
theorem accepted_annotation_names (decls : List Checker.Translate.FDecl) (budget : Nat)
    {pre post : List Item} {it : Item} (hitems : (run decls budget).items = pre ++ it :: post)
    (hacc : it.outcome = .accepted) :
    ∀ n ∈ declaredNames it.src, ∀ a, annArity n = some a →
      ∃ c v, it.src = .defn c v ∧ c.name = n ∧
        annIdentValB (applyAll (pre.flatMap itemDecls) Env.empty).find? c.lparams a v = true := by
  intro n hn a hna
  have ha := (run decls budget).hann pre it post hitems
  rw [hacc] at ha
  cases hs : it.src with
  | defn c v =>
    rw [hs] at ha hn
    have h1 : n = c.name := List.mem_singleton.mp hn
    rw [h1] at hna
    exact ⟨c, v, rfl, h1.symm, annNameWhy_defn hna ha⟩
  | thm c v =>
    rw [hs] at ha hn
    have h1 : n = c.name := List.mem_singleton.mp hn
    rw [h1] at hna
    exact absurd ha (annNameWhy_other hna)
  | induct types ctors recs =>
    rw [hs] at ha hn
    exact absurd (And.right ha n hn) (annNameWhy_other hna)

/-- The run's items are the input's first declarations, in order, and
all of them unless the run stopped at a reject. -/
theorem run_items (decls : List Checker.Translate.FDecl) (budget : Nat) :
    ∃ rest, decls = (run decls budget).items.map Item.src ++ rest ∧
      ((run decls budget).rejected = false → rest = []) := by
  obtain ⟨pre, rest, h1, h2, h3⟩ := go_items budget St.empty decls
  refine ⟨rest, ?_, h3⟩
  unfold run
  rw [h2]
  simpa [St.empty, St.start, St.items] using h1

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
