/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: `CtorScope`, `FieldConj`, `TeleConj` and `CtorConj`, the hypotheses of `scoped_of` and `indOk_of`, and the types
of the checking functions below repeat clauses of con-leche's `IndSpec.Scoped` and `IndSpec.Ok`, whitepaper/Fragment/Decl.lean at
con-leche 4d39834, Apache-2.0, modified: the clauses are split into separate definitions.)
Part of proved-core (2026-11-30): the block check, `IndOk`.
Adapted from the small checker's `checker/Checker/Induct.lean` at 0.3.2
(65a990d): `indOk` (342-399) and its helpers `levelLe`/`levelEq` (73-76),
`scopedOr` (257-260), `fieldScoped` (263-271), `noRecDep` (275-289),
`fieldBound` (294-297), `sizeLe`/`specSizeOk` (301-329), `teleBounds`
(333-338).
-/
import Fragment.Decl
import ProvedCore.Env
import ProvedCore.Lists
import ProvedCore.LevelFacts
import ProvedCore.Typing
import ProvedCore.InductSpec

/-!
# `IndOk` for a block with no nesting, returned with its proof

`checkIndOk env S hn` is 0.3.2's `indOk`: the conjuncts of the
fragment's `IndSpec.Ok` (`Decl.lean`), checked in 0.3.2's order and with
its messages, and then Lean's choice of the elimination level. It
returns `IndOk env.env S` at every level oracle.

* **Names** (O1, O2): `distinct` and `PEnv.isFresh` per name.
* **Scope** (O3): every expression of the specification closed at its
  depth, its constants stored, its level parameters declared, by three
  tests with 0.3.2's three messages (`scopedOr`); the recursive-field
  dependency test by a Boolean (`noRecDepB`, proved to give
  `IndSpec.fieldNoRecDep`); the sort's and the elimination level's
  parameters; distinct level parameters; the size cap (a decline, no
  fact). `NestScoped` is vacuous: the block has no class (`hn`).
* **Typing** (O4, O5a, O5b, O5c, O5d, O7): each premise by the proved
  `infer` or `sortOf` on the term the fragment generates, in the
  environment the conjunct names: the one as it stands, the one holding
  the former (`PEnv.addInd`, whose `env` is `IndSpec.envInd` by `rfl`),
  or the one holding the former and the constructors (`PEnv.addCtors`,
  `PEnv.addCtors_env`).
* **Levels** (`FieldBound`, `NeverProp`, `SubsingletonField`, O6):
  0.3.2's `levelLe`/`levelEq`, which decline above the level
  procedure's cap (`leD`/`eqD` answer `none`). A `true` gives the
  oracle's premise at every oracle (`LevelFacts`). `¬ NeverProp` sits
  on the left of an implication in `SubsingletonField` and O6: it is
  refuted only by a sound `true` of `1 ≤ sort` (which proves
  `NeverProp`); with `false` the other premise is checked, as in 0.3.2.
* **Lean's choice of the elimination level** (0.3.2 396-399) is a
  reject read by no derivation.

The derivation depth is `ProvedCore.fuel` (defined here and
used by `Check.lean` too, one definition; 0.3.2's until 0.7.0, twice that since). **The work budget is 0.3.2's**
(since proved-core 0.3.2): the scope tests `closedAt` and the stored
constants are the fragment's pure functions, each run after `walkTicks`,
which spends the ticks 0.3.2's walk spends; the recursive-field test
runs 0.3.2's ticking `noRecDep` (`noRecDepTicks`) for its cost before the
proved `noRecDepB`; `lparamsIn` is the core's ticked one. So a budget
decline 0.3.2 meets in a scope walk is met here at the same point.
These cost walks return no fact and can only end a check. (Before
0.3.2 they did not tick, and the block's specification was read with no
budget, so proved-core could accept a block 0.3.2 declined only for its
budget.)
-/

namespace ProvedCore

open Fragment

variable {E : Env}

/-- The bound on the depth of the recursion in checking (and on the steps of one head
reduction). The one definition, read by the block check here and by `checkDefOk`
(`Check.lean`). (0.8.0) Twice 0.3.2's `fuel` (`checker/Checker/Core.lean` 72), which was the value until 0.7.0:
a function that looks its question up and then works it out now takes two levels where it took one. -/
def fuel : Nat := 8000

namespace Induct

/-! ## Levels, through the capped comparisons -/

/-- 0.3.2's `levelLe` (`Induct.lean` 73): `le`, declining above the cap;
a `true` is the oracle's `le` at every oracle. -/
def levelLeP (a b : Level) :
    CM E {r : Bool // r = true → ∀ o : LevelOracle, @LevelOracle.le o a b = true} := do
  chargeLevels a b
  match h : ProvedCore.Level.leD a b with
  | some r => pure ⟨r, fun hr o => by
      subst hr
      exact LevelFacts.oracle_le (LevelFacts.leD_sound h)⟩
  | none => decline levelCapWhy

/-- 0.3.2's `levelEq` (`Induct.lean` 76). -/
def levelEqP (a b : Level) :
    CM E {r : Bool // r = true → ∀ o : LevelOracle, @LevelOracle.eq o a b = true} := do
  chargeLevels a b
  match h : ProvedCore.Level.eqD a b with
  | some r => pure ⟨r, fun hr o => by
      subst hr
      exact LevelFacts.oracle_eq (LevelFacts.eqD_sound h)⟩
  | none => decline levelCapWhy

/-- 0.3.2's `fieldBound` (294-297): the family is a proposition, or the
field's sort is at most the family's; else a reject. -/
def fieldBoundP (S : IndSpec) (v : Level) (cn : Name) :
    CM E (PLift (∀ o : LevelOracle, @IndSpec.FieldBound o S v)) := do
  let ⟨z, hz⟩ ← levelEqP S.sort .zero
  if hz' : z = true then return ⟨fun o => Or.inl (hz hz' o)⟩
  let ⟨l, hl⟩ ← levelLeP v S.sort
  if hl' : l = true then pure ⟨fun o => Or.inr (hl hl' o)⟩
  else reject s!"the universe level of a field of constructor {cn} is too big for {S.name}"

/-- The same of a binder of a field that is a function into the block's type. (0.9.2) A failure is a decline: the fragment asks it of each
binder (`IndSpec.Ok`), Lean asks it of the field alone, which has passed by then (`fieldStep`), and the two differ for a type that may be a
proposition: in `P.{u} : Sort u` with `mk : (Two → P) → P` the field fits at every `u`, and `Two : Type` does not at `u = 0`. (Until
0.9.1 such a valid block was rejected.) -/
def binderBoundP (S : IndSpec) (v : Level) (cn : Name) :
    CM E (PLift (∀ o : LevelOracle, @IndSpec.FieldBound o S v)) := do
  match ← attempt (fieldBoundP S v cn) with
  | .ok h => pure h
  | .error (.reject _) => decline s!"a binder of a recursive field of constructor {cn} is in a universe that may be too big for {S.name}; the fragment asks this of every binder, Lean of the field alone"
  | .error e => throw e

/-- 0.3.2's `sub` (`indOk` 382): the field is an index of the result, or
a proposition. -/
def subOf (idx : List Expr) (i : Nat) (v : Level) :
    CM E {b : Bool // b = true → ∀ o : LevelOracle, @LevelOracle.eq o v .zero = true ∨ Expr.bvar i ∈ idx} :=
  if h : idx.contains (.bvar i) = true then
    pure ⟨true, fun _ _ => .inr (by simpa using h)⟩
  else do
    let ⟨z, hz⟩ ← levelEqP v .zero
    pure ⟨z, fun hz' o => .inl (hz hz' o)⟩

/-- `SubsingletonField` when the reject test of 0.3.2 382-385 did not
fire: `¬ NeverProp` is refuted only by a sound `true` (`hnp`). -/
theorem subsingleton_of [LevelOracle] {S : IndSpec} {v : Level} {i : Nat} {idx : List Expr}
    {np sub : Bool} (hnp : np = true → S.NeverProp)
    (hsub : sub = true → LevelOracle.eq v .zero = true ∨ Expr.bvar i ∈ idx)
    (hrej : ¬ (S.large = true ∧ np = false ∧ sub = false)) : S.SubsingletonField v i idx := by
  intro hl hn
  cases sub with
  | true => exact hsub rfl
  | false =>
    cases np with
    | true => exact absurd (hnp rfl) hn
    | false => exact absurd ⟨hl, rfl, rfl⟩ hrej

/-! ## Scope -/

/-! ## 0.3.2's ticks in the scope tests: a cost, no fact -/

/-- The ticks 0.3.2's `closedAtGo` and `constsStoredGo` (`Core.lean`
263-291) spend on `e`: both walk every node, a tick at each, in the same
order, under the depth bound. Run before the fragment's pure test, so
that the budget (or the depth bound) runs out where 0.3.2's does; it
returns nothing and no theorem reads it, so it can only end a check,
never pass one (since proved-core 0.3.2). -/
def walkTicks : Nat → Expr → CM E Unit
  | 0, _ => outOfDepth
  | d + 1, e => do
    tick
    match e with
    | .app f a => do walkTicks d f; walkTicks d a
    | .lam A b => do walkTicks d A; walkTicks d b
    | .pi A B => do walkTicks d A; walkTicks d B
    | .letE T v b => do walkTicks d T; walkTicks d v; walkTicks d b
    | _ => pure ()

/-- 0.3.2's `usesVarGo` (`Core.lean` 229-243), line for line, ticks and
all: run only for its cost by `noRecDepTicks`. -/
def usesVarTicks : Nat → Nat → Expr → CM E Bool
  | 0, _, _ => outOfDepth
  | d + 1, i, e => do
    tick
    match e with
    | .bvar j => pure (j == i)
    | .sort _ => pure false
    | .const .. => pure false
    | .app f a => if ← usesVarTicks d i f then pure true else usesVarTicks d i a
    | .lam A b => if ← usesVarTicks d i A then pure true else usesVarTicks d (i + 1) b
    | .pi A B => if ← usesVarTicks d i A then pure true else usesVarTicks d (i + 1) B
    | .letE T v b =>
      if ← usesVarTicks d i T then pure true
      else if ← usesVarTicks d i v then pure true
      else usesVarTicks d (i + 1) b

/-- 0.3.2's `noRecDep` (`Induct.lean` 275-289), line for line, ticks and
all. Its answer is not used: `ctorScopeP` runs it for its cost (so the
budget runs out where 0.3.2's does) and decides by the proved Boolean
`noRecDepB`, which computes the same answer. -/
def noRecDepTicks (earlier : List Field) : Field → CM E Bool
  | .ordinary A => do
    for (f, i) in earlier.zip (List.range earlier.length) do
      if f.isRec then
        if ← usesVarTicks termDepth i A then return false
    pure true
  | .reflexive tele es => do
    for (f, i) in earlier.zip (List.range earlier.length) do
      if f.isRec then
        for (T, t) in tele.zip (List.range tele.length) do
          if ← usesVarTicks termDepth (tele.length - 1 - t + i) T then return false
        for e in es do
          if ← usesVarTicks termDepth (tele.length + i) e then return false
    pure true
  | .container => pure true

/-- Is every constant of `e` one of which `ok` holds? The fragment's `Expr.consts`, without the list: that one copies the list of a spine's
head once for each argument, the square of a long spine (0.9.2). -/
def constsAll (ok : Name → Bool) : Expr → Bool
  | .bvar _ => true
  | .sort _ => true
  | .const c _ => ok c
  | .app f a => constsAll ok f && constsAll ok a
  | .lam A b => constsAll ok A && constsAll ok b
  | .pi A B => constsAll ok A && constsAll ok B
  | .letE T v b => (constsAll ok T && constsAll ok v) && constsAll ok b

theorem constsAll_eq (ok : Name → Bool) : ∀ e : Expr, constsAll ok e = e.consts.all ok
  | .bvar _ => rfl
  | .sort _ => rfl
  | .const c _ => by simp [constsAll, Expr.consts]
  | .app f a => by rw [constsAll, constsAll_eq ok f, constsAll_eq ok a, Expr.consts, List.all_append]
  | .lam A b => by rw [constsAll, constsAll_eq ok A, constsAll_eq ok b, Expr.consts, List.all_append]
  | .pi A B => by rw [constsAll, constsAll_eq ok A, constsAll_eq ok B, Expr.consts, List.all_append]
  | .letE T v b => by
    rw [constsAll, constsAll_eq ok T, constsAll_eq ok v, constsAll_eq ok b, Expr.consts, List.all_append, List.all_append]

/-- 0.3.2's `scopedOr` (257-260): `Expr.Scoped env ps k e`, by its three
tests in order, each with 0.3.2's reject. The first is the
fragment's pure function, the second `constsAll`, each after `walkTicks` (0.3.2's ticks for
that walk); the third is the core's ticked `lparamsIn`, after the conversion is charged (0.9.2). -/
def scopedOr (env : PEnv) (ps : List Name) (k : Nat) (e : Expr) (what : String) :
    CM E (PLift (Expr.Scoped env.env ps k e)) := do
  walkTicks termDepth e
  let ⟨h1⟩ ← need (e.closedAt k) s!"{what} has a bound variable with no binder"
  walkTicks termDepth e
  let ⟨h2⟩ ← need (constsAll (fun c => (env.lookup c).1.isSome) e)
    s!"{what} mentions a constant not declared before the block"
  chargeNodes [e]
  let t := toTm env.pool e
  let ⟨r, hr⟩ ← lparamsIn ps t.1
  let ⟨h3⟩ ← need r s!"{what} uses an undeclared universe parameter"
  pure ⟨⟨h1, fun c hc => by
    have := List.all_eq_true.mp ((constsAll_eq _ e).symm.trans h2) c hc
    simpa [PEnv.isSome_lookup] using this, by have h := hr h3; rw [t.2] at h; exact h⟩⟩

/-- 0.3.2's `fieldScoped` (263-271): `IndSpec.fieldScoped env k f`. -/
def fieldScopedP (env : PEnv) (S : IndSpec) (k : Nat) (cn : Name) :
    (f : Field) → CM E (PLift (S.fieldScoped env.env k f))
  | .ordinary A => scopedOr env S.lparams (S.nP + k) A s!"a field of constructor {cn}"
  | .reflexive tele es => do
    let ⟨h1⟩ ← allIdx (P := fun t T => Expr.Scoped env.env S.lparams (S.nP + k + (tele.length - 1 - t)) T)
      tele (fun t T _ => scopedOr env S.lparams (S.nP + k + (tele.length - 1 - t)) T
        s!"a field of constructor {cn}")
    let ⟨h2⟩ : PLift (es.length = S.nI) ←
      if h : es.length = S.nI then pure ⟨h⟩
      else reject s!"a recursive field of constructor {cn} has another index count"
    let ⟨h3⟩ ← allMem (P := fun e => Expr.Scoped env.env S.lparams (S.nP + k + tele.length) e)
      es (fun e _ => scopedOr env S.lparams (S.nP + k + tele.length) e
        s!"a recursive field of constructor {cn}")
    pure ⟨⟨h1, h2, h3⟩⟩
  | .container => decline "internal: a container field in a block with no class"

/-- Every position of a list passes a Boolean test, the position counted
from `j`. -/
def idxAllB {α : Type} (p : Nat → α → Bool) : List α → Nat → Bool
  | [], _ => true
  | x :: xs, j => p j x && idxAllB p xs (j + 1)

theorem idxAllB_sound {α : Type} {p : Nat → α → Bool} :
    ∀ {xs : List α} {j : Nat}, idxAllB p xs j = true → ∀ i x, xs[i]? = some x → p (j + i) x = true
  | [], _, _, _, _, hx => by simp at hx
  | y :: ys, j, h, i, x, hx => by
    simp only [idxAllB, Bool.and_eq_true] at h
    cases i with
    | zero =>
      simp at hx
      subst hx
      simpa using h.1
    | succ i =>
      have := idxAllB_sound h.2 i x (by simpa using hx)
      rw [show j + (i + 1) = j + 1 + i by omega]
      exact this

/-- 0.3.2's `noRecDep` (275-289), as a Boolean: no ordinary domain, and
no piece of a reflexive field, uses the variable of an earlier recursive
field (`earlier` innermost first). -/
def noRecDepB (earlier : List Field) : Field → Bool
  | .ordinary A => idxAllB (fun i f => !f.isRec || !A.usesVar i) earlier 0
  | .reflexive tele es =>
    idxAllB (fun i f => !f.isRec ||
      (idxAllB (fun t T => !T.usesVar (tele.length - 1 - t + i)) tele 0 &&
        es.all (fun e => !e.usesVar (tele.length + i)))) earlier 0
  | .container => true

/-- A `true` of `noRecDepB` is `IndSpec.fieldNoRecDep`. -/
theorem noRecDepB_sound {earlier : List Field} :
    ∀ {f : Field}, noRecDepB earlier f = true → IndSpec.fieldNoRecDep earlier f
  | .ordinary A, h => fun i f hf hr => by
    have := idxAllB_sound h i f hf
    simpa [hr] using this
  | .reflexive tele es, h => fun i f hf hr => by
    have h1 := idxAllB_sound h i f hf
    simp only [hr, Bool.not_true, Bool.false_or, Bool.and_eq_true, Nat.zero_add] at h1
    obtain ⟨ht, he⟩ := h1
    refine ⟨fun t T hT => ?_, fun e he' => ?_⟩
    · have := idxAllB_sound ht t T hT
      simpa using this
    · have := List.all_eq_true.mp he e he'
      simpa using this
  | .container, _ => trivial

/-- The scope conjunct of `IndSpec.Scoped` for one constructor. -/
abbrev CtorScope (env : Env) (S : IndSpec) (c : CtorSpec) : Prop :=
  (∀ i f, c.fields[i]? = some f → S.fieldScoped env (c.fields.length - 1 - i) f) ∧
  (∀ i f, c.fields[i]? = some f → IndSpec.fieldNoRecDep (c.fields.drop (i + 1)) f) ∧
  c.idx.length = S.nI ∧
  (∀ e ∈ c.idx, Expr.Scoped env S.lparams (S.nP + c.fields.length) e)

/-- 0.3.2 `indOk` 354-362, one constructor: its fields in scope, then no
field reads an earlier recursive field (a decline), then the result's
index count, then the result's indices in scope. -/
def ctorScopeP (env : PEnv) (S : IndSpec) (c : CtorSpec) : CM E (PLift (CtorScope env.env S c)) := do
  let ⟨a⟩ ← allIdx (P := fun i f => S.fieldScoped env.env (c.fields.length - 1 - i) f) c.fields
    (fun i f _ => fieldScopedP env S (c.fields.length - 1 - i) c.name f)
  let ⟨b⟩ ← allIdx (P := fun i f => IndSpec.fieldNoRecDep (c.fields.drop (i + 1)) f) c.fields
    (fun i f _ => do
      if c.fields.length ≥ 64 then spend (c.fields.length / 64)
      let _ ← noRecDepTicks (c.fields.drop (i + 1)) f
      if h : noRecDepB (c.fields.drop (i + 1)) f = true then pure ⟨noRecDepB_sound h⟩
      else decline s!"constructor {c.name}: a field depends on an earlier recursive field (IndSpec.fieldNoRecDep)")
  let ⟨d⟩ : PLift (c.idx.length = S.nI) ←
    if h : c.idx.length = S.nI then pure ⟨h⟩
    else reject s!"constructor {c.name}'s result has another index count"
  let ⟨e⟩ ← allMem (P := fun e => Expr.Scoped env.env S.lparams (S.nP + c.fields.length) e) c.idx
    (fun e _ => scopedOr env S.lparams (S.nP + c.fields.length) e
      s!"an index of constructor {c.name}'s result")
  pure ⟨⟨a, b, d, e⟩⟩

/-! ## The size cap (0.3.2 299-329), a decline only -/

/-- The number of nodes of `e` as a tree, when at most `cap`: the rest
of `cap`. -/
def sizeLe : Nat → Expr → Option Nat
  | 0, _ => none
  | k + 1, .bvar _ => some k
  | k + 1, .sort _ => some k
  | k + 1, .const _ _ => some k
  | k + 1, .app f a => do sizeLe (← sizeLe k f) a
  | k + 1, .lam A b => do sizeLe (← sizeLe k A) b
  | k + 1, .pi A B => do sizeLe (← sizeLe k A) B
  | k + 1, .letE T v b => do sizeLe (← sizeLe (← sizeLe k T) v) b

def specNodeCap : Nat := 200000

def fieldPieces : Field → List Expr
  | .ordinary A => [A]
  | .reflexive tele es => tele ++ es
  | .container => []

/-- Every expression of the specification. -/
def specPieces (S : IndSpec) : List Expr :=
  S.params ++ S.indices ++ S.ctors.foldr (fun c acc => c.fields.foldr (fieldPieces · ++ ·) c.idx ++ acc) []

def sizeLeAll : Nat → List Expr → Bool
  | _, [] => true
  | k, e :: es =>
    match sizeLe k e with
    | some k' => sizeLeAll k' es
    | none => false

/-- Are all the specification's expressions together at most
`specNodeCap` nodes as trees? -/
def specSizeOk (S : IndSpec) : Bool := sizeLeAll specNodeCap (specPieces S)

/-! ## The constructors' typing premises -/

section Conj

variable [LevelOracle]

/-- A term of the field bound's shape: it has a sort, and that sort
respects `FieldBound`. -/
abbrev SortBound (env : Env) (S : IndSpec) (Γ : List Expr) (T : Expr) : Prop :=
  ∃ s w, Infer env Γ T s ∧ Red env Γ s (.sort w) ∧ S.FieldBound w

/-- `IndSpec.Ok`'s O5b for the field `A` at position `i`. -/
abbrev FieldConj (env : Env) (S : IndSpec) (c : CtorSpec) (i : Nat) (A : Expr) : Prop :=
  ∃ s v, Infer (S.envInd env) ((S.fieldCtx c.fields).drop (i + 1) ++ S.params) A s ∧
    Red (S.envInd env) ((S.fieldCtx c.fields).drop (i + 1) ++ S.params) s (.sort v) ∧
    S.FieldBound v ∧ S.SubsingletonField v i c.idx

/-- `IndSpec.Ok`'s O5c for the field `f` at position `i`. -/
abbrev TeleConj (env : Env) (S : IndSpec) (c : CtorSpec) (i : Nat) (f : Field) : Prop :=
  ∀ tele es, f = .reflexive tele es → ∀ t T, tele[t]? = some T →
    ∃ s w, Infer (S.envInd env)
        (tele.drop (t + 1) ++ (S.fieldCtx c.fields).drop (i + 1) ++ S.params) T s ∧
      Red (S.envInd env) (tele.drop (t + 1) ++ (S.fieldCtx c.fields).drop (i + 1) ++ S.params)
        s (.sort w) ∧
      S.FieldBound w

/-- `IndSpec.Ok`'s conjunct for one constructor (O5a-O5d). -/
abbrev CtorConj (env : Env) (S : IndSpec) (c : CtorSpec) : Prop :=
  (∃ T u, Infer (S.envInd env) [] (S.ctorType c) T ∧ Red (S.envInd env) [] T (.sort u)) ∧
  (∀ i A, (S.fieldCtx c.fields)[i]? = some A → FieldConj env S c i A) ∧
  (∀ i tele es, c.fields[i]? = some (.reflexive tele es) → ∀ t T, tele[t]? = some T →
    ∃ s w, Infer (S.envInd env)
        (tele.drop (t + 1) ++ (S.fieldCtx c.fields).drop (i + 1) ++ S.params) T s ∧
      Red (S.envInd env) (tele.drop (t + 1) ++ (S.fieldCtx c.fields).drop (i + 1) ++ S.params)
        s (.sort w) ∧
      S.FieldBound w) ∧
  (∃ T, Infer (S.envCtors env) [] (S.ruleType c) T)

end Conj

/-- 0.3.2 `indOk` 380-385, one field: its domain's sort in the context
of the earlier fields and the parameters (in the environment holding the
former), the field bound, the subsingleton test, and its reject. Returns
the field's `sub` for Lean's choice of the elimination level. (0.9.2) `G` is the context of all the fields and the parameters, converted. -/
def fieldStep (env : PEnv) (S : IndSpec) (eI : {E : PEnv // E.env = S.envInd env.env}) (np : Bool)
    (hnp : np = true → ∀ o : LevelOracle, @IndSpec.NeverProp o S) (c : CtorSpec)
    (G : {G : Ctx // G.toExprs = S.fieldCtx c.fields ++ S.params}) (i : Nat)
    (A : Expr) (hA : (S.fieldCtx c.fields)[i]? = some A) : CM E (Bool × PLift (∀ o : LevelOracle, @FieldConj o env.env S c i A)) := do
  have hi : i < (S.fieldCtx c.fields).length := (List.getElem?_eq_some_iff.mp hA).1
  let ⟨v, hv⟩ ← atEnv (sortInCtx eI.1 fuel G.1 i A (by rw [G.2, List.getElem?_append_left hi]; exact hA))
  let ⟨hb⟩ ← fieldBoundP S v c.name
  let ⟨sub, hsub⟩ ← subOf c.idx i v
  if hrej : S.large = true ∧ np = false ∧ sub = false then
    reject s!"{S.recName} eliminates into any sort, but a field of constructor {c.name} is neither a proposition nor an index of its result"
  else
    pure (sub, ⟨fun o => by
      obtain ⟨s, h1, h2⟩ := hv
      rw [eI.2, G.2, List.drop_append_of_le_length hi] at h1 h2
      exact ⟨s, v, h1 o, h2 o, hb o,
        subsingleton_of (fun h => hnp h o) (fun h => hsub h o) hrej⟩⟩)

/-- 0.3.2's `teleBounds` (333-338): every binder of a reflexive field's
telescope has a sort within the bound. (0.9.2) `G` as in `fieldStep`; the binders are converted once on what of it stands before the field. -/
def teleBoundsP (env : PEnv) (S : IndSpec) (eI : {E : PEnv // E.env = S.envInd env.env}) (c : CtorSpec)
    (G : {G : Ctx // G.toExprs = S.fieldCtx c.fields ++ S.params}) (i : Nat) :
    (f : Field) → c.fields[i]? = some f → CM E (PLift (∀ o : LevelOracle, @TeleConj o env.env S c i f))
  | .reflexive tele es, hf => do
    have hi : i < (S.fieldCtx c.fields).length := by rw [IndSpec.length_fieldCtx]; exact (List.getElem?_eq_some_iff.mp hf).1
    chargePast i
    chargeNodes tele
    let H := toCtxOn eI.1.pool tele (G.1.drop (i + 1))
    have hH : H.1.toExprs = tele ++ (S.fieldCtx c.fields).drop (i + 1) ++ S.params := by
      rw [H.2, Ctx.toExprs_drop, G.2, List.drop_append_of_le_length hi, List.append_assoc]
    let ⟨h⟩ ← allIdx (P := fun t T => ∀ o : LevelOracle, @SortBound o (S.envInd env.env) S
        (tele.drop (t + 1) ++ (S.fieldCtx c.fields).drop (i + 1) ++ S.params) T) tele
      (fun t T hT => do
        have ht : t < tele.length := (List.getElem?_eq_some_iff.mp hT).1
        let ⟨w, hw⟩ ← atEnv (sortInCtx eI.1 fuel H.1 t T (by
          rw [hH, List.append_assoc, List.getElem?_append_left ht]; exact hT))
        let ⟨hb⟩ ← binderBoundP S w c.name
        pure ⟨fun o => by
          obtain ⟨s, h1, h2⟩ := hw
          rw [eI.2, hH, List.append_assoc, List.drop_append_of_le_length ht, ← List.append_assoc] at h1 h2
          exact ⟨s, w, h1 o, h2 o, hb o⟩⟩)
    pure ⟨fun o tele' es' hf t T hT => by
      cases hf
      exact h t T hT o⟩
  | .ordinary _, _ => pure ⟨fun _ _ _ hf => by cases hf⟩
  | .container, _ => pure ⟨fun _ _ _ hf => by cases hf⟩

/-- `allIdx`, the steps also returning a Boolean: the conjunction of
the steps' Booleans, every step run in order. -/
def allIdxBGo {α : Type} : (P : Nat → α → Prop) → (xs : List α) →
    (∀ i x, xs[i]? = some x → CM E (Bool × PLift (P i x))) →
    CM E (Bool × PLift (∀ i x, xs[i]? = some x → P i x))
  | _, [], _ => pure (true, ⟨fun _ _ h => by simp at h⟩)
  | P, x :: xs, k => do
    let (b0, ⟨h0⟩) ← k 0 x (by simp)
    let (bs, ⟨hs⟩) ← allIdxBGo (fun i y => P (i + 1) y) xs (fun i y hy => k (i + 1) y (by simpa using hy))
    pure (b0 && bs, ⟨fun i y hy => by
      cases i with
      | zero =>
        simp at hy
        subst hy
        exact h0
      | succ i => exact hs i y (by simpa using hy)⟩)

def allIdxB {α : Type} {P : Nat → α → Prop} (xs : List α)
    (k : ∀ i x, xs[i]? = some x → CM E (Bool × PLift (P i x))) :
    CM E (Bool × PLift (∀ i x, xs[i]? = some x → P i x)) :=
  allIdxBGo P xs k

/-- `allMem`, the steps also returning a Boolean (their conjunction). -/
def allMemB {α : Type} {P : α → Prop} : (xs : List α) → (∀ x ∈ xs, CM E (Bool × PLift (P x))) →
    CM E (Bool × PLift (∀ x ∈ xs, P x))
  | [], _ => pure (true, ⟨fun _ h => by simp at h⟩)
  | x :: xs, k => do
    let (b, ⟨hx⟩) ← k x (by simp)
    let (bs, ⟨hs⟩) ← allMemB xs (fun y hy => k y (by simp [hy]))
    pure (b && bs, ⟨fun y hy => by
      rcases List.mem_cons.mp hy with h | h
      · subst h; exact hx
      · exact hs y h⟩)

/-- 0.3.2 `indOk` 373-390, one constructor: its generated type has a
sort (in the environment holding the former), every field (O5b), every
reflexive telescope (O5c), the rule's type (in the environment holding
the former and the constructors). Returns the conjunction of the fields'
`sub`. (0.8.0) The two environments (`eI`, `eC`) are made once for the block, not once for each constructor. -/
def ctorStep (env : PEnv) (S : IndSpec) (eI : {E : PEnv // E.env = S.envInd env.env})
    (eC : {E : PEnv // E.env = S.envCtors env.env}) (np : Bool)
    (hnp : np = true → ∀ o : LevelOracle, @IndSpec.NeverProp o S) (c : CtorSpec) :
    CM E (Bool × PLift (∀ o : LevelOracle, @CtorConj o env.env S c)) := do
  let ⟨u, hu⟩ ← atEnv (sortOfE eI.1 fuel [] (S.ctorType c))
  chargeNodes (S.fieldCtx c.fields ++ S.params)
  let G := toCtx eI.1.pool (S.fieldCtx c.fields ++ S.params)
  let (sub, ⟨hF⟩) ← allIdxB (P := fun i A => ∀ o : LevelOracle, @FieldConj o env.env S c i A)
    (S.fieldCtx c.fields) (fun i A h => fieldStep env S eI np hnp c G i A h)
  let ⟨hR⟩ ← allIdx (P := fun i f => ∀ o : LevelOracle, @TeleConj o env.env S c i f) c.fields
    (fun i f h => teleBoundsP env S eI c G i f h)
  let ⟨T, hT⟩ ← atEnv (inferE eC.1 fuel [] (S.ruleType c))
  pure (sub, ⟨fun o => by
    obtain ⟨s, h1, h2⟩ := hu
    rw [eI.2] at h1 h2
    have hT' := hT o
    rw [eC.2] at hT'
    exact ⟨⟨s, u, h1 o, h2 o⟩, fun i A h => hF i A h o,
      fun i tele es h t T' hT'' => hR i _ h o tele es rfl t T' hT'', ⟨T.toExpr, hT'⟩⟩⟩)

/-! ## Assembling `IndOk` -/

/-- `IndSpec.Scoped` from its parts, the class conjunct vacuous. -/
theorem scoped_of {env : Env} {S : IndSpec} (hn : S.nest = none)
    (hP : ∀ i A, S.params[i]? = some A → Expr.Scoped env S.lparams (S.nP - 1 - i) A)
    (hI : ∀ t T, S.indices[t]? = some T → Expr.Scoped env S.lparams (S.nP + (S.nI - 1 - t)) T)
    (hS : S.sort.paramsIn S.lparams = true) (hC : ∀ c ∈ S.ctors, CtorScope env S c)
    (hL : S.large = true → S.elim ∉ S.lparams) (hD : S.lparams.Nodup) : S.Scoped env :=
  ⟨hP, hI, hS, hC, hL, hD, fun N hN => by rw [hn] at hN; cases hN⟩

/-- `IndOk` from `IndSpec.Ok`'s seven conjuncts, for a block with no
class. -/
theorem indOk_of [LevelOracle] {env : Env} {S : IndSpec} (hn : S.nest = none)
    (h1 : (S.name :: S.recName :: S.ctors.map (·.name)).Nodup)
    (h2 : ∀ m ∈ S.name :: S.recName :: S.ctors.map (·.name), env.find? m = none)
    (h3 : S.Scoped env) (h4 : ∃ T, Infer env [] S.indType T)
    (h5 : ∀ c ∈ S.ctors, CtorConj env S c)
    (h6 : S.large = true → ¬ S.NeverProp → S.ctors.length ≤ 1)
    (h7 : ∃ T, Infer (S.envCtors env) [] S.recType T) : IndOk env S := by
  unfold IndOk
  rw [hn]
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

end Induct

open Induct in
/-- **0.3.2's `indOk`** (`checker/Checker/Induct.lean` 342-399), returning
`IndOk env.env S` at every level oracle, for a block with no class: the
names distinct and fresh; the specification in scope; the size cap;
the former's type typed in `env`; per constructor its type's sort, every
field's sort with the bound and the subsingleton test, every reflexive
telescope, its rule's type; the large-elimination test; the recursor's
type; Lean's choice of the elimination level. 0.3.2's order and
messages throughout. -/
def checkIndOk (env : PEnv) (S : IndSpec) (hn : S.nest = none) :
    CM E (PLift (∀ o : LevelOracle, @IndOk o env.env S)) := do
  -- the block's names are distinct and fresh (O1, O2)
  let ⟨h1⟩ ← need (distinct (S.name :: S.recName :: S.ctors.map (·.name)))
    s!"the block {S.name} names one constant twice"
  let ⟨h2⟩ ← allMem (P := fun m => env.env.find? m = none) (S.name :: S.recName :: S.ctors.map (·.name))
    (fun m _ =>
      match env.isFresh m with
      | some h => pure h
      | none => reject s!"{m} is declared twice")
  -- `IndSpec.Scoped env` (O3)
  let ⟨hP⟩ ← allIdx (P := fun i A => Expr.Scoped env.env S.lparams (S.nP - 1 - i) A) S.params
    (fun i A _ => scopedOr env S.lparams (S.nP - 1 - i) A s!"a parameter of {S.name}")
  let ⟨hI⟩ ← allIdx (P := fun t T => Expr.Scoped env.env S.lparams (S.nP + (S.nI - 1 - t)) T) S.indices
    (fun t T _ => scopedOr env S.lparams (S.nP + (S.nI - 1 - t)) T s!"an index of {S.name}")
  let ⟨hS⟩ ← need (Level.declared S.lparams S.sort) s!"{S.name}'s sort uses an undeclared universe parameter"
  let ⟨hC⟩ ← allMem (P := fun c => CtorScope env.env S c) S.ctors (fun c _ => ctorScopeP env S c)
  let ⟨hL⟩ : PLift (S.large = true → S.elim ∉ S.lparams) ←
    if h : S.large = true ∧ S.elim ∈ S.lparams then
      reject s!"the recursor of {S.name} names its elimination level as one of {S.name}'s level parameters"
    else pure ⟨fun hl he => h ⟨hl, he⟩⟩
  let ⟨hD⟩ ← need (distinct S.lparams) "a universe parameter is named twice"
  unless specSizeOk S do decline s!"the specification of {S.name} is larger than the checker's cap"
  -- the generated type former's type has a type, in the environment as it stands (O4)
  let ⟨T4, hT4⟩ ← atEnv (inferE env fuel [] S.indType)
  let ⟨np, hnp⟩ ← levelLeP (.succ .zero) S.sort
  let eI : {E : PEnv // E.env = S.envInd env.env} := ⟨env.addInd S, env.addInd_env S⟩
  let eC : {E : PEnv // E.env = S.envCtors env.env} := ⟨PEnv.addCtorList S S.ctors eI.1, by
    rw [PEnv.addCtorList_env, eI.2]; rfl⟩
  -- each constructor (O5a-O5d)
  let (sub, ⟨hK⟩) ← allMemB (P := fun c => ∀ o : LevelOracle, @CtorConj o env.env S c) S.ctors
    (fun c _ => ctorStep env S eI eC np hnp c)
  -- a large eliminator on a block whose sort may be `Prop` has at most one constructor (O6)
  let ⟨h6⟩ : PLift (∀ o : LevelOracle, S.large = true → ¬ @IndSpec.NeverProp o S → S.ctors.length ≤ 1) ←
    if h : S.large = true ∧ np = false ∧ S.ctors.length > 1 then
      reject s!"{S.recName} eliminates into any sort, but {S.name} may be a proposition and has {S.ctors.length} constructors"
    else pure ⟨fun o hl hn' => by
      cases np with
      | true => exact absurd (hnp rfl o) hn'
      | false => exact Nat.not_lt.mp (fun hlt => h ⟨hl, rfl, hlt⟩)⟩
  -- the generated recursor's type has a type, in the environment holding the former and the
  -- constructors (O7)
  let ⟨T7, hT7⟩ ← atEnv (inferE eC.1 fuel [] S.recType)
  -- Lean's choice of the elimination level (`elim_only_at_universe_zero`): read by no derivation
  let leanLarge := np || S.ctors.isEmpty || (S.ctors.length == 1 && sub)
  unless S.large == leanLarge do
    reject s!"{S.recName} eliminates into {if S.large then "any sort" else "Prop only"}; Lean's kernel generates one that eliminates into {if leanLarge then "any sort" else "Prop only"}"
  pure ⟨fun o => by
    have h7 := hT7 o
    rw [eC.2] at h7
    exact indOk_of hn (distinct_nodup h1) h2 (scoped_of hn hP hI ((Level.declared_eq _ _).symm.trans hS) hC hL (distinct_nodup hD))
      ⟨T4.toExpr, hT4 o⟩ (fun c hc => hK c hc o) (h6 o) ⟨T7.toExpr, h7⟩⟩

end ProvedCore
