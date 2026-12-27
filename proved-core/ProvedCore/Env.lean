/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.1.0 (2026-11-29). Adapted from the small checker's
`checker/Checker/Core.lean` at commit a87db5ac1 (`Role`, `Entry`, `CEnv`).
-/
import Std.Data.HashMap
import Fragment.Decl
import ProvedCore.Basics
import ProvedCore.Numbers.More
import ProvedCore.RenameRules

/-!
# The environment

The judgements are about the fragment's environment (`Env.lean`): a list
of named `ConstInfo`s, read by `Env.find?`. Looking a name up in a list
is slow, so `PEnv` keeps the same constants in a hash map too, with the
invariant `inv` that the map and the list agree on every name. A lookup
reads the map and returns, with the entry, the fact about the list the
rules need. Each entry also carries two pieces of bookkeeping no rule
reads: what it is for (`Role`, used only to decide whether a failure is
a reject or a decline, and to decline without a check a declaration that
mentions a declined block's recursor) and its position (`order`, the
height lazy δ compares).
-/

namespace ProvedCore

open Fragment

inductive Role where
  /-- An accepted definition, stored as `ConstKind.defn v`: δ unfolds it. -/
  | defn
  /-- A theorem, stored as its statement, `ConstKind.assumed`. -/
  | thm
  /-- A type former of a block whose check was declined, taken as an
  assumption (`ConstKind.assumed`, a hole of `Modular.lean`). The
  record's own claims (`oneCtor`, the counts, the constructor list) are
  read only to decline more often. (0.3.2's `Role.assumedType`.) -/
  | assumedType (oneCtor : Bool) (numParams numIndices : Nat) (ctors : List Name)
  /-- A constructor of such a block, assumed (a hole). -/
  | assumedCtor (induct : Name) (numParams : Nat)
  /-- A recursor of such a block, assumed (a hole): it never fires, and
  a comparison that meets it applied to `arity` arguments declines. -/
  | assumedRec (arity : Nat)
  /-- A definition whose check was declined: its type a hole, its value
  never unfolded. -/
  | declined
  /-- A constant of an accepted inductive block, stored as the fragment
  generates it (`IndSpec.install`): the former (`ConstKind.induct`), a
  constructor (`ConstKind.ctor`) or the recursor (`ConstKind.recursor`). -/
  | block
  deriving Inhabited

/-- (0.8.0) A stored recursor's rule, with its right-hand side as the core's term. -/
structure TRule where
  rule : RecRule
  rhs : Tm
  h : rhs.toExpr = rule.rhs

/-- The rules of a stored recursor; none for anything else. -/
def rulesOf : ConstKind → List RecRule
  | .recursor _ _ _ _ rules => rules
  | _ => []

/-- A stored constant: con-leche's record of it (`info`, what the fragment's environment holds), the bookkeeping,
and (0.8.0) its type, value and rules' right-hand sides as the core's terms, each with its equation. -/
structure Entry where
  info : ConstInfo
  role : Role
  order : Nat
  ty : Tm
  hty : ty.toExpr = info.type
  val : Option Tm
  hval : val.map Tm.toExpr = info.kind.value?
  rules : List TRule
  hrules : rules.map TRule.rule = rulesOf info.kind
  /-- (0.19.0) How many `∀` the type begins with, and what follows them. No rule reads either (Guess.lean). -/
  pis : Nat
  out : Tm

/-- The rules with their right-hand sides converted. -/
def TRule.convList : (rs : List RecRule) → Squash ConvSt → {ts : List TRule // ts.map TRule.rule = rs} × Squash ConvSt
  | [], s => (⟨[], rfl⟩, s)
  | r :: rs, s =>
    let (t, s) := convGo r.rhs s
    let (ts, s) := TRule.convList rs s
    (⟨⟨r, t.1, t.2⟩ :: ts.1, by rw [List.map_cons, ts.2]⟩, s)

/-- The value of a definition, converted. -/
def convVal : (k : ConstKind) → Squash ConvSt → {o : Option Tm // o.map Tm.toExpr = k.value?} × Squash ConvSt
  | .defn v, s => let (t, s) := convGo v s; (⟨some t.1, congrArg some t.2⟩, s)
  | .induct _ _ _ _, s => (⟨none, rfl⟩, s)
  | .ctor _ _ _, s => (⟨none, rfl⟩, s)
  | .recursor _ _ _ _ _, s => (⟨none, rfl⟩, s)
  | .assumed, s => (⟨none, rfl⟩, s)

/-- An entry for `ci`, its terms converted with the pool `p`; and the pool after it. -/
def Entry.make (p : SPool) (ci : ConstInfo) (role : Role) (order : Nat) : {e : Entry // e.info = ci} × SPool :=
  let (t, s) := convGo ci.type p.start
  let (v, s) := convVal ci.kind s
  let (rs, s) := TRule.convList (rulesOf ci.kind) s
  (⟨⟨ci, role, order, t.1, t.2, v.1, v.2, rs.1, rs.2, (t.1.tailOf 0).1, (t.1.tailOf 0).2⟩, rfl⟩, SPool.stop s)

theorem filterMap_congr_mem {α β : Type} {f g : α → Option β} : ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h x List.mem_cons_self, filterMap_congr_mem fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- How many fields have an inductive hypothesis, in one pass: `recFields` finds each field of its list by going down it. -/
theorem recFields_length (c : CtorSpec) : c.recFields.length = c.fields.countP (·.isRec) := by
  unfold CtorSpec.recFields
  generalize c.fields = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.length_cons, List.range_succ, List.filterMap_append, List.length_append, List.countP_cons, ← ih]
    congr 1
    · congr 1
      refine filterMap_congr_mem fun k hk => ?_
      have hk := List.mem_range.1 hk
      have : l.length + 1 - 1 - k = (l.length - 1 - k) + 1 := by omega
      rw [this, List.getElem?_cons_succ]
    · simp only [List.filterMap_cons, List.filterMap_nil, Nat.add_sub_cancel, Nat.sub_self, List.getElem?_cons_zero]
      cases x.isRec <;> rfl

/-- (0.16.0) An entry of the table of structures: a type with one constructor, and what is asked of it again and again, counted once when it is stored. -/
structure Kept where
  S : IndSpec
  c : CtorSpec
  /-- How many fields; and how many of them have an inductive hypothesis. -/
  nF : Nat
  nR : Nat
  /-- May structure eta be for it: is it not a proposition as it is declared, and has it no recursive field? -/
  eta : Bool

/-- (0.15.0) What the table of structures says of an entry: `p` is a structure of the environment (`IsStructure`,
bounded-fragment/BoundedFragment/Eta/Projectors.lean) of the name `I`. (0.16.0: also one with a recursive field, and a proposition.) -/
structure StructIn (env : Env) (I : Name) (p : Kept) : Prop where
  name : p.S.name = I
  is : BoundedFragment.IsStructure env p.S p.c
  nF : p.nF = p.c.fields.length
  nR : p.nR = p.c.recFields.length

/-- A structure stays one when a constant of a new name is stored. -/
theorem StructIn.add {env : Env} {I : Name} {p : Kept} (h : StructIn env I p) {c : Name} (hc : env.find? c = none) (ci : ConstInfo) :
    StructIn (env.add c ci) I p :=
  have keep : ∀ {n : Name} {i : ConstInfo}, env.find? n = some i → (env.add c ci).find? n = some i := fun {n i} hn => by
    rw [Env.find?_add, ite_eq_right (fun e => by rw [e, hc] at hn; cases hn)]; exact hn
  ⟨h.name, { h.is with type := keep h.is.type, ctor := keep h.is.ctor, recursor := keep h.is.recursor }, h.nF, h.nR⟩

theorem Tm.closedAt_loose : ∀ (e : Tm) (k : Nat), e.loose ≤ k → e.toExpr.closedAt k = true
  | .bvar i, k, h => by
    simp only [Tm.loose] at h
    simp only [Tm.toExpr_bvar, Expr.closedAt, decide_eq_true_eq]; omega
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .app f a, k, h => by
    simp only [Tm.loose] at h
    simp only [Tm.toExpr_app, Expr.closedAt, closedAt_loose f k (by omega), closedAt_loose a k (by omega), Bool.and_self]
  | .lam A b, k, h => by
    simp only [Tm.loose] at h
    simp only [Tm.toExpr_lam, Expr.closedAt, closedAt_loose A k (by omega), closedAt_loose b (k + 1) (by omega), Bool.and_self]
  | .pi A b, k, h => by
    simp only [Tm.loose] at h
    simp only [Tm.toExpr_pi, Expr.closedAt, closedAt_loose A k (by omega), closedAt_loose b (k + 1) (by omega), Bool.and_self]
  | .letE T v b, k, h => by
    simp only [Tm.loose] at h
    simp only [Tm.toExpr_letE, Expr.closedAt, closedAt_loose T k (by omega), closedAt_loose v k (by omega),
      closedAt_loose b (k + 1) (by omega), Bool.and_self]

theorem rulesOf_eq (k : ConstKind) : rulesOf k = kindRules k := by cases k <;> rfl

/-- (0.19.0) Are the terms of an entry closed, and its rules those of its own constructors? Then its constant is a `ClosedConst`. -/
def Entry.closed? (e : Entry) : Option (PLift (ClosedConst e.info)) :=
  if h : e.ty.loose = 0 ∧ (∀ v ∈ e.val, v.loose = 0) ∧ ∀ r ∈ e.rules, r.rhs.loose = 0 ∧ r.rule.inst.isNone = true then
    some ⟨{
      type := by rw [← e.hty]; exact Tm.closedAt_loose _ 0 (Nat.le_of_eq h.1)
      value := fun v hv => by
        have h2 := e.hval
        rw [show e.info.kind.value? = some v from hv] at h2
        obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h2
        exact Tm.closedAt_loose _ 0 (Nat.le_of_eq (h.2.1 t ht))
      rules := fun r hr => by
        rw [← rulesOf_eq, ← e.hrules] at hr
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
        have h3 := h.2.2 t ht
        exact ⟨by rw [← t.h]; exact Tm.closedAt_loose _ 0 (Nat.le_of_eq h3.1), by simpa using h3.2⟩ }⟩
  else none

/-- The fragment's environment, indexed. -/
structure PEnv where
  env : Env
  map : Std.HashMap Name Entry
  size : Nat
  inv : ∀ c, (map[c]?).map Entry.info = env.find? c
  /-- (0.8.0) The pool of the stored constants' terms (`Tm.lean`). -/
  pool : SPool
  /-- (0.9.0) The operations on numbers of which `env` has what their lemmas ask, each with those facts about `env`
  (`NumEnv.checkAll`, `Numbers/More.lean`). Any other operation is not here, and is reduced as any definition. -/
  num : Numbers.NumEnv env
  /-- (0.15.0) The structures of `env`, for structure eta: from the name of a type to its block and its one constructor. A block is
  put here when it is stored (`PEnv.installInd`), if it has one constructor, no index and no nesting. -/
  structs : Std.HashMap Name Kept
  hstructs : ∀ (I : Name) (p : Kept), structs[I]? = some p → StructIn env I p
  /-- Has one of them that is not a proposition no field? No rule reads it (`etaUnit`, `StructEta.lean`). -/
  units : Bool
  /-- (0.19.0) Every stored constant's terms are closed, if it was found so of each (`Entry.closed?`): then what is asked of a term may be asked in the part of its context that it needs (Thin.lean). -/
  closed : Option (PLift (ClosedEnv env))

def PEnv.empty : PEnv where
  env := Env.empty
  map := {}
  size := 0
  inv := by intro c; simp
  pool := Squash.mk {}
  num := .none
  structs := {}
  hstructs := by intro I p h; simp at h
  units := false
  closed := some ⟨ClosedEnv.empty⟩

/-- (0.15.0) The table of structures after `c` is stored: as before when `c` is new. A name stored twice: empty. -/
def structsAfter {env : Env} (t : Std.HashMap Name Kept) (h : ∀ I p, t[I]? = some p → StructIn env I p) (c : Name)
    (ci : ConstInfo) (old : {o : Option ConstInfo // o = env.find? c}) :
    {t : Std.HashMap Name Kept // ∀ I p, t[I]? = some p → StructIn (env.add c ci) I p} :=
  match old with
  | ⟨none, ho⟩ => ⟨t, fun I p hp => (h I p hp).add ho.symm ci⟩
  | ⟨some _, _⟩ => ⟨{}, fun I p hp => by simp at hp⟩

/-- (0.9.0) What is known of the numbers after `c` is stored: asked again when `c` is a name that can complete an operation
(`NumEnv.triggers`), else as before, which needs `c` new. A name stored twice: nothing is known. `map` is the index after
`c` is stored. -/
def numAfter {env : Env} (N : Numbers.NumEnv env) (c : Name) (ci : ConstInfo) (map : Std.HashMap Name Entry)
    (inv : ∀ x, (map[x]?).map Entry.info = (env.add c ci).find? x) (old : {o : Option ConstInfo // o = env.find? c}) :
    Numbers.NumEnv (env.add c ci) :=
  if Numbers.NumEnv.triggers.contains c then .checkAll fun x => ⟨(map[x]?).map Entry.info, inv x⟩
  else match old with
    | ⟨none, h⟩ => N.mono (.add ci h.symm)
    | ⟨some _, _⟩ => .none

/-- `Env.add`, in both. -/
def PEnv.add (E : PEnv) (c : Name) (ci : ConstInfo) (role : Role) : PEnv :=
  let r := Entry.make E.pool ci role E.size
  let old : {o : Option ConstInfo // o = E.env.find? c} := ⟨(E.map[c]?).map Entry.info, E.inv c⟩
  let map := E.map.insert c r.1.1
  have inv : ∀ x, (map[x]?).map Entry.info = (E.env.add c ci).find? x := by
    intro x
    rw [Env.find?_add]
    by_cases h : x = c
    · subst h
      simp [map, r.1.2]
    · have h' : c ≠ x := Ne.symm h
      simp [map, Std.HashMap.getElem?_insert, h, h', E.inv x]
  { env := E.env.add c ci
    map
    size := E.size + 1
    inv
    pool := r.2
    num := numAfter E.num c ci map inv old
    structs := (structsAfter E.structs E.hstructs c ci old).1
    hstructs := (structsAfter E.structs E.hstructs c ci old).2
    units := E.units
    closed := match E.closed, r.1.1.closed? with
      | some ⟨h⟩, some ⟨h1⟩ => some ⟨h.add c (by rw [← r.1.2]; exact h1)⟩
      | _, _ => none }

/-- The entry at a name, with what it says about the list. -/
def PEnv.lookup (E : PEnv) (c : Name) : {o : Option Entry // o.map Entry.info = E.env.find? c} :=
  ⟨E.map[c]?, E.inv c⟩

/-- `Env.find?`, through the index. -/
def PEnv.find? (E : PEnv) (c : Name) : Option {e : Entry // E.env.find? c = some e.info} :=
  match E.lookup c with
  | ⟨some e, h⟩ => some ⟨e, h.symm⟩
  | ⟨none, _⟩ => none

/-- A fresh name, with the fact. -/
def PEnv.isFresh (E : PEnv) (c : Name) : Option (PLift (E.env.find? c = none)) :=
  match E.lookup c with
  | ⟨none, h⟩ => some ⟨h.symm⟩
  | ⟨some _, _⟩ => none

theorem isSome_of_map {o : Option Entry} {x : Option ConstInfo} (h : o.map Entry.info = x) :
    o.isSome = x.isSome := by
  rw [← h, Option.isSome_map]

theorem PEnv.isSome_lookup (E : PEnv) (c : Name) :
    (E.lookup c).1.isSome = (E.env.find? c).isSome :=
  isSome_of_map (E.lookup c).2

/-- The bookkeeping of a name, read by no rule. -/
def PEnv.role? (E : PEnv) (c : Name) : Option Entry := E.map[c]?

/-! ## Deciding `Expr.Scoped` on a shared term

`Expr.Scoped` is three tree walks (`closedAt`, `consts`, `lparamsIn`). A
term read from an export is a DAG: a subterm used twice is stored once
(a doubling tower `K e e`, con-leche's `tower_*` fixtures), and a tree
walk of it is exponential in its stored size. The proved core asks
`Expr.Scoped` of every type it stores as a hole (`Judged.hole`,
`addHoles`), so a theorem or block declined for running out of budget on
such a term never finished. `PEnv.scoped?` decides the same facts on the core's own term
of
the type (0.8.0; until 0.7.0 on con-leche's, with a memory of the 64
parts met last): that every variable has its binder is kept at each node
(`Tm.loose`), and whether the constants are stored and the level
parameters declared does not depend on the binders above, so `okGo` asks
it with a memory of the larger stored parts, each with its proof. It spends no work budget. Only a
success
is used, and it carries `Expr.Scoped`; the answers are those of the
three walks. -/

/-- What does not depend on the binders above: every constant stored, every level parameter one of `ps`. -/
structure PartOk (E : PEnv) (ps : List Name) (e : Expr) : Prop where
  consts : ∀ c ∈ e.consts, (E.env.find? c).isSome = true
  lparams : e.lparamsIn ps = true

theorem PartOk.app {E : PEnv} {ps : List Name} {f a : Expr} (h1 : PartOk E ps f) (h2 : PartOk E ps a) :
    PartOk E ps (.app f a) :=
  ⟨fun c hc => by
    simp only [Expr.consts, List.mem_append] at hc
    exact hc.elim (h1.consts c) (h2.consts c), by simp [Expr.lparamsIn, h1.lparams, h2.lparams]⟩

theorem PartOk.lam {E : PEnv} {ps : List Name} {f a : Expr} (h1 : PartOk E ps f) (h2 : PartOk E ps a) :
    PartOk E ps (.lam f a) :=
  ⟨fun c hc => by
    simp only [Expr.consts, List.mem_append] at hc
    exact hc.elim (h1.consts c) (h2.consts c), by simp [Expr.lparamsIn, h1.lparams, h2.lparams]⟩

theorem PartOk.pi {E : PEnv} {ps : List Name} {f a : Expr} (h1 : PartOk E ps f) (h2 : PartOk E ps a) :
    PartOk E ps (.pi f a) :=
  ⟨fun c hc => by
    simp only [Expr.consts, List.mem_append] at hc
    exact hc.elim (h1.consts c) (h2.consts c), by simp [Expr.lparamsIn, h1.lparams, h2.lparams]⟩

theorem PartOk.letE {E : PEnv} {ps : List Name} {T v b : Expr} (h1 : PartOk E ps T) (h2 : PartOk E ps v)
    (h3 : PartOk E ps b) : PartOk E ps (.letE T v b) :=
  ⟨fun c hc => by
    simp only [Expr.consts, List.mem_append] at hc
    exact hc.elim (fun h => h.elim (h1.consts c) (h2.consts c)) (h3.consts c), by
      simp [Expr.lparamsIn, h1.lparams, h2.lparams, h3.lparams]⟩

/-- The parts found in order, each with its proof, by hash; and the levels' parts met, by address. -/
structure OkParts (E : PEnv) {ps : List Name} (P : ParamSet ps) where
  parts : Std.HashMap UInt64 (List {t : Tm // PartOk E ps t.toExpr}) := {}
  levels : LMem (Level.declaredAlg P) := LMem.none _

def findOk {E : PEnv} {ps : List Name} (e : Tm) : List {t : Tm // PartOk E ps t.toExpr} →
    Option (PLift (PartOk E ps e.toExpr))
  | [] => none
  | x :: xs => match tmDec x.1 e with
    | .isTrue h => some ⟨h ▸ x.2⟩
    | .isFalse _ => findOk e xs

abbrev OkRes (E : PEnv) {ps : List Name} (P : ParamSet ps) (e : Tm) := Option (PLift (PartOk E ps e.toExpr)) × OkParts E P

/-- `k`'s answer for `e`, unless `e` was found in order before. A small `e` is asked again. -/
@[inline] def okMemo {E : PEnv} {ps : List Name} {P : ParamSet ps} (e : Tm) (c : OkParts E P) (k : OkParts E P → OkRes E P e) :
    OkRes E P e :=
  if !e.worthTable then k c else
  match findOk e (c.parts.getD e.hcode []) with
  | some h => (some h, c)
  | none => match k c with
    | (some h, c) => (some h, { c with parts := c.parts.insert e.hcode (⟨e, h.down⟩ :: c.parts.getD e.hcode []) })
    | (none, c) => (none, c)

/-- Every part in order? The first that is not ends the walk. -/
def okGo (E : PEnv) {ps : List Name} (P : ParamSet ps) : (e : Tm) → OkParts E P → OkRes E P e
  | .bvar _, c => (some ⟨⟨by simp, rfl⟩⟩, c)
  | .sort u, c =>
    let (b, k) := Level.declaredGo P u c.levels
    let c := { c with levels := k }
    if h : b.1 = true then
      (some ⟨⟨by simp, b.2.symm.trans h⟩⟩, c)
    else (none, c)
  | .const n ls, c => okMemo (.const n ls) c fun c =>
    let (b, k) := Level.allDeclaredGo P ls c.levels
    let c := { c with levels := k }
    if h : (E.lookup n).1.isSome = true ∧ b.1 = true then
      (some ⟨⟨fun c hc => by
        simp only [Tm.toExpr_const, Expr.consts, List.mem_singleton] at hc
        subst hc
        simpa [PEnv.isSome_lookup] using h.1, by
        have h2 := h.2
        rw [b.2] at h2
        exact h2⟩⟩, c)
    else (none, c)
  | .app f a, c => okMemo (.app f a) c fun c =>
    match okGo E P f c with
    | (none, c) => (none, c)
    | (some h1, c) => match okGo E P a c with
      | (none, c) => (none, c)
      | (some h2, c) => (some ⟨h1.down.app h2.down⟩, c)
  | .lam A b, c => okMemo (.lam A b) c fun c =>
    match okGo E P A c with
    | (none, c) => (none, c)
    | (some h1, c) => match okGo E P b c with
      | (none, c) => (none, c)
      | (some h2, c) => (some ⟨h1.down.lam h2.down⟩, c)
  | .pi A B, c => okMemo (.pi A B) c fun c =>
    match okGo E P A c with
    | (none, c) => (none, c)
    | (some h1, c) => match okGo E P B c with
      | (none, c) => (none, c)
      | (some h2, c) => (some ⟨h1.down.pi h2.down⟩, c)
  | .letE T v b, c => okMemo (.letE T v b) c fun c =>
    match okGo E P T c with
    | (none, c) => (none, c)
    | (some h1, c) => match okGo E P v c with
      | (none, c) => (none, c)
      | (some h2, c) => match okGo E P b c with
        | (none, c) => (none, c)
        | (some h3, c) => (some ⟨h1.down.letE h2.down h3.down⟩, c)

/-- A term in scope (`Expr.Scoped`, `Decl.lean`): closed, its constants
stored, its level parameters declared. What a hole needs. -/
def PEnv.scoped? (E : PEnv) (ps : List Name) (k : Nat) (T : Expr) :
    Option (PLift (Expr.Scoped E.env ps k T)) :=
  let t := toTm E.pool T
  if hk : t.1.loose ≤ k then
    match (okGo E (ParamSet.make ps) t.1 {}).1 with
    | some ⟨h⟩ => some ⟨by
        have h1 := t.1.closedAt_loose k hk
        rw [t.2] at h h1
        exact ⟨h1, h.consts, h.lparams⟩⟩
    | none => none
  else none

def distinct : List Name → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinct xs

theorem distinct_iff : ∀ {xs : List Name}, distinct xs = true ↔ xs.Nodup
  | [] => by simp [distinct]
  | x :: xs => by simp [distinct, distinct_iff (xs := xs)]

theorem distinct_nodup {xs : List Name} (h : distinct xs = true) : xs.Nodup := distinct_iff.mp h

/-- `distinct`; more than sixteen names in one pass, with a table (`distinctGo`). -/
def distinctFast (xs : List Name) : Bool := if xs.length ≤ 16 then distinctShort xs else distinctGo xs {}
where
  distinctShort : List Name → Bool
    | [] => true
    | x :: xs => !xs.contains x && distinctShort xs

/-- (0.8.2) What the compiled program runs for `distinct`, which compares each name with all those after it: Lean's compiler
puts one for the other only with this proof. -/
@[csimp] theorem distinct_eq : @distinct = @distinctFast := by
  funext xs
  have h : ∀ xs : List Name, distinctFast.distinctShort xs = distinct xs := fun xs => by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [distinct, distinctFast.distinctShort, ih]
  unfold distinctFast
  split
  · exact (h xs).symm
  · exact Bool.eq_iff_iff.mpr (distinct_iff.trans ((distinctGo_iff xs {}).trans ⟨fun h => h.1, fun h => ⟨h, fun _ _ => by simp⟩⟩).symm)

/-! ## Installing an accepted inductive block

The fragment stores a block (`IndSpec.install`, `Decl.lean`) as the
former, then each constructor in order, then the recursor; for a block
with no nesting that is `(S.envCtors env).add S.recName S.recInfo`, with
`envCtors` the constructor fold over `envInd`. The same steps through
`PEnv.add` keep the index, and the environment they build is the
fragment's, by the three equations below. `Env.add` asks no freshness:
the facts that the names are new are `IndOk`'s conjunct O2, which the
block check proves; nothing here needs them. -/

/-- The former, `IndSpec.envInd`. -/
def PEnv.addInd (E : PEnv) (S : IndSpec) : PEnv := E.add S.name S.indInfo .block

theorem PEnv.addInd_env (E : PEnv) (S : IndSpec) : (E.addInd S).env = S.envInd E.env := rfl

/-- The constructor fold of `IndSpec.envCtors`, from any start. -/
def PEnv.addCtorList (S : IndSpec) (cs : List CtorSpec) (E : PEnv) : PEnv :=
  cs.foldl (fun E c => E.add c.name (S.ctorInfo c) .block) E

theorem PEnv.addCtorList_env (S : IndSpec) : ∀ (cs : List CtorSpec) (E : PEnv),
    (PEnv.addCtorList S cs E).env = cs.foldl (fun e c => e.add c.name (S.ctorInfo c)) E.env
  | [], _ => rfl
  | c :: cs, E => by
    simp only [PEnv.addCtorList, List.foldl_cons]
    exact PEnv.addCtorList_env S cs (E.add c.name (S.ctorInfo c) .block)

/-- The former and the constructors, `IndSpec.envCtors`. -/
def PEnv.addCtors (E : PEnv) (S : IndSpec) : PEnv := PEnv.addCtorList S S.ctors (E.addInd S)

theorem PEnv.addCtors_env (E : PEnv) (S : IndSpec) : (E.addCtors S).env = S.envCtors E.env :=
  PEnv.addCtorList_env S S.ctors (E.addInd S)

/-- (0.15.0) The block `S`, just stored, put in the table of structures, if it is one.
What the environment stores for the block is not looked at, it is known (`h2`): a comparison would go through every level of the block as a tree, with no budget. -/
def PEnv.keepStruct (E : PEnv) (S : IndSpec) (h : E.env.find? S.recName = some S.recInfo)
    (h2 : ∀ c, S.ctors = [c] → S.name ≠ c.name → S.name ≠ S.recName → c.name ≠ S.recName → E.env.find? S.name = some S.indInfo ∧ E.env.find? c.name = some (S.ctorInfo c)) : PEnv :=
  match hc : S.ctors with
  | [c] =>
    if hs : S.indices = [] ∧ S.nest = none ∧ S.name ≠ c.name ∧ S.name ≠ S.recName ∧ c.name ≠ S.recName then
      let nR := c.fields.countP (·.isRec)
      { E with
        structs := E.structs.insert S.name ⟨S, c, c.fields.length, nR, S.sort != .zero && nR == 0⟩
        units := E.units || (c.fields.isEmpty && S.sort != .zero)
        hstructs := fun I p hp => by
          have h3 := h2 c hc hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2
          rw [Std.HashMap.getElem?_insert] at hp
          split at hp
          next hI =>
            cases hp
            exact ⟨by simpa using hI, ⟨h3.1, h3.2, h, hc, hs.1, hs.2.1⟩, rfl, (recFields_length c).symm⟩
          next => exact E.hstructs I p hp }
    else E
  | _ => E

/-- What is stored for a block with one constructor, when its three names differ. -/
theorem PEnv.installInd_finds (E : PEnv) (S : IndSpec) (c : CtorSpec) (hc : S.ctors = [c]) (h1 : S.name ≠ c.name) (h2 : S.name ≠ S.recName) (h3 : c.name ≠ S.recName) :
    ((E.addCtors S).add S.recName S.recInfo .block).env.find? S.name = some S.indInfo ∧ ((E.addCtors S).add S.recName S.recInfo .block).env.find? c.name = some (S.ctorInfo c) := by
  have h4 : (E.addCtors S).env = ((E.env.add S.name S.indInfo).add c.name (S.ctorInfo c)) := by rw [PEnv.addCtors_env, IndSpec.envCtors, hc]; rfl
  simp only [PEnv.add, h4, Env.find?_add]
  simp [h1, h2, h3]

/-- The whole block: former, constructors, recursor (`IndSpec.install`
for a block with no nesting). -/
def PEnv.installInd (E : PEnv) (S : IndSpec) : PEnv :=
  ((E.addCtors S).add S.recName S.recInfo .block).keepStruct S (by rw [PEnv.add, Env.find?_add, ite_eq_left rfl]) (E.installInd_finds S)

theorem PEnv.keepStruct_env (E : PEnv) (S : IndSpec) (h : E.env.find? S.recName = some S.recInfo) (h2) : (E.keepStruct S h h2).env = E.env := by
  unfold PEnv.keepStruct
  split
  · split <;> rfl
  · rfl

theorem PEnv.installInd_env (E : PEnv) (S : IndSpec) (h : S.nest = none) :
    (E.installInd S).env = S.install E.env := by
  have hi : S.install E.env = (S.envCtors E.env).add S.recName S.recInfo := by
    simp only [IndSpec.install, h]
  rw [hi, ← PEnv.addCtors_env]
  exact PEnv.keepStruct_env _ _ _ _

end ProvedCore
