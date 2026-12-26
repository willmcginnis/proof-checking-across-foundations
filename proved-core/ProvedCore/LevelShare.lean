/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.8.2 (2026-12-23; first in 0.8.1): universe levels with a hash, and walks that remember the larger stored parts.
-/
import Std.Data.HashMap
import Std.Data.HashSet
import Fragment.Level
import Fragment.Scope

/-!
# The core's levels

A level is stored once for each part it repeats: `max l l`, forty times over, is forty objects and a tree of 2^40
nodes. So a walk that follows it as a tree does not end, and such a level comes from a file that names it once for
each line, or from the sort of a tower of function types (`Infer.pi` gives `imax u v`).

`Lev` is con-leche's level (`Fragment.Level`) with three values worked out from its parts' when it is made: a hash of the
whole level, whether a parameter occurs, and its size as a tree, up to 2^20 nodes. Making a level from its parts, the hash
of a term with a level in it, and "no parameter occurs" are then one step each. (0.8.1 worked the hash out at every node
of a term, of the first ten layers of a level of 1000 nodes or more: many different terms had one hash, and each new one
was compared with all of them.) `Lev.l` is the level itself, and two `Lev` with one level are equal (`Lev.ext`).

The walks that are left follow a small part as a tree and remember a larger one by its address (`withPtrAddr`, Lean
core's, which asks for a proof that the address does not matter: the answer's type has one element, and the memory is
under `Squash`), each proved equal to the plain function: `Lev.ofLevel` (con-leche's level as the core's), `Lev.instGo`
(parameters replaced), `Level.declaredGo` (every parameter is declared). Each takes the memory and hands it on, so
several levels walked with one memory go through a larger part that they share once. The comparisons `≤` and `=` between levels
(`LevelDefs.lean`) walk both as trees, and are charged to the work budget before they run (`chargeLevels`, `Basics.lean`).
-/

namespace ProvedCore

open Fragment

/-- What is left of an allowance of nodes after `l`, walked as a tree: `0` when `l` has as many nodes as were allowed,
or more. It stops there. -/
def Level.room : Level → Nat → Nat
  | _, 0 => 0
  | .succ l, n + 1 => room l n
  | .max a b, n + 1 => room b (room a n)
  | .imax a b, n + 1 => room b (room a n)
  | _, n + 1 => n

/-! ## A value for each part -/

/-- What to do at each constructor. -/
structure LAlg (β : Type) where
  zero : β
  succ : β → β
  max : β → β → β
  imax : β → β → β
  param : Name → β

/-- The value of a level, walked as a tree. -/
def LAlg.fold {β : Type} (A : LAlg β) : Level → β
  | .zero => A.zero
  | .succ l => A.succ (fold A l)
  | .max a b => A.max (fold A a) (fold A b)
  | .imax a b => A.imax (fold A a) (fold A b)
  | .param n => A.param n

/-- A part met before, with its value. -/
structure LSeen {β : Type} (A : LAlg β) where
  l : Level
  b : β
  h : b = A.fold l

/-- The parts met, by address, where no proof can look into it. -/
abbrev LMem {β : Type} (A : LAlg β) := Squash (Std.HashMap USize (LSeen A))

def LMem.none {β : Type} (A : LAlg β) : LMem A := Squash.mk {}

/-- The value, and the memory. -/
abbrev LRes {β : Type} (A : LAlg β) (l : Level) := {b : β // b = A.fold l} × LMem A

instance {β : Type} (A : LAlg β) (l : Level) : Subsingleton (LRes A l) :=
  ⟨fun ⟨a, s⟩ ⟨b, t⟩ => by
    have h1 : a = b := Subtype.ext (a.2.trans b.2.symm)
    have h2 : s = t := Subsingleton.elim s t
    rw [h1, h2]⟩

/-- `k`'s value for `l`, unless `l` was met before. A part of fewer than eight nodes is walked again. -/
@[inline] def LAlg.memo {β : Type} (A : LAlg β) (l : Level) (s : LMem A) (k : LMem A → LRes A l) : LRes A l :=
  if Level.room l 8 > 0 then k s else
  withPtrAddr l (fun u =>
    s.lift (fun m =>
      match m[u]? with
      | some c =>
        -- the part at an address is kept, so its address is not given to another
        if h : withPtrEq c.l l (fun _ => decide (c.l = l)) (fun h => by simp [h]) = true then
          (⟨c.b, c.h.trans (congrArg A.fold (of_decide_eq_true (by simpa [withPtrEq] using h)))⟩, Squash.mk m)
        else k (Squash.mk m)
      | none =>
        let (r, s') := k (Squash.mk m)
        s'.lift (fun m' => (r, Squash.mk (m'.insert u ⟨l, r.1, r.2⟩)))))
    (fun _ _ => Subsingleton.elim _ _)

/-- The value, the stored parts of eight nodes or more remembered in the memory it hands on. -/
def LAlg.go {β : Type} (A : LAlg β) : (l : Level) → LMem A → LRes A l
  | .zero, s => (⟨A.zero, rfl⟩, s)
  | .param n, s => (⟨A.param n, rfl⟩, s)
  | .succ a, s => A.memo (.succ a) s fun s =>
    let (x, s) := go A a s
    (⟨A.succ x.1, by rw [x.2]; rfl⟩, s)
  | .max a b, s => A.memo (.max a b) s fun s =>
    let (x, s) := go A a s
    let (y, s) := go A b s
    (⟨A.max x.1 y.1, by rw [x.2, y.2]; rfl⟩, s)
  | .imax a b, s => A.memo (.imax a b) s fun s =>
    let (x, s) := go A a s
    let (y, s) := go A b s
    (⟨A.imax x.1 y.1, by rw [x.2, y.2]; rfl⟩, s)

/-! ## The core's levels -/

/-- What is kept with a level. -/
structure LSum where
  /-- A hash of the whole level. Proofs use it in one way: levels with different hashes are different. -/
  code : UInt64
  /-- No level parameter occurs. -/
  noPar : Bool
  /-- How many nodes, as a tree, up to `Lev.big`. Levels of different sizes are different (`levDec`); else only costs are read off it. -/
  size : Nat

/-- Sizes are counted up to this. -/
def Lev.big : Nat := 1048576

/-- The three values, from the parts'. -/
def LSum.alg : LAlg LSum where
  zero := ⟨3, true, 1⟩
  succ a := ⟨mixHash 5 a.code, a.noPar, min Lev.big (a.size + 1)⟩
  max a b := ⟨mixHash 7 (mixHash a.code b.code), a.noPar && b.noPar, min Lev.big (a.size + b.size + 1)⟩
  imax a b := ⟨mixHash 9 (mixHash a.code b.code), a.noPar && b.noPar, min Lev.big (a.size + b.size + 1)⟩
  param n := ⟨mixHash 11 (hash n), false, 1⟩

/-- **A level of the core**: con-leche's, with the three values, worked out when it is made. -/
structure Lev where
  l : Level
  s : LSum
  ok : s = LSum.alg.fold l

theorem Lev.ext {u v : Lev} (h : u.l = v.l) : u = v := by
  obtain ⟨l, s, hs⟩ := u
  obtain ⟨l', s', hs'⟩ := v
  simp only at h
  subst h
  subst hs
  subst hs'
  rfl

@[inline] def Lev.size (u : Lev) : Nat := u.s.size
@[inline] def Lev.code (u : Lev) : UInt64 := u.s.code
@[inline] def Lev.noPar (u : Lev) : Bool := u.s.noPar

def Lev.zero : Lev := ⟨.zero, LSum.alg.zero, rfl⟩
def Lev.succ (a : Lev) : Lev := ⟨.succ a.l, LSum.alg.succ a.s, by rw [a.ok]; rfl⟩
def Lev.max (a b : Lev) : Lev := ⟨.max a.l b.l, LSum.alg.max a.s b.s, by rw [a.ok, b.ok]; rfl⟩
def Lev.imax (a b : Lev) : Lev := ⟨.imax a.l b.l, LSum.alg.imax a.s b.s, by rw [a.ok, b.ok]; rfl⟩
def Lev.param (n : Name) : Lev := ⟨.param n, LSum.alg.param n, rfl⟩

instance : Inhabited Lev := ⟨Lev.zero⟩

@[simp] theorem Lev.l_zero : Lev.zero.l = .zero := rfl
@[simp] theorem Lev.l_succ (a : Lev) : (Lev.succ a).l = .succ a.l := rfl
@[simp] theorem Lev.l_max (a b : Lev) : (Lev.max a b).l = .max a.l b.l := rfl
@[simp] theorem Lev.l_imax (a b : Lev) : (Lev.imax a b).l = .imax a.l b.l := rfl
@[simp] theorem Lev.l_param (n : Name) : (Lev.param n).l = .param n := rfl

/-- con-leche's levels of the core's. -/
abbrev lvs (us : List Lev) : List Level := us.map Lev.l

/-- The core's level, built part by part. -/
def Lev.alg : LAlg Lev := ⟨Lev.zero, Lev.succ, Lev.max, Lev.imax, Lev.param⟩

theorem Lev.alg_fold : ∀ l : Level, (Lev.alg.fold l).l = l
  | .zero => rfl
  | .succ l => congrArg Level.succ (alg_fold l)
  | .max a b => by
    show Level.max (Lev.alg.fold a).l (Lev.alg.fold b).l = _
    rw [alg_fold a, alg_fold b]
  | .imax a b => by
    show Level.imax (Lev.alg.fold a).l (Lev.alg.fold b).l = _
    rw [alg_fold a, alg_fold b]
  | .param _ => rfl

/-- con-leche's level as the core's, with a memory of the parts met. -/
def Lev.ofLevelGo (l : Level) (s : LMem Lev.alg) : {u : Lev // u.l = l} × LMem Lev.alg :=
  let (u, s) := Lev.alg.go l s
  (⟨u.1, by rw [u.2]; exact alg_fold l⟩, s)

/-- con-leche's level as the core's, its larger stored parts remembered. -/
def Lev.ofLevel (l : Level) : {u : Lev // u.l = l} := (Lev.ofLevelGo l (LMem.none _)).1

/-- Several, with one memory. -/
def Lev.ofLevelsGo : (ls : List Level) → LMem Lev.alg → {us : List Lev // lvs us = ls} × LMem Lev.alg
  | [], s => (⟨[], rfl⟩, s)
  | l :: ls, s =>
    let (u, s) := Lev.ofLevelGo l s
    let (us, s) := Lev.ofLevelsGo ls s
    (⟨u.1 :: us.1, by
      show u.1.l :: lvs us.1 = l :: ls
      rw [u.2, us.2]⟩, s)

/-! ## No parameter -/

theorem Level.subst_noParTree (ps : List Name) (ls : List Level) :
    ∀ l : Level, (LSum.alg.fold l).noPar = true → l.subst ps ls = l
  | .zero, _ => rfl
  | .succ l, h => congrArg Level.succ (subst_noParTree ps ls l h)
  | .max a b, h => by
    have h : ((LSum.alg.fold a).noPar && (LSum.alg.fold b).noPar) = true := h
    rw [Bool.and_eq_true] at h
    simp only [Fragment.Level.subst, subst_noParTree ps ls a h.1, subst_noParTree ps ls b h.2]
  | .imax a b, h => by
    have h : ((LSum.alg.fold a).noPar && (LSum.alg.fold b).noPar) = true := h
    rw [Bool.and_eq_true] at h
    simp only [Fragment.Level.subst, subst_noParTree ps ls a h.1, subst_noParTree ps ls b h.2]
  | .param _, h => absurd h Bool.false_ne_true

theorem Lev.subst_noPar (ps : List Name) (ls : List Level) (u : Lev) (h : u.noPar = true) : u.l.subst ps ls = u.l :=
  Level.subst_noParTree ps ls u.l (by rw [← u.ok]; exact h)

theorem Level.paramsIn_noParTree (ps : List Name) : ∀ l : Level, (LSum.alg.fold l).noPar = true → l.paramsIn ps = true
  | .zero, _ => rfl
  | .succ l, h => paramsIn_noParTree ps l h
  | .max a b, h => by
    have h : ((LSum.alg.fold a).noPar && (LSum.alg.fold b).noPar) = true := h
    rw [Bool.and_eq_true] at h
    simp only [Fragment.Level.paramsIn, paramsIn_noParTree ps a h.1, paramsIn_noParTree ps b h.2, Bool.and_self]
  | .imax a b, h => by
    have h : ((LSum.alg.fold a).noPar && (LSum.alg.fold b).noPar) = true := h
    rw [Bool.and_eq_true] at h
    simp only [Fragment.Level.paramsIn, paramsIn_noParTree ps a h.1, paramsIn_noParTree ps b h.2, Bool.and_self]
  | .param _, h => absurd h Bool.false_ne_true

theorem Lev.paramsIn_noPar (ps : List Name) (u : Lev) (h : u.noPar = true) : u.l.paramsIn ps = true :=
  Level.paramsIn_noParTree ps u.l (by rw [← u.ok]; exact h)

/-! ## The parameters of a declaration, indexed

A name is looked for among a declaration's parameters at every parameter of every level: in the list when there are at most
eight (which Lean's kernel can run), else in a table made once for the walk. -/

/-- Is a name among `ps`? -/
structure ParamSet (ps : List Name) where
  has : Name → Bool
  h : ∀ n, has n = ps.contains n

def ParamSet.make (ps : List Name) : ParamSet ps :=
  if ps.length ≤ 8 then ⟨fun n => ps.contains n, fun _ => rfl⟩ else
    let t := Std.HashSet.ofList ps
    ⟨fun n => t.contains n, fun _ => Std.HashSet.contains_ofList⟩

/-- No name twice. -/
def distinctGo : List Name → Std.HashSet Name → Bool
  | [], _ => true
  | p :: ps, s => !s.contains p && distinctGo ps (s.insert p)

theorem distinctGo_iff : ∀ (ps : List Name) (s : Std.HashSet Name), distinctGo ps s = true ↔
    ps.Nodup ∧ ∀ p ∈ ps, s.contains p = false
  | [], _ => by simp [distinctGo]
  | p :: ps, s => by
    rw [distinctGo, Bool.and_eq_true, Bool.not_eq_true', distinctGo_iff ps (s.insert p), List.nodup_cons]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨fun hp => ?_, h2⟩, fun q hq => ?_⟩
      · have := h3 p hp
        simp at this
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact h1
        · have := h3 q hq
          rw [Std.HashSet.contains_insert, Bool.or_eq_false_iff] at this
          exact this.2
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h3 p (by simp), h2, fun q hq => ?_⟩
      rw [Std.HashSet.contains_insert, Bool.or_eq_false_iff]
      exact ⟨beq_eq_false_iff_ne.mpr fun h => h1 (h ▸ hq), h3 q (by simp [hq])⟩

/-- What a use of a constant puts for its parameters `ps`: `ls`, by position. -/
structure ParamMap (ps : List Name) (ls : List Lev) where
  get : Name → Lev
  h : ∀ n, (get n).l = Fragment.Level.lookupLevel ps (lvs ls) n

def ParamMap.list (ps : List Name) (ls : List Lev) (n : Name) : Lev :=
  match ps, ls with
  | p :: ps, l :: ls => if n = p then l else ParamMap.list ps ls n
  | _, _ => .param n

theorem ParamMap.list_l : ∀ (ps : List Name) (ls : List Lev) (n : Name),
    (ParamMap.list ps ls n).l = Fragment.Level.lookupLevel ps (lvs ls) n
  | [], ls, n => by cases ls <;> rfl
  | _ :: _, [], n => rfl
  | p :: ps, l :: ls, n => by
    unfold ParamMap.list Fragment.Level.lookupLevel
    show _ = match List.lookup n ((p, l.l) :: ps.zip (lvs ls)) with | some l => l | none => Level.param n
    rw [List.lookup_cons]
    by_cases h : n = p
    · subst h; simp
    · have h' : (n == p) = false := beq_eq_false_iff_ne.mpr h
      rw [ite_eq_right h, h', ParamMap.list_l ps ls n]
      rfl

def ParamMap.table : List Name → List Lev → Std.HashMap Name Lev
  | p :: ps, l :: ls => (ParamMap.table ps ls).insert p l
  | _, _ => {}

theorem ParamMap.table_get : ∀ (ps : List Name) (ls : List Lev) (n : Name),
    ((ParamMap.table ps ls)[n]?).getD (.param n) = ParamMap.list ps ls n
  | [], ls, n => by cases ls <;> simp [ParamMap.table, ParamMap.list]
  | _ :: _, [], n => by simp [ParamMap.table, ParamMap.list]
  | p :: ps, l :: ls, n => by
    unfold ParamMap.table ParamMap.list
    rw [Std.HashMap.getElem?_insert]
    by_cases h : n = p
    · subst h; simp
    · have h' : (p == n) = false := by simpa using Ne.symm h
      rw [h', ite_eq_right h]
      exact ParamMap.table_get ps ls n

def ParamMap.make (ps : List Name) (ls : List Lev) : ParamMap ps ls :=
  if ps.length ≤ 8 then ⟨ParamMap.list ps ls, ParamMap.list_l ps ls⟩ else
    let t := ParamMap.table ps ls
    ⟨fun n => (t[n]?).getD (.param n), fun n => by rw [ParamMap.table_get]; exact ParamMap.list_l ps ls n⟩

/-! ## Parameters declared, parameters replaced -/

def Level.declaredAlg {ps : List Name} (P : ParamSet ps) : LAlg Bool := ⟨true, id, (· && ·), (· && ·), P.has⟩

theorem Level.declaredAlg_fold {ps : List Name} (P : ParamSet ps) : ∀ l : Level, (declaredAlg P).fold l = l.paramsIn ps
  | .zero => rfl
  | .succ l => declaredAlg_fold P l
  | .max a b => by
    show ((declaredAlg P).fold a && (declaredAlg P).fold b) = _
    rw [declaredAlg_fold P a, declaredAlg_fold P b]; rfl
  | .imax a b => by
    show ((declaredAlg P).fold a && (declaredAlg P).fold b) = _
    rw [declaredAlg_fold P a, declaredAlg_fold P b]; rfl
  | .param n => P.h n

/-- `Level.paramsIn ps`: every parameter is one of `ps`. A level without parameters is not walked. -/
def Level.declaredGo {ps : List Name} (P : ParamSet ps) (u : Lev) (s : LMem (declaredAlg P)) :
    {b : Bool // b = u.l.paramsIn ps} × LMem (declaredAlg P) :=
  if h : u.noPar = true then (⟨true, (u.paramsIn_noPar ps h).symm⟩, s) else
    let (b, s) := (declaredAlg P).go u.l s
    (⟨b.1, by rw [b.2]; exact declaredAlg_fold P u.l⟩, s)

/-- The same of each of several. -/
def Level.allDeclaredGo {ps : List Name} (P : ParamSet ps) : (us : List Lev) → LMem (declaredAlg P) →
    {b : Bool // b = (lvs us).all (·.paramsIn ps)} × LMem (declaredAlg P)
  | [], s => (⟨true, rfl⟩, s)
  | u :: us, s =>
    let (a, s) := declaredGo P u s
    let (b, s) := allDeclaredGo P us s
    (⟨a.1 && b.1, by rw [a.2, b.2]; rfl⟩, s)

/-- For one level. -/
def Level.declared (ps : List Name) (l : Level) : Bool :=
  let P := ParamSet.make ps
  ((declaredAlg P).go l (LMem.none _)).1.1

theorem Level.declared_eq (ps : List Name) (l : Level) : declared ps l = l.paramsIn ps := by
  unfold declared
  exact ((declaredAlg (ParamSet.make ps)).go l (LMem.none _)).1.2.trans (declaredAlg_fold _ l)

def Lev.instAlg {ps : List Name} {ls : List Lev} (M : ParamMap ps ls) : LAlg Lev := ⟨.zero, .succ, .max, .imax, M.get⟩

theorem Lev.instAlg_fold {ps : List Name} {ls : List Lev} (M : ParamMap ps ls) :
    ∀ l : Level, ((instAlg M).fold l).l = l.subst ps (lvs ls)
  | .zero => rfl
  | .succ l => congrArg Level.succ (instAlg_fold M l)
  | .max a b => by
    show Level.max ((instAlg M).fold a).l ((instAlg M).fold b).l = _
    rw [instAlg_fold M a, instAlg_fold M b]; rfl
  | .imax a b => by
    show Level.imax ((instAlg M).fold a).l ((instAlg M).fold b).l = _
    rw [instAlg_fold M a, instAlg_fold M b]; rfl
  | .param n => M.h n

/-- `Level.subst ps ls`; what the level shares, the result shares. A level without parameters is not walked. -/
def Lev.instGo {ps : List Name} {ls : List Lev} (M : ParamMap ps ls) (u : Lev) (s : LMem (instAlg M)) :
    {v : Lev // v.l = u.l.subst ps (lvs ls)} × LMem (instAlg M) :=
  if h : u.noPar = true then (⟨u, (u.subst_noPar ps _ h).symm⟩, s) else
    let (v, s) := (instAlg M).go u.l s
    (⟨v.1, by rw [v.2]; exact instAlg_fold M u.l⟩, s)

/-- The same of each of several. -/
def Lev.instsGo {ps : List Name} {ls : List Lev} (M : ParamMap ps ls) : (us : List Lev) → LMem (instAlg M) →
    {vs : List Lev // lvs vs = (lvs us).map (Fragment.Level.subst ps (lvs ls))} × LMem (instAlg M)
  | [], s => (⟨[], rfl⟩, s)
  | u :: us, s =>
    let (v, s) := instGo M u s
    let (vs, s) := instsGo M us s
    (⟨v.1 :: vs.1, by
      show v.1.l :: lvs vs.1 = _
      rw [v.2, vs.2]; rfl⟩, s)

/-! ## Equality -/

/-- Part by part, a pair of one object at once. A tree walk of two equal levels that share no object, so only for small
ones, and for two of one pool (`levelFar`), where equal parts are one object and it follows one path. -/
def levelWalk : (a b : Level) → Decidable (a = b)
  | a, b => withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    match a, b with
    | .zero, .zero => .isTrue rfl
    | .param n, .param m => if h : n = m then .isTrue (by rw [h]) else .isFalse (by simp [h])
    | .succ a, .succ b => match levelWalk a b with
      | .isTrue h => .isTrue (by rw [h])
      | .isFalse h => .isFalse (by simp [h])
    | .max a b, .max c d => match levelWalk b d with
      | .isTrue h => match levelWalk a c with
        | .isTrue h' => .isTrue (by rw [h, h'])
        | .isFalse h' => .isFalse (by simp [h'])
      | .isFalse h => .isFalse (by simp [h])
    | .imax a b, .imax c d => match levelWalk b d with
      | .isTrue h => match levelWalk a c with
        | .isTrue h' => .isTrue (by rw [h, h'])
        | .isFalse h' => .isFalse (by simp [h'])
      | .isFalse h => .isFalse (by simp [h])
    | .zero, .succ _ | .zero, .max _ _ | .zero, .imax _ _ | .zero, .param _
    | .succ _, .zero | .succ _, .max _ _ | .succ _, .imax _ _ | .succ _, .param _
    | .max _ _, .zero | .max _ _, .succ _ | .max _ _, .imax _ _ | .max _ _, .param _
    | .imax _ _, .zero | .imax _ _, .succ _ | .imax _ _, .max _ _ | .imax _ _, .param _
    | .param _, .zero | .param _, .succ _ | .param _, .max _ _ | .param _, .imax _ _ => .isFalse (by simp)

/-- A part met before, and the pool's object for it. -/
structure LOne where
  l : Level
  l' : Level
  h : l' = l

structure LOneSt where
  seen : Std.HashMap USize LOne := {}
  pool : Std.HashMap UInt64 (List Level) := {}

abbrev LOneRes (l : Level) := {l' : Level // l' = l} × Squash LOneSt

instance (l : Level) : Subsingleton (LOneRes l) :=
  ⟨fun ⟨a, s⟩ ⟨b, t⟩ => by
    have h1 : a = b := Subtype.ext (a.2.trans b.2.symm)
    have h2 : s = t := Subsingleton.elim s t
    rw [h1, h2]⟩

def pickLevel (l : Level) : List Level → Option {l' : Level // l' = l}
  | [] => none
  | x :: xs => match levelWalk x l with
    | .isTrue h => some ⟨x, h⟩
    | .isFalse _ => pickLevel l xs

/-- The pool's object for `l`, whose key is `u`. -/
def LOneSt.share (m : LOneSt) (u : UInt64) (l : Level) : {l' : Level // l' = l} × LOneSt :=
  let known := m.pool.getD u []
  match pickLevel l known with
  | some r => (r, m)
  | none => (⟨l, rfl⟩, { m with pool := m.pool.insert u (l :: known) })

@[inline] def oneMemo (l : Level) (s : Squash LOneSt) (k : Squash LOneSt → LOneRes l) : LOneRes l :=
  withPtrAddr l (fun u =>
    s.lift (fun m =>
      match m.seen[u]? with
      | some c =>
        if h : withPtrEq c.l l (fun _ => decide (c.l = l)) (fun h => by simp [h]) = true then
          (⟨c.l', c.h.trans (of_decide_eq_true (by simpa [withPtrEq] using h))⟩, Squash.mk m)
        else k (Squash.mk m)
      | none =>
        let (r, s') := k (Squash.mk m)
        s'.lift (fun m' => (r, Squash.mk { m' with seen := m'.seen.insert u ⟨l, r.1, r.2⟩ }))))
    (fun _ _ => Subsingleton.elim _ _)

/-- `l` with one object for equal parts. A node's key in the pool is made of its parts' addresses. -/
def oneLevel : (l : Level) → Squash LOneSt → LOneRes l
  | .zero, s => (⟨.zero, rfl⟩, s)
  | .param n, s => s.lift fun m =>
    let (r, m) := m.share (mixHash 11 (hash n)) (.param n)
    (r, Squash.mk m)
  | .succ a, s => oneMemo (.succ a) s fun s =>
    let (x, s) := oneLevel a s
    withPtrAddr x.1 (fun u => s.lift fun m =>
      let (r, m) := m.share (mixHash 5 u.toUInt64) (.succ x.1)
      (⟨r.1, by rw [r.2, x.2]⟩, Squash.mk m)) (fun _ _ => Subsingleton.elim _ _)
  | .max a b, s => oneMemo (.max a b) s fun s =>
    let (x, s) := oneLevel a s
    let (y, s) := oneLevel b s
    withPtrAddr x.1 (fun u => withPtrAddr y.1 (fun v => s.lift fun m =>
      let (r, m) := m.share (mixHash 7 (mixHash u.toUInt64 v.toUInt64)) (.max x.1 y.1)
      (⟨r.1, by rw [r.2, x.2, y.2]⟩, Squash.mk m)) (fun _ _ => Subsingleton.elim _ _)) (fun _ _ => Subsingleton.elim _ _)
  | .imax a b, s => oneMemo (.imax a b) s fun s =>
    let (x, s) := oneLevel a s
    let (y, s) := oneLevel b s
    withPtrAddr x.1 (fun u => withPtrAddr y.1 (fun v => s.lift fun m =>
      let (r, m) := m.share (mixHash 9 (mixHash u.toUInt64 v.toUInt64)) (.imax x.1 y.1)
      (⟨r.1, by rw [r.2, x.2, y.2]⟩, Squash.mk m)) (fun _ _ => Subsingleton.elim _ _)) (fun _ _ => Subsingleton.elim _ _)

/-- Two large levels: both walked with a memory of their larger stored parts to give equal parts one object, then one path. -/
@[noinline] def levelFar (a b : Level) : Decidable (a = b) :=
  let (x, s) := oneLevel a (Squash.mk {})
  let (y, _) := oneLevel b s
  match levelWalk x.1 y.1 with
  | .isTrue h => .isTrue (by rw [← x.2, ← y.2, h])
  | .isFalse h => .isFalse (fun e => h (by rw [x.2, y.2, e]))

/-- Are two levels equal? One object: at once. Different sizes, or (from eight nodes on) different hashes: not equal, at once. Else fewer than 1000 nodes as a tree, or larger ones with a memory of
their stored parts (`levelFar`). -/
def levDec (a b : Lev) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    if hs : a.size ≠ b.size then .isFalse (fun e => hs (by rw [e])) else
    if hh : 8 ≤ a.size ∧ a.code ≠ b.code then .isFalse (fun e => hh.2 (by rw [e])) else
    match if a.size < 1000 then levelWalk a.l b.l else levelFar a.l b.l with
    | .isTrue h => .isTrue (Lev.ext h)
    | .isFalse h => .isFalse (fun e => h (by rw [e]))

instance : DecidableEq Lev := levDec

/-- Two levels of a list compared, the parts met kept for the levels after them: one object at once, a small level part by part,
else both walked with that memory, which gives equal parts one object, then one path walked. -/
def levDecIn (a b : Lev) (s : Squash LOneSt) : Decidable (a = b) × Squash LOneSt :=
  if a.size < 1000 then (levDec a b, s) else
  withPtrAddr a (fun u => withPtrAddr b (fun v =>
    if u == v then (levDec a b, s) else -- one object: `levDec` looks at that first
    let (x, s) := oneLevel a.l s
    let (y, s) := oneLevel b.l s
    match levelWalk x.1 y.1 with
    | .isTrue h => (.isTrue (Lev.ext (by rw [← x.2, ← y.2, h])), s)
    | .isFalse h => (.isFalse (fun e => h (by rw [x.2, y.2, e])), s)) (fun _ _ => Subsingleton.elim _ _))
    (fun _ _ => Subsingleton.elim _ _)

/-- Are two lists of levels equal? Place by place, sizes and hashes first, one memory for all the places. -/
def levsEq : List Lev → List Lev → Squash LOneSt → Bool
  | [], [], _ => true
  | a :: as, b :: bs, s =>
    if a.size ≠ b.size ∨ (8 ≤ a.size ∧ a.code ≠ b.code) then false else
    match levDecIn a b s with
    | (.isTrue _, s) => levsEq as bs s
    | (.isFalse _, _) => false
  | [], _ :: _, _ => false
  | _ :: _, [], _ => false

theorem levsEq_iff : ∀ (as bs : List Lev) (s : Squash LOneSt), levsEq as bs s = true ↔ as = bs
  | [], [], _ => by simp [levsEq]
  | a :: as, b :: bs, s => by
    unfold levsEq
    split
    · rename_i h
      refine ⟨fun h' => absurd h' Bool.false_ne_true, fun e => ?_⟩
      have e := (List.cons.inj e).1
      subst e
      exact absurd h (by simp)
    · split
      · rename_i h _ _
        rw [levsEq_iff as bs, h]
        simp
      · rename_i h _ _
        exact ⟨fun h' => absurd h' Bool.false_ne_true, fun e => absurd (List.cons.inj e).1 h⟩
  | [], _ :: _, _ => by simp [levsEq]
  | _ :: _, [], _ => by simp [levsEq]

/-- (0.9.2) With one memory for all the places: until 0.9.1 each place had its own, and two stored copies of one long chain of levels, at each of
20,000 places, were gone through 20,000 times. -/
def levsDec (as bs : List Lev) : Decidable (as = bs) := decidable_of_iff _ (levsEq_iff as bs (Squash.mk {}))

/-- (0.18.0) `levsEq`, its memory given back for the next question: of the same two stored lists that is then the look at one address for each level of 1,000 nodes or more, and not a walk through both. (Two smaller ones that are two objects are gone through each time, as in `levDecIn`: fewer than 1,000 nodes.) (For the search for a projection's type, ProjWork.lean, which asks for a list again and again.) -/
def levsEqKeep : List Lev → List Lev → Squash LOneSt → Bool × Squash LOneSt
  | [], [], s => (true, s)
  | a :: as, b :: bs, s =>
    if a.size ≠ b.size ∨ (8 ≤ a.size ∧ a.code ≠ b.code) then (false, s) else
    match levDecIn a b s with
    | (.isTrue _, s) => levsEqKeep as bs s
    | (.isFalse _, s) => (false, s)
  | [], _ :: _, s => (false, s)
  | _ :: _, [], s => (false, s)

theorem levsEqKeep_eq : ∀ (as bs : List Lev) (s : Squash LOneSt), (levsEqKeep as bs s).1 = levsEq as bs s
  | [], [], _ => rfl
  | a :: as, b :: bs, s => by
    unfold levsEqKeep levsEq
    split
    · rfl
    · split
      · exact levsEqKeep_eq as bs _
      · rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl

end ProvedCore
