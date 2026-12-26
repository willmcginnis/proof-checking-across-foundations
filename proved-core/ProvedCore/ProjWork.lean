/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.17.0 (2026-12-25). New: the budget and the memory of the search for a projection's type (`Rewrite.lean`).
-/
import Checker.Translate
import ProvedCore.Tm

/-!
# The search for a projection's type: its budget and its memory

Until 0.16.0 the search (`Rewrite.lean`: a small type inference, head reduction, and the term operations they need) went over con-leche's terms as trees. A term written for a projection holds the structure
several times, so a projection out of a projection out of a projection is a tree that grows by a factor at each step, though it is stored in few parts: one proof of Lean's library with twelve
projections spent any budget. Now the search goes over the core's terms (`Tm`), which carry a hash and say at once whether a variable or a level parameter occurs in them, and every operation
**remembers what it has worked out** for the stored parts. What it computes is the same, term by term; only the work is less.

**What the budget counts**: a unit for each step to a part of a term (an answer looked up is a step too), for each node of a level gone through, for each eight places of a list, and for a
name by its length. The arguments of a head reduction are kept in a list until its end; before, they were put together after each step. A list of level arguments has a number while the memory lasts
(`instNumber`), so that looking an answer up does not cost the list's length. A constant's parameters and its level arguments, two lists of one length in a file that Lean takes, are charged once, by the longer: no
more than going through a term with a parameter in it always cost.

**One memory, one object for equal terms.** Everything that is remembered (`Mem`) is emptied together, and only before a projection, never within one. So while a projection is worked out, equal terms of eight nodes or more are one object: what comes from
con-leche's terms and what is made here go through one pool (`Met.pool`), and looking an answer up compares addresses.

**It is emptied** when `resetLeast` units were spent since the last time, or an eighth of the file's terms and of all units spent so far, if that is more (`Mem.full`). And one projection may cost at most `projectionMost` units, whatever the budget. So:

* the memory holds at most a few entries for each unit spent since it was emptied, and for each stored part of the file that the search has looked at since;
* going from con-leche's terms to the core's and back is not charged, since what it costs depends on addresses, which no answer may; but between two emptyings each stored part is gone through once, and the parts are the file's and the ones made here, each
  paid for when it was made. An emptying is paid for by an eighth of them. So all of this work together is in proportion to the file's terms and the units spent.

**The answer does not depend on when it is emptied.** An answer is kept with the depth that working it out took (`remember`): where less is left it is "too deep", as it would be without the memory. How many units are spent does depend on it.
-/

namespace ProvedCore.Reader.Rewrite

open Fragment
open Checker.Translate (LocalDecl)

/-- The deepest any recursion of this pass goes, but for the conversions, which go as deep as a term is; the core's own (`convGo`) does so for every term of a declaration. -/
def depthBound : Nat := 3000

def depthMsg : String := "translation depth bound reached: a term is deeper than the rewrite's bound"

/-! ## From the core's terms to con-leche's, and back -/

/-- A part met before, and con-leche's term of it. -/
structure Back where
  t : Tm
  e : Expr
  h : e = t.toExpr

/-- **What is known of terms**, where no answer can look into it: con-leche's terms met, by address, with the core's; the core's terms, by address, with con-leche's; the levels met; and one object for equal terms, by hash. -/
structure Met where
  seen : Std.HashMap USize Conv := {}
  back : Std.HashMap USize Back := {}
  levels : LMem Lev.alg := LMem.none _
  pool : Std.HashMap UInt64 (List Tm) := {}

abbrev BackRes (t : Tm) := {e : Expr // e = t.toExpr} × Squash Met

instance (t : Tm) : Subsingleton (BackRes t) :=
  ⟨fun ⟨a, s⟩ ⟨b, u⟩ => by
    have h1 : a = b := Subtype.ext (a.2.trans b.2.symm)
    have h2 : s = u := Subsingleton.elim s u
    rw [h1, h2]⟩

abbrev MetRes (e : Expr) := {t : Tm // t.toExpr = e} × Squash Met

instance (e : Expr) : Subsingleton (MetRes e) :=
  ⟨fun ⟨a, s⟩ ⟨b, u⟩ => by
    have h1 : a = b := Subtype.ext (Tm.toExpr_inj (a.2.trans b.2.symm))
    have h2 : s = u := Subsingleton.elim s u
    rw [h1, h2]⟩

instance (t : Tm) : Subsingleton ({t' : Tm // t' = t} × Squash Met) :=
  ⟨fun ⟨a, s⟩ ⟨b, u⟩ => by
    have h1 : a = b := Subtype.ext (a.2.trans b.2.symm)
    have h2 : s = u := Subsingleton.elim s u
    rw [h1, h2]⟩

instance (l : Level) : Subsingleton ({u : Lev // u.l = l} × Squash Met) :=
  ⟨fun ⟨a, s⟩ ⟨b, u⟩ => by
    have h1 : a = b := Subtype.ext (Lev.ext (a.2.trans b.2.symm))
    have h2 : s = u := Subsingleton.elim s u
    rw [h1, h2]⟩

/-- The one object for `t`: the pool's, or `t`, which is put there. -/
def poolShare (t : Tm) (s : Squash Met) : {t' : Tm // t' = t} × Squash Met :=
  if !t.worthTable then (⟨t, rfl⟩, s) else
  s.lift fun m =>
    let l := m.pool.getD t.hcode []
    match Pool.pick t l with
    | some r => (r, Squash.mk m)
    | none => (⟨t, rfl⟩, Squash.mk { m with pool := m.pool.insert t.hcode (t :: l) })

@[inline] def backMemo (t : Tm) (s : Squash Met) (k : Squash Met → BackRes t) : BackRes t :=
  if !t.worthTable then k s else
  withPtrAddr t (fun u =>
    s.lift fun m =>
      match m.back[u]? with
      | some c =>
        -- the part at an address is kept, so its address is not given to another
        if h : withPtrEq c.t t (fun _ => (tmDec c.t t).decide) (fun h => by subst h; simp) = true then
          (⟨c.e, c.h.trans (congrArg Tm.toExpr (by simpa [withPtrEq] using h))⟩, Squash.mk m)
        else k (Squash.mk m)
      | none =>
        let (r, s') := k (Squash.mk m)
        withPtrAddr r.1 (fun v => s'.lift (fun m' =>
            (r, Squash.mk { m' with back := m'.back.insert u ⟨t, r.1, r.2⟩, seen := m'.seen.insert v ⟨r.1, t, r.2.symm⟩ })))
          (fun _ _ => Subsingleton.elim _ _))
    (fun _ _ => Subsingleton.elim _ _)

/-- con-leche's term of `t`; what `t` shares, it shares. -/
def backGo : (t : Tm) → Squash Met → BackRes t
  | .bvar i, s => (⟨.bvar i, rfl⟩, s)
  | .sort l, s => (⟨.sort l.l, rfl⟩, s)
  | .const c ls, s => backMemo (.const c ls) s fun s => (⟨.const c (lvs ls), rfl⟩, s)
  | .app f a, s => backMemo (.app f a) s fun s =>
    let (f', s) := backGo f s
    let (a', s) := backGo a s
    (⟨.app f'.1 a'.1, by rw [f'.2, a'.2]; rfl⟩, s)
  | .lam A b, s => backMemo (.lam A b) s fun s =>
    let (A', s) := backGo A s
    let (b', s) := backGo b s
    (⟨.lam A'.1 b'.1, by rw [A'.2, b'.2]; rfl⟩, s)
  | .pi A B, s => backMemo (.pi A B) s fun s =>
    let (A', s) := backGo A s
    let (B', s) := backGo B s
    (⟨.pi A'.1 B'.1, by rw [A'.2, B'.2]; rfl⟩, s)
  | .letE T v b, s => backMemo (.letE T v b) s fun s =>
    let (T', s) := backGo T s
    let (v', s) := backGo v s
    let (b', s) := backGo b s
    (⟨.letE T'.1 v'.1 b'.1, by rw [T'.2, v'.2, b'.2]; rfl⟩, s)

/-- Convert `e` by `k`, unless it was met before. Its core term is the pool's object, and going back from that gives `e` itself, not a copy. A small `e` is converted again. -/
@[inline] def metMemo (e : Expr) (s : Squash Met) (k : Squash Met → MetRes e) : MetRes e :=
  if exprRoom e 8 > 0 then k s else
  withPtrAddr e (fun u =>
    s.lift fun m =>
      match m.seen[u]? with
      | some c =>
        if h : withPtrEq c.e e (fun _ => decide (c.e = e)) (fun h => by simp [h]) = true then
          (⟨c.t, c.h.trans (of_decide_eq_true (by simpa [withPtrEq] using h))⟩, Squash.mk m)
        else k (Squash.mk m)
      | none =>
        let (r, s') := k (Squash.mk m)
        let (t, s') := poolShare r.1 s'
        withPtrAddr t.1 (fun v => (⟨t.1, (congrArg Tm.toExpr t.2).trans r.2⟩, s'.lift fun m' =>
            Squash.mk { m' with seen := m'.seen.insert u ⟨e, t.1, (congrArg Tm.toExpr t.2).trans r.2⟩, back := m'.back.insertIfNew v ⟨t.1, e, ((congrArg Tm.toExpr t.2).trans r.2).symm⟩ }))
          (fun _ _ => Subsingleton.elim _ _))
    (fun _ _ => Subsingleton.elim _ _)

/-- A level converted, its larger stored parts remembered. -/
def metLevel (l : Level) (s : Squash Met) : {u : Lev // u.l = l} × Squash Met :=
  if Level.room l 8 > 0 then (⟨Lev.alg.fold l, Lev.alg_fold l⟩, s) else
  s.lift fun m => let (u, k) := Lev.ofLevelGo l m.levels; (u, Squash.mk { m with levels := k })

def metLevels : (ls : List Level) → Squash Met → {us : List Lev // lvs us = ls} × Squash Met
  | [], s => (⟨[], rfl⟩, s)
  | l :: ls, s =>
    let (u, s) := metLevel l s
    let (us, s) := metLevels ls s
    (⟨u.1 :: us.1, by
      show u.1.l :: lvs us.1 = l :: ls
      rw [u.2, us.2]⟩, s)

/-- con-leche's term `e` as the core's: `convGo` (Tm.lean), on these tables. -/
def metGo : (e : Expr) → Squash Met → MetRes e
  | .bvar i, s => (⟨.bvar i, rfl⟩, s)
  | .sort l, s => metMemo (.sort l) s fun s => let (u, s) := metLevel l s; (⟨.sort u.1, congrArg Expr.sort u.2⟩, s)
  | .const c ls, s => metMemo (.const c ls) s fun s => let (us, s) := metLevels ls s; (⟨.const c us.1, congrArg (Expr.const c) us.2⟩, s)
  | .app f a, s => metMemo (.app f a) s fun s =>
    let (f', s) := metGo f s
    let (a', s) := metGo a s
    (⟨.app f'.1 a'.1, by rw [Tm.toExpr_app, f'.2, a'.2]⟩, s)
  | .lam A b, s => metMemo (.lam A b) s fun s =>
    let (A', s) := metGo A s
    let (b', s) := metGo b s
    (⟨.lam A'.1 b'.1, by rw [Tm.toExpr_lam, A'.2, b'.2]⟩, s)
  | .pi A B, s => metMemo (.pi A B) s fun s =>
    let (A', s) := metGo A s
    let (B', s) := metGo B s
    (⟨.pi A'.1 B'.1, by rw [Tm.toExpr_pi, A'.2, B'.2]⟩, s)
  | .letE T v b, s => metMemo (.letE T v b) s fun s =>
    let (T', s) := metGo T s
    let (v', s) := metGo v s
    let (b', s) := metGo b s
    (⟨.letE T'.1 v'.1 b'.1, by rw [Tm.toExpr_letE, T'.2, v'.2, b'.2]⟩, s)

/-! ## The memory -/

/-- An operation on a term, with all that its answer depends on but the term. -/
inductive Op where
  | lift (n k : Nat)
  | inst (a : Tm) (k : Nat)
  /-- `n`: the number that these parameters and level arguments have (`instNumber`), so that a question does not cost their length. -/
  | instL (n : Nat)
  | lower (n k : Nat)
  /-- The answer is a variable: 1 for yes, 0 for no. -/
  | mentions (n k : Nat)

def Op.code : Op → UInt64
  | .lift n k => mixHash 3 (mixHash (hash n) (hash k))
  | .inst a k => mixHash 5 (mixHash a.hcode (hash k))
  | .instL n => mixHash 7 (hash n)
  | .lower n k => mixHash 9 (mixHash (hash n) (hash k))
  | .mentions n k => mixHash 11 (mixHash (hash n) (hash k))

def Op.same : Op → Op → Bool
  | .lift n k, .lift n' k' => n == n' && k == k'
  | .inst a k, .inst a' k' => k == k' && (tmDec a a').decide
  | .instL n, .instL n' => n == n'
  | .lower n k, .lower n' k' => n == n' && k == k'
  | .mentions n k, .mentions n' k' => n == n' && k == k'
  | _, _ => false

structure Asked where
  op : Op
  e : Tm

instance : BEq Asked := ⟨fun a b => a.e.hcode == b.e.hcode && a.op.same b.op && (tmDec a.e b.e).decide⟩
instance : Hashable Asked := ⟨fun a => mixHash a.op.code a.e.hcode⟩

/-- The recursor, the parameters, the motive and the minor premise of a projection written out. -/
structure Found where
  rc : Name × List Lev
  params : List Tm
  motive : Tm
  minor : Tm

/-- An answer, and how much depth working it out took. -/
structure Answer where
  t : Tm
  need : Nat

/-- The memory is kept at least for so many units. -/
def resetLeast : Nat := 1000000

/-- One projection may cost at most so many units, whatever the budget: the usual budget of a whole file. -/
def projectionMost : Nat := 10000000

structure Mem where
  /-- The least units between two emptyings; another number only in the tests. -/
  least : Nat := resetLeast
  /-- How many terms the file has. -/
  parts : Nat := 0
  /-- The budget at the beginning, and when the memory was last emptied. -/
  start : Nat := 0
  resetAt : Nat := 0
  answers : Std.HashMap Asked Answer := {}
  met : Squash Met := Squash.mk {}
  /-- The lists of parameters with their level arguments that have a number, by hash. -/
  numbered : Std.HashMap UInt64 (List (List Name × List Lev × Nat)) := {}
  /-- What is known of the large levels (1,000 nodes or more) that were compared for that: so two stored copies of one such level are gone through once, and not at each question. -/
  one : Squash LOneSt := Squash.mk {}
  /-- The next number. -/
  nextNumber : Nat := 0
  /-- For the projection being written: the projections of the motive's variable, by how deep the motive stands and the field. -/
  inner : Std.HashMap (Nat × Nat) Found := {}

/-- The memory at the beginning of a file with `parts` terms, when `budget` units may be spent. -/
def Mem.new (budget parts : Nat) : Mem := { parts, start := budget, resetAt := budget }

/-- Is it time to empty the memory, with `budget` units left? -/
def Mem.full (m : Mem) (budget : Nat) : Bool := m.resetAt - budget ≥ max m.least ((m.parts + (m.start - budget)) / 8)

/-- What is left of the budget, and the memory. Running out is a decline. -/
structure Work where
  budget : Nat
  /-- The least depth that was left anywhere since the operation began whose answer is being worked out. -/
  low : Nat := 0
  mem : Mem := {}

abbrev E := StateT Work (Except String)

def budgetMsg : String := "translation work budget exhausted (a higher --budget raises it)"

def charge (n : Nat) : E Unit := do
  let short ← modifyGet fun w => (decide (w.budget < n), { w with budget := w.budget - n })
  if short then throw budgetMsg

def tick : E Unit := charge 1

/-- A step of a term operation, with `d` left of the depth. -/
def step (d : Nat) : E Unit := do
  let short ← modifyGet fun w => (w.budget == 0, { w with budget := w.budget - 1, low := min w.low d })
  if short then throw budgetMsg

/-- For a list gone through: a unit for eight items. -/
def chargeList {α : Type} (xs : List α) : E Unit := charge (xs.length / 8)

/-- For a name looked up in a table: a unit for 64 bytes. -/
def chargeName (n : Name) : E Unit := charge (n.utf8ByteSize / 64)

/-- One object for equal terms (`poolShare`). -/
def share (t : Tm) : E Tm := do
  if !t.worthTable then return t
  modifyGet fun w =>
    let s := w.mem.met
    let w := { w with mem.met := Squash.mk {} }
    let (r, s) := poolShare t s
    (r.1, { w with mem.met := s })

/-- What `op` makes of `e`, with `d` left of the depth: looked up, or worked out by `k` and kept, with the depth that took. Where less is left than an answer took, it is too deep, as it would be if it were worked out. A small term is worked out again. -/
@[inline] def remember (d : Nat) (op : Op) (e : Tm) (k : E Tm) : E Tm := do
  if !e.worthTable then k else
  match (← get).mem.answers[(⟨op, e⟩ : Asked)]? with
  | some r => if d < r.need then throw depthMsg else modifyGet fun w => (r.t, { w with low := min w.low (d - r.need) })
  | none =>
    let low ← modifyGet fun w => (w.low, { w with low := d })
    let r ← share (← k)
    modifyGet fun w => (r, { w with low := min low w.low, mem.answers := w.mem.answers.insert ⟨op, e⟩ ⟨r, d - w.low⟩ })

/-- The core's term of con-leche's `e`. -/
def toCore (e : Expr) : E Tm := modifyGet fun w =>
  let s := w.mem.met
  let w := { w with mem.met := Squash.mk {} }
  let (t, s) := metGo e s
  (t.1, { w with mem.met := s })

/-- con-leche's term of `t`. -/
def ofCore (t : Tm) : E Expr := modifyGet fun w =>
  let s := w.mem.met
  let w := { w with mem.met := Squash.mk {} }
  let (e, s) := backGo t s
  (e.1, { w with mem.met := s })

/-- **One projection**: the memory is emptied before it if it is time, and it may spend `projectionMost` units at most. -/
def oneProjection {α : Type} (x : E α) : E α := fun w =>
  let b := w.budget
  let w := if w.mem.full b then { w with mem := { least := w.mem.least, parts := w.mem.parts, start := w.mem.start, resetAt := b } } else { w with mem.inner := {} }
  let most := min b projectionMost
  match x { w with budget := most } with
  | .ok (a, w) => .ok (a, { w with budget := b - (most - w.budget) })
  | .error m => .error (if m == budgetMsg && most < b then s!"one projection costs more than {projectionMost} units of the translation work, the most for one whatever the budget" else m)

/-! ## Term operations

What the fragment's `Expr.liftN`, `Expr.inst` and `Expr.instL` compute, charged. The first `Nat` of each is the depth left. -/

def liftGo (n : Nat) : Nat → Tm → Nat → E Tm
  | 0, _, _ => throw depthMsg
  | d + 1, e, k => do
    step d
    if e.loose ≤ k then return e
    remember d (.lift n k) e <| match e with
      | .bvar i => pure (.bvar (if i < k then i else i + n))
      | .app f a => do pure (.app (← liftGo n d f k) (← liftGo n d a k))
      | .lam A b => do pure (.lam (← liftGo n d A k) (← liftGo n d b (k + 1)))
      | .pi A B => do pure (.pi (← liftGo n d A k) (← liftGo n d B (k + 1)))
      | .letE T v b => do pure (.letE (← liftGo n d T k) (← liftGo n d v k) (← liftGo n d b (k + 1)))
      | e => pure e

def lift (d n : Nat) (e : Tm) (k : Nat := 0) : E Tm :=
  if n == 0 then pure e else liftGo n d e k

def instGo (a : Tm) : Nat → Tm → Nat → E Tm
  | 0, _, _ => throw depthMsg
  | d + 1, e, k => do
    step d
    if e.loose ≤ k then return e
    remember d (.inst a k) e <| match e with
      | .bvar i => if i < k then pure (.bvar i) else if i == k then lift d k a else pure (.bvar (i - 1))
      | .app f b => do pure (.app (← instGo a d f k) (← instGo a d b k))
      | .lam A b => do pure (.lam (← instGo a d A k) (← instGo a d b (k + 1)))
      | .pi A B => do pure (.pi (← instGo a d A k) (← instGo a d B (k + 1)))
      | .letE T v b => do pure (.letE (← instGo a d T k) (← instGo a d v k) (← instGo a d b (k + 1)))
      | e => pure e

def inst (d : Nat) (e a : Tm) : E Tm := instGo a d e 0

/-- `Level.subst ps ls` of each level, a unit for a node; one without a parameter is not gone through. -/
def instLevels {ps : List Name} {ls : List Lev} (M : ParamMap ps ls) (us : List Lev) : E (List Lev) := do
  charge (us.foldl (fun n u => if u.noPar then n + 1 else n + u.size) 0)
  pure (Lev.instsGo M us (LMem.none _)).1.1

/-- The number that `ps` and `ls` have among `known`. What the comparison of large levels finds is kept for the next. -/
def numberOf (ps : List Name) (ls : List Lev) : List (List Name × List Lev × Nat) → Squash LOneSt → Option Nat × Squash LOneSt
  | [], s => (none, s)
  | (ps', ls', n) :: known, s =>
    let (same, s) := levsEqKeep ls ls' s
    if same && ps == ps' then (some n, s) else numberOf ps ls known s

/-- The number of `ps` and `ls`, charged by the length of the longer. -/
def instNumber (ps : List Name) (ls : List Lev) : E Nat := do
  charge (max ps.length ls.length / 8)
  let h := ls.foldl (fun h l => mixHash h l.code) (ps.foldl (fun h p => mixHash h (hash p)) 7)
  let same := (← get).mem.numbered.getD h []
  charge (same.length - 1)
  let known ← modifyGet fun w =>
    let s := w.mem.one
    let w := { w with mem.one := Squash.mk {} }
    let (r, s) := numberOf ps ls same s
    (r, { w with mem.one := s })
  match known with
  | some n => pure n
  | none => modifyGet fun w =>
    let n := w.mem.nextNumber
    (n, { w with mem.nextNumber := n + 1, mem.numbered := w.mem.numbered.alter h fun o => some ((ps, ls, n) :: o.getD []) })

def instLGo (n : Nat) (ps : List Name) (ls : List Lev) (M : ParamMap ps ls) : Nat → Tm → E Tm
  | 0, _ => throw depthMsg
  | d + 1, e => do
    step d
    if e.noPar then return e
    remember d (.instL n) e <| match e with
      | .sort u => do match ← instLevels M [u] with
        | [v] => pure (.sort v)
        | _ => pure e
      | .const c us => do pure (.const c (← instLevels M us))
      | .app f a => do pure (.app (← instLGo n ps ls M d f) (← instLGo n ps ls M d a))
      | .lam A b => do pure (.lam (← instLGo n ps ls M d A) (← instLGo n ps ls M d b))
      | .pi A B => do pure (.pi (← instLGo n ps ls M d A) (← instLGo n ps ls M d B))
      | .letE T v b => do pure (.letE (← instLGo n ps ls M d T) (← instLGo n ps ls M d v) (← instLGo n ps ls M d b))
      | e => pure e

/-- A stored term at the level arguments `ls`; with no parameter it is the term. -/
def instL (ps : List Name) (ls : List Lev) (d : Nat) (e : Tm) : E Tm :=
  if ps.isEmpty then pure e else if e.noPar then do tick; pure e else do instLGo (← instNumber ps ls) ps ls (ParamMap.make ps ls) d e

/-- Does `e` (under `d` binders) mention one of the `k` innermost variables outside it? The first `Nat` is the depth left. -/
def mentionsBelow : Nat → Tm → Nat → Nat → E Bool
  | 0, _, _, _ => throw depthMsg
  | n + 1, e, k, d => do
    step n
    if e.loose ≤ d then return false
    let r ← remember n (.mentions k d) e do
      let b ← match e with
        | .bvar i => pure (d ≤ i && i < d + k)
        | .app f a => do if ← mentionsBelow n f k d then pure true else mentionsBelow n a k d
        | .lam A b => do if ← mentionsBelow n A k d then pure true else mentionsBelow n b k (d + 1)
        | .pi A B => do if ← mentionsBelow n A k d then pure true else mentionsBelow n B k (d + 1)
        | .letE T v b => do
          if ← mentionsBelow n T k d then pure true
          else if ← mentionsBelow n v k d then pure true
          else mentionsBelow n b k (d + 1)
        | _ => pure false
      pure (.bvar (if b then 1 else 0))
    pure (match r with | .bvar 1 => true | _ => false)

/-- Remove `n` unused innermost variables. -/
def lowerGo (n : Nat) : Nat → Tm → Nat → E Tm
  | 0, _, _ => throw depthMsg
  | m + 1, e, d => do
    step m
    if e.loose ≤ d then return e
    remember m (.lower n d) e <| match e with
      | .bvar i => pure (.bvar (if i < d then i else i - n))
      | .app f a => do pure (.app (← lowerGo n m f d) (← lowerGo n m a d))
      | .lam A b => do pure (.lam (← lowerGo n m A d) (← lowerGo n m b (d + 1)))
      | .pi A B => do pure (.pi (← lowerGo n m A d) (← lowerGo n m B (d + 1)))
      | .letE T v b => do pure (.letE (← lowerGo n m T d) (← lowerGo n m v d) (← lowerGo n m b (d + 1)))
      | e => pure e

end ProvedCore.Reader.Rewrite
