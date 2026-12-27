/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.8.2 (2026-12-23; first in 0.8.0): the core's own terms.
-/
import Std.Data.HashMap
import Std.Data.TreeMap
import Fragment.Syntax
import ProvedCore.LevelShare

/-!
# The core's own terms, and the map to con-leche's

The fragment's rules (`Rules.lean`, vendored unchanged) speak of `Fragment.Expr`. The core computes on
`Tm`: the same seven constructors, with the core's levels (`Lev`, `LevelShare.lean`), each node also carrying values
computed when it is built, by Lean's `computed_field`, from those of its parts:

* `loose`: every free index of the term is below it;
* `used` (0.19.0): an overestimate of the variables that occur in it;
* `hcode`: a hash;
* `noPar`: no level parameter occurs in it;
* `size`: how many nodes it has as a tree, up to 1000, the nodes of a level of eight or more among them.

In the logic a computed field is an ordinary function of the term and `Tm` an ordinary inductive type;
only the compiled code stores the values. `Tm.toExpr` maps a term to con-leche's, constructor by
constructor; it is one-to-one (`Tm.toExpr_inj`) and onto (`toTm`). Every derivation the core returns is
about con-leche's terms, read through this map. No compiled step computes `toExpr`: it stands in facts only.

`Ctx` is a context: a list of `Tm`, innermost first, with its hash.
-/

namespace ProvedCore

open Fragment

/-- The nodes a level counts for in a term: none below eight. -/
@[inline] def Lev.nodes (u : Lev) : Nat := if u.size < 8 then 0 else u.size

/-- (0.19.0) The mark, in a set of variables, of all variables from 63 on. -/
def farVars : UInt64 := 0x8000000000000000

/-- (0.19.0) A set of variables seen from outside one binder. -/
@[inline] def lessOne (m : UInt64) : UInt64 := (m >>> 1) ||| (m &&& farVars)

/-- (0.19.0) The set of one variable. -/
@[inline] def oneVar (i : Nat) : UInt64 := if i < 63 then (1 : UInt64) <<< i.toUInt64 else farVars

/-- The core's terms: con-leche's (`Fragment.Expr`), with the core's levels and five computed values at every node. -/
inductive Tm where
  | bvar (i : Nat)
  | sort (l : Lev)
  | const (c : Name) (ls : List Lev)
  | app (f a : Tm)
  | lam (A b : Tm)
  | pi (A B : Tm)
  | letE (ty v b : Tm)
with
  /-- Every free index is below it. -/
  @[computed_field] loose : Tm → Nat
    | .bvar i => i + 1
    | .sort _ => 0
    | .const _ _ => 0
    | .app f a => max f.loose a.loose
    | .lam A b => max A.loose (b.loose - 1)
    | .pi A B => max A.loose (B.loose - 1)
    | .letE T v b => max (max T.loose v.loose) (b.loose - 1)
  /-- (0.19.0) An overestimate of the variables that occur: a bit for each below 63, and one for all others together. No proof reads it. -/
  @[computed_field] used : Tm → UInt64
    | .bvar i => oneVar i
    | .sort _ => 0
    | .const _ _ => 0
    | .app f a => f.used ||| a.used
    | .lam A b => A.used ||| lessOne b.used
    | .pi A B => A.used ||| lessOne B.used
    | .letE T v b => T.used ||| v.used ||| lessOne b.used
  /-- A hash. Proofs use it in one way: terms with different hashes are different. -/
  @[computed_field] hcode : Tm → UInt64
    | .bvar i => mixHash 11 (hash i)
    | .sort l => mixHash 13 l.code
    | .const c ls => mixHash 17 (ls.foldl (fun h l => mixHash h l.code) (hash c))
    | .app f a => mixHash 37 (mixHash f.hcode a.hcode)
    | .lam A b => mixHash 41 (mixHash A.hcode b.hcode)
    | .pi A B => mixHash 43 (mixHash A.hcode B.hcode)
    | .letE T v b => mixHash 47 (mixHash T.hcode (mixHash v.hcode b.hcode))
  /-- No level parameter occurs. -/
  @[computed_field] noPar : Tm → Bool
    | .bvar _ => true
    | .sort l => l.noPar
    | .const _ ls => ls.all Lev.noPar
    | .app f a => f.noPar && a.noPar
    | .lam A b => A.noPar && b.noPar
    | .pi A B => A.noPar && B.noPar
    | .letE T v b => T.noPar && v.noPar && b.noPar
  /-- How many nodes, as a tree, up to 1000, with the levels' (`Lev.nodes`) and, from eight on, how many levels. No proof
  reads it. -/
  @[computed_field] size : Tm → Nat
    | .bvar _ => 1
    | .sort l => min 1000 (l.nodes + 1)
    | .const _ ls => min 1000 (ls.foldl (fun n l => n + l.nodes) (1 + 8 * (ls.length / 8)))
    | .app f a => min 1000 (f.size + a.size + 1)
    | .lam A b => min 1000 (A.size + b.size + 1)
    | .pi A B => min 1000 (A.size + B.size + 1)
    | .letE T v b => min 1000 (T.size + v.size + b.size + 1)

instance : Inhabited Tm := ⟨.bvar 0⟩

/-- (0.19.0) How many `∀` a type begins with, and what follows them. -/
def Tm.tailOf : Tm → Nat → Nat × Tm
  | .pi _ B, n => tailOf B (n + 1)
  | t, n => (n, t)

/-- (0.19.0) How many `∀` a type begins with. -/
def Tm.pisOf (t : Tm) : Nat := (t.tailOf 0).1

/-- (0.19.0) The head of a spine. -/
def Tm.head : Tm → Tm
  | .app f _ => head f
  | t => t

/-- (0.19.0) How many arguments a spine has. -/
def Tm.nArgs (t : Tm) : Nat := go t 0
where
  go : Tm → Nat → Nat
    | .app f _, n => go f (n + 1)
    | _, n => n

/-! ## The map -/

/-- The term of con-leche's fragment. -/
def Tm.toExpr : Tm → Expr
  | .bvar i => .bvar i
  | .sort l => .sort l.l
  | .const c ls => .const c (lvs ls)
  | .app f a => .app f.toExpr a.toExpr
  | .lam A b => .lam A.toExpr b.toExpr
  | .pi A B => .pi A.toExpr B.toExpr
  | .letE T v b => .letE T.toExpr v.toExpr b.toExpr

@[simp] theorem Tm.toExpr_bvar (i : Nat) : (Tm.bvar i).toExpr = .bvar i := rfl
@[simp] theorem Tm.toExpr_sort (l : Lev) : (Tm.sort l).toExpr = .sort l.l := rfl
@[simp] theorem Tm.toExpr_const (c : Name) (ls : List Lev) : (Tm.const c ls).toExpr = .const c (lvs ls) := rfl

theorem lvs_inj : ∀ {as bs : List Lev}, lvs as = lvs bs → as = bs
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
    have h := List.cons.inj h
    rw [Lev.ext h.1, lvs_inj h.2]
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
@[simp] theorem Tm.toExpr_app (f a : Tm) : (Tm.app f a).toExpr = .app f.toExpr a.toExpr := rfl
@[simp] theorem Tm.toExpr_lam (A b : Tm) : (Tm.lam A b).toExpr = .lam A.toExpr b.toExpr := rfl
@[simp] theorem Tm.toExpr_pi (A B : Tm) : (Tm.pi A B).toExpr = .pi A.toExpr B.toExpr := rfl
@[simp] theorem Tm.toExpr_letE (T v b : Tm) :
    (Tm.letE T v b).toExpr = .letE T.toExpr v.toExpr b.toExpr := rfl

/-- The map is one-to-one. -/
theorem Tm.toExpr_inj : ∀ {a b : Tm}, a.toExpr = b.toExpr → a = b
  | .bvar _, .bvar _, h => by simpa using h
  | .sort _, .sort _, h => by rw [Lev.ext (Expr.sort.inj h)]
  | .const _ _, .const _ _, h => by
    have h := Expr.const.inj h
    rw [h.1, lvs_inj h.2]
  | .app f a, .app g b, h => by
    simp only [toExpr_app, Expr.app.injEq] at h
    rw [toExpr_inj h.1, toExpr_inj h.2]
  | .lam f a, .lam g b, h => by
    simp only [toExpr_lam, Expr.lam.injEq] at h
    rw [toExpr_inj h.1, toExpr_inj h.2]
  | .pi f a, .pi g b, h => by
    simp only [toExpr_pi, Expr.pi.injEq] at h
    rw [toExpr_inj h.1, toExpr_inj h.2]
  | .letE T v b, .letE T' v' b', h => by
    simp only [toExpr_letE, Expr.letE.injEq] at h
    rw [toExpr_inj h.1, toExpr_inj h.2.1, toExpr_inj h.2.2]
  | .bvar _, .sort _, h | .bvar _, .const _ _, h | .bvar _, .app _ _, h | .bvar _, .lam _ _, h
  | .bvar _, .pi _ _, h | .bvar _, .letE _ _ _, h | .sort _, .bvar _, h | .sort _, .const _ _, h
  | .sort _, .app _ _, h | .sort _, .lam _ _, h | .sort _, .pi _ _, h | .sort _, .letE _ _ _, h
  | .const _ _, .bvar _, h | .const _ _, .sort _, h | .const _ _, .app _ _, h | .const _ _, .lam _ _, h
  | .const _ _, .pi _ _, h | .const _ _, .letE _ _ _, h | .app _ _, .bvar _, h | .app _ _, .sort _, h
  | .app _ _, .const _ _, h | .app _ _, .lam _ _, h | .app _ _, .pi _ _, h | .app _ _, .letE _ _ _, h
  | .lam _ _, .bvar _, h | .lam _ _, .sort _, h | .lam _ _, .const _ _, h | .lam _ _, .app _ _, h
  | .lam _ _, .pi _ _, h | .lam _ _, .letE _ _ _, h | .pi _ _, .bvar _, h | .pi _ _, .sort _, h
  | .pi _ _, .const _ _, h | .pi _ _, .app _ _, h | .pi _ _, .lam _ _, h | .pi _ _, .letE _ _ _, h
  | .letE _ _ _, .bvar _, h | .letE _ _ _, .sort _, h | .letE _ _ _, .const _ _, h
  | .letE _ _ _, .app _ _, h | .letE _ _ _, .lam _ _, h | .letE _ _ _, .pi _ _, h => by simp at h

/-- `f a₁ … aₙ`. -/
def Tm.mkAppN (f : Tm) (args : List Tm) : Tm := args.foldl .app f

@[simp] theorem Tm.mkAppN_nil (f : Tm) : Tm.mkAppN f [] = f := rfl
@[simp] theorem Tm.mkAppN_cons (f a : Tm) (as : List Tm) : Tm.mkAppN f (a :: as) = Tm.mkAppN (.app f a) as := rfl

@[simp] theorem Tm.toExpr_mkAppN : ∀ (as : List Tm) (f : Tm),
    (Tm.mkAppN f as).toExpr = Expr.mkAppN f.toExpr (as.map Tm.toExpr)
  | [], _ => rfl
  | a :: as, f => by
    rw [Tm.mkAppN_cons, Tm.toExpr_mkAppN as, List.map_cons, Expr.mkAppN_cons, Tm.toExpr_app]

/-! ## What the computed values say -/

theorem Tm.liftN_loose (n : Nat) : ∀ (e : Tm) (k : Nat), e.loose ≤ k → e.toExpr.liftN n k = e.toExpr
  | .bvar i, k, h => by
    simp only [Tm.loose] at h
    rw [Tm.toExpr_bvar, Expr.liftN_bvar, ite_eq_left (by omega)]
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .app f b, k, h => by
    simp only [Tm.loose] at h
    rw [Tm.toExpr_app, Expr.liftN_app, liftN_loose n f k (by omega), liftN_loose n b k (by omega)]
  | .lam A b, k, h => by
    simp only [Tm.loose] at h
    rw [Tm.toExpr_lam, Expr.liftN_lam, liftN_loose n A k (by omega), liftN_loose n b (k + 1) (by omega)]
  | .pi A b, k, h => by
    simp only [Tm.loose] at h
    rw [Tm.toExpr_pi, Expr.liftN_pi, liftN_loose n A k (by omega), liftN_loose n b (k + 1) (by omega)]
  | .letE T v b, k, h => by
    simp only [Tm.loose] at h
    rw [Tm.toExpr_letE, Expr.liftN_letE, liftN_loose n T k (by omega), liftN_loose n v k (by omega),
      liftN_loose n b (k + 1) (by omega)]

theorem Tm.instL_noPar (ps : List Name) (ls : List Level) :
    ∀ e : Tm, e.noPar = true → e.toExpr.instL ps ls = e.toExpr
  | .bvar _, _ => rfl
  | .sort u, h => by
    simp only [Tm.noPar] at h
    rw [Tm.toExpr_sort, Expr.instL_sort, u.subst_noPar ps ls h]
  | .const c us, h => by
    simp only [Tm.noPar, List.all_eq_true] at h
    rw [Tm.toExpr_const, Expr.instL_const]
    congr 1
    exact (List.map_congr_left fun l hl => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl
      exact u.subst_noPar ps ls (h u hu) : (lvs us).map (Fragment.Level.subst ps ls) = (lvs us).map id).trans (List.map_id _)
  | .app f a, h => by
    simp only [Tm.noPar, Bool.and_eq_true] at h
    rw [Tm.toExpr_app, Expr.instL_app, instL_noPar ps ls f h.1, instL_noPar ps ls a h.2]
  | .lam f a, h => by
    simp only [Tm.noPar, Bool.and_eq_true] at h
    rw [Tm.toExpr_lam, Expr.instL_lam, instL_noPar ps ls f h.1, instL_noPar ps ls a h.2]
  | .pi f a, h => by
    simp only [Tm.noPar, Bool.and_eq_true] at h
    rw [Tm.toExpr_pi, Expr.instL_pi, instL_noPar ps ls f h.1, instL_noPar ps ls a h.2]
  | .letE T v b, h => by
    simp only [Tm.noPar, Bool.and_eq_true] at h
    rw [Tm.toExpr_letE, Expr.instL_letE, instL_noPar ps ls T h.1.1, instL_noPar ps ls v h.1.2,
      instL_noPar ps ls b h.2]

/-! ## Equality

A small term (fewer than eight nodes: `Tm.worthTable`) is compared without its hash. One of variables, sorts and binders alone (`Tm.easy`) is worked out again each time;
other small terms can enter the tables of types and reducts. (Lean's kernel cannot evaluate a hash, `mixHash` being opaque; so it can run the core on some very small files
only.) -/

/-- Is a part worth a hash, a place in the pool or a place in a table? A small one is worked out again faster than it
is looked up. -/
def Tm.worthTable (e : Tm) : Bool := e.size ≥ 8

/-- Only variables, sorts and binders: typing or comparing it reduces nothing of its own. -/
def Tm.easyGo : Tm → Bool
  | .bvar _ => true
  | .sort _ => true
  | .lam A b => easyGo A && easyGo b
  | .pi A B => easyGo A && easyGo B
  | _ => false

/-- A small term of only variables, sorts and binders, whose type is worked out faster than it is looked up. -/
def Tm.easy (e : Tm) : Bool := !e.worthTable && e.easyGo

/-- Are two terms equal, walked part by part? At each pair first whether they are one object in memory
(`withPtrEqDecEq`, Lean core's, whose value in the logic is its continuation), then, unless the first is small, their
hashes (different hashes, different terms: the hash is a function of the term), then the parts. A tree walk of two equal
terms that share no object, so it is used only on terms of fewer than 1000 nodes and on two terms of one pool, where
equal parts are one object and it follows one path (`tmFar`, `Pool.pick`). -/
def tmWalk : (a b : Tm) → Decidable (a = b)
  | a, b => withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    if hh : a.worthTable = true ∧ a.hcode ≠ b.hcode then .isFalse (fun e => hh.2 (by rw [e])) else
    match a, b with
    | .bvar i, .bvar j => if h : i = j then .isTrue (by rw [h]) else .isFalse (by simp [h])
    | .sort u, .sort v => match levDec u v with
      | .isTrue h => .isTrue (by rw [h])
      | .isFalse h => .isFalse (by simp [h])
    | .const c ls, .const d ms =>
      if h : c = d then match levsDec ls ms with
        | .isTrue h' => .isTrue (by rw [h, h'])
        | .isFalse h' => .isFalse (by simp [h'])
      else .isFalse (by simp [h])
    | .app f x, .app g y =>
      match tmWalk x y with
      | .isTrue h => match tmWalk f g with
        | .isTrue h' => .isTrue (by rw [h, h'])
        | .isFalse h' => .isFalse (by simp [h'])
      | .isFalse h => .isFalse (by simp [h])
    | .lam f x, .lam g y =>
      match tmWalk x y with
      | .isTrue h => match tmWalk f g with
        | .isTrue h' => .isTrue (by rw [h, h'])
        | .isFalse h' => .isFalse (by simp [h'])
      | .isFalse h => .isFalse (by simp [h])
    | .pi f x, .pi g y =>
      match tmWalk x y with
      | .isTrue h => match tmWalk f g with
        | .isTrue h' => .isTrue (by rw [h, h'])
        | .isFalse h' => .isFalse (by simp [h'])
      | .isFalse h => .isFalse (by simp [h])
    | .letE t v b, .letE t' v' b' =>
      match tmWalk t t' with
      | .isTrue h => match tmWalk v v' with
        | .isTrue h' => match tmWalk b b' with
          | .isTrue h'' => .isTrue (by rw [h, h', h''])
          | .isFalse h'' => .isFalse (by simp [h''])
        | .isFalse h' => .isFalse (by simp [h'])
      | .isFalse h => .isFalse (by simp [h])
    | .bvar _, .sort _ | .bvar _, .const _ _ | .bvar _, .app _ _ | .bvar _, .lam _ _
    | .bvar _, .pi _ _ | .bvar _, .letE _ _ _ | .sort _, .bvar _ | .sort _, .const _ _
    | .sort _, .app _ _ | .sort _, .lam _ _ | .sort _, .pi _ _ | .sort _, .letE _ _ _
    | .const _ _, .bvar _ | .const _ _, .sort _ | .const _ _, .app _ _ | .const _ _, .lam _ _
    | .const _ _, .pi _ _ | .const _ _, .letE _ _ _ | .app _ _, .bvar _ | .app _ _, .sort _
    | .app _ _, .const _ _ | .app _ _, .lam _ _ | .app _ _, .pi _ _ | .app _ _, .letE _ _ _
    | .lam _ _, .bvar _ | .lam _ _, .sort _ | .lam _ _, .const _ _ | .lam _ _, .app _ _
    | .lam _ _, .pi _ _ | .lam _ _, .letE _ _ _ | .pi _ _, .bvar _ | .pi _ _, .sort _
    | .pi _ _, .const _ _ | .pi _ _, .app _ _ | .pi _ _, .lam _ _ | .pi _ _, .letE _ _ _
    | .letE _ _ _, .bvar _ | .letE _ _ _, .sort _ | .letE _ _ _, .const _ _
    | .letE _ _ _, .app _ _ | .letE _ _ _, .lam _ _ | .letE _ _ _, .pi _ _ => .isFalse (by simp)

/-! ### Two large terms

Lean's pointer test may decide an answer only where the answer is right without it, so a compare cannot give up after
some number of steps and still use the test. The bound is reached another way: when two large terms have equal hashes and are not one object, nor are
their parts three levels down, the two are walked with a memory of their larger stored parts, to give equal parts one object, and then one path is walked.
-/

/-- A part met before, and the pool's object for it. -/
structure TOne where
  t : Tm
  t' : Tm
  h : t' = t

structure TOneSt where
  seen : Std.HashMap USize TOne := {}
  pool : Std.HashMap UInt64 (List Tm) := {}

abbrev TOneRes (t : Tm) := {t' : Tm // t' = t} × Squash TOneSt

instance (t : Tm) : Subsingleton (TOneRes t) :=
  ⟨fun ⟨a, s⟩ ⟨b, u⟩ => by
    have h1 : a = b := Subtype.ext (a.2.trans b.2.symm)
    have h2 : s = u := Subsingleton.elim s u
    rw [h1, h2]⟩

/-- The listed object equal to `t`, if there is one, the parts of `t` and of the listed ones being of one pool. -/
def pickTm (t : Tm) : List Tm → Option {t' : Tm // t' = t}
  | [] => none
  | x :: xs => match tmWalk x t with
    | .isTrue h => some ⟨x, h⟩
    | .isFalse _ => pickTm t xs

/-- The pool's object for `t`; a small `t` is itself. -/
def TOneSt.share (m : TOneSt) (t : Tm) : {t' : Tm // t' = t} × TOneSt :=
  if !t.worthTable then (⟨t, rfl⟩, m) else
  let known := m.pool.getD t.hcode []
  match pickTm t known with
  | some r => (r, m)
  | none => (⟨t, rfl⟩, { m with pool := m.pool.insert t.hcode (t :: known) })

@[inline] def tmOneMemo (t : Tm) (s : Squash TOneSt) (k : Squash TOneSt → TOneRes t) : TOneRes t :=
  if !t.worthTable then (⟨t, rfl⟩, s) else
  withPtrAddr t (fun u =>
    s.lift (fun m =>
      match m.seen[u]? with
      | some c =>
        if h : withPtrEq c.t t (fun _ => (tmWalk c.t t).decide) (fun h => by subst h; simp) = true then
          (⟨c.t', c.h.trans (by simpa [withPtrEq] using h)⟩, Squash.mk m)
        else k (Squash.mk m)
      | none =>
        let (r, s') := k (Squash.mk m)
        s'.lift (fun m' =>
          let (r', m') := m'.share r.1
          (⟨r'.1, r'.2.trans r.2⟩, Squash.mk { m' with seen := m'.seen.insert u ⟨t, r'.1, r'.2.trans r.2⟩ }))))
    (fun _ _ => Subsingleton.elim _ _)

/-- `t` with one object for equal parts of eight nodes or more. -/
def oneTm : (t : Tm) → Squash TOneSt → TOneRes t
  | .app f a, s => tmOneMemo (.app f a) s fun s =>
    let (f', s) := oneTm f s
    let (a', s) := oneTm a s
    (⟨.app f'.1 a'.1, by rw [f'.2, a'.2]⟩, s)
  | .lam A b, s => tmOneMemo (.lam A b) s fun s =>
    let (A', s) := oneTm A s
    let (b', s) := oneTm b s
    (⟨.lam A'.1 b'.1, by rw [A'.2, b'.2]⟩, s)
  | .pi A B, s => tmOneMemo (.pi A B) s fun s =>
    let (A', s) := oneTm A s
    let (B', s) := oneTm B s
    (⟨.pi A'.1 B'.1, by rw [A'.2, B'.2]⟩, s)
  | .letE T v b, s => tmOneMemo (.letE T v b) s fun s =>
    let (T', s) := oneTm T s
    let (v', s) := oneTm v s
    let (b', s) := oneTm b s
    (⟨.letE T'.1 v'.1 b'.1, by rw [T'.2, v'.2, b'.2]⟩, s)
  | .bvar i, s => (⟨.bvar i, rfl⟩, s)
  | .sort l, s => (⟨.sort l, rfl⟩, s)
  | .const c ls, s => (⟨.const c ls, rfl⟩, s)

/-- Two large terms: both walked with a memory of their larger stored parts, then one path. -/
@[noinline] def tmFar (a b : Tm) : Decidable (a = b) :=
  let (x, s) := oneTm a (Squash.mk {})
  let (y, _) := oneTm b s
  match tmWalk x.1 y.1 with
  | .isTrue h => .isTrue (by rw [← x.2, ← y.2, h])
  | .isFalse h => .isFalse (fun e => h (by rw [x.2, y.2, e]))

/-- `tmDec`, `d` levels deep part by part, then `tmFar`. -/
def tmDecTo : Nat → (a b : Tm) → Decidable (a = b)
  | d, a, b => withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    if a.size < 1000 then tmWalk a b else
    if hh : a.hcode ≠ b.hcode then .isFalse (fun e => hh (by rw [e])) else
    match d with
    | 0 => tmFar a b
    | d + 1 =>
      match a, b with
      | .app f x, .app g y =>
        match tmDecTo d x y with
        | .isTrue h => match tmDecTo d f g with
          | .isTrue h' => .isTrue (by rw [h, h'])
          | .isFalse h' => .isFalse (by simp [h'])
        | .isFalse h => .isFalse (by simp [h])
      | .lam f x, .lam g y =>
        match tmDecTo d x y with
        | .isTrue h => match tmDecTo d f g with
          | .isTrue h' => .isTrue (by rw [h, h'])
          | .isFalse h' => .isFalse (by simp [h'])
        | .isFalse h => .isFalse (by simp [h])
      | .pi f x, .pi g y =>
        match tmDecTo d x y with
        | .isTrue h => match tmDecTo d f g with
          | .isTrue h' => .isTrue (by rw [h, h'])
          | .isFalse h' => .isFalse (by simp [h'])
        | .isFalse h => .isFalse (by simp [h])
      | a, b => tmFar a b

/-- **Are two terms equal?** One object: at once. Else part by part (`tmWalk`), or for larger terms with equal hashes with a memory of the larger stored parts (`tmFar`).
-/
def tmDec (a b : Tm) : Decidable (a = b) := tmDecTo 3 a b

instance : DecidableEq Tm := tmDec

/-! ## Contexts -/

/-- A context, innermost first. -/
inductive Ctx where
  | nil
  | cons (A : Tm) (Γ : Ctx)
with
  /-- A hash. Proofs use it in one way: contexts with different hashes are different. -/
  @[computed_field] hcode : Ctx → UInt64
    | .nil => 101
    | .cons A Γ => mixHash A.hcode Γ.hcode
  /-- How many entries. -/
  @[computed_field] len : Ctx → Nat
    | .nil => 0
    | .cons _ Γ => Γ.len + 1

/-- con-leche's context. -/
def Ctx.toExprs : Ctx → List Expr
  | .nil => []
  | .cons A Γ => A.toExpr :: Γ.toExprs

@[simp] theorem Ctx.toExprs_nil : Ctx.nil.toExprs = [] := rfl
@[simp] theorem Ctx.toExprs_cons (A : Tm) (Γ : Ctx) : (Ctx.cons A Γ).toExprs = A.toExpr :: Γ.toExprs := rfl

/-- The type of a variable, with the fact about con-leche's context. -/
def Ctx.get? : (Γ : Ctx) → (i : Nat) → Option {A : Tm // Γ.toExprs[i]? = some A.toExpr}
  | .nil, _ => none
  | .cons A _, 0 => some ⟨A, rfl⟩
  | .cons _ Γ, i + 1 =>
    match Γ.get? i with
    | some ⟨A, h⟩ => some ⟨A, by simpa using h⟩
    | none => none

/-- The entry at a position, or that there is none. -/
def Ctx.at? : (Γ : Ctx) → (i : Nat) → {o : Option Tm // Γ.toExprs[i]? = o.map Tm.toExpr}
  | .nil, _ => ⟨none, by simp⟩
  | .cons A _, 0 => ⟨some A, rfl⟩
  | .cons _ Γ, i + 1 => ⟨(Γ.at? i).1, by rw [Ctx.toExprs_cons, List.getElem?_cons_succ]; exact (Γ.at? i).2⟩

theorem Ctx.len_eq : ∀ Γ : Ctx, Γ.len = Γ.toExprs.length
  | .nil => rfl
  | .cons _ Γ => by rw [Ctx.len, Ctx.len_eq Γ, Ctx.toExprs_cons, List.length_cons]

/-- The first `n` entries. -/
def Ctx.take : Nat → Ctx → Ctx
  | 0, _ => .nil
  | _ + 1, .nil => .nil
  | n + 1, .cons A Γ => .cons A (Γ.take n)

/-- What is left without the first `n` entries. -/
def Ctx.drop : Nat → Ctx → Ctx
  | 0, Γ => Γ
  | _ + 1, .nil => .nil
  | n + 1, .cons _ Γ => Γ.drop n

theorem Ctx.toExprs_drop : ∀ (n : Nat) (Γ : Ctx), (Γ.drop n).toExprs = Γ.toExprs.drop n
  | 0, _ => rfl
  | _ + 1, .nil => rfl
  | n + 1, .cons _ Γ => Ctx.toExprs_drop n Γ

theorem Ctx.take_append : ∀ (n : Nat) (Γ : Ctx), ∃ Δ, Γ.toExprs = (Γ.take n).toExprs ++ Δ
  | 0, Γ => ⟨Γ.toExprs, rfl⟩
  | _ + 1, .nil => ⟨[], rfl⟩
  | n + 1, .cons A Γ => by
    obtain ⟨Δ, h⟩ := take_append n Γ
    exact ⟨Δ, by rw [Ctx.toExprs_cons, h]; rfl⟩

/-- How many entries a term with free indices below `p` can reach: its own variables, the variables their types
mention, and so on (`i` entries passed). -/
def Ctx.reach : Ctx → (i p : Nat) → Nat
  | .nil, _, p => p
  | .cons A Γ, i, p => if i < p then Γ.reach (i + 1) (max p (A.loose + i + 1)) else p

/-- The part of the context a term with free indices below `p` can reach; the rest is entries at the end. -/
def Ctx.trim (Γ : Ctx) (p : Nat) : {G : Ctx // ∃ Δ, Γ.toExprs = G.toExprs ++ Δ} :=
  let q := Γ.reach 0 p
  if q < Γ.len then ⟨Γ.take q, Γ.take_append q⟩ else ⟨Γ, [], by simp⟩

def ctxDec : (a b : Ctx) → Decidable (a = b)
  | a, b => withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    if hh : a.hcode ≠ b.hcode then .isFalse (fun e => hh (by rw [e])) else
    match a, b with
    | .nil, .nil => .isTrue rfl
    | .cons x xs, .cons y ys =>
      match tmDec x y with
      | .isTrue h => match ctxDec xs ys with
        | .isTrue h' => .isTrue (by rw [h, h'])
        | .isFalse h' => .isFalse (by simp [h'])
      | .isFalse h => .isFalse (by simp [h])
    | .nil, .cons _ _ => .isFalse (by simp)
    | .cons _ _, .nil => .isFalse (by simp)

/-! ## From con-leche's terms

A term read from a file is stored once for each part it repeats, so the conversion must not walk it as a tree.
It remembers the parts it has met by their address (`withPtrAddr`, Lean core's, which asks for a proof that the
result is the same whatever the address is). The proof: the result's type has at most one element, because the map
is one-to-one and the memory is under `Squash`. A second table, `Pool`, gives equal terms one object in memory, so
that two copies of one stored part compare at once; it is kept from declaration to declaration (`PEnv.pool`). -/

/-- Terms by hash. A tree, so that a longer pool and the pool it grew from share their parts. -/
abbrev Pool := Std.TreeMap UInt64 (List Tm)

/-- The pool's object for a term, if it has one. -/
def Pool.pick (t : Tm) : List Tm → Option {t' : Tm // t' = t}
  | [] => none
  | x :: xs =>
    match tmDec x t with
    | .isTrue h => some ⟨x, h⟩
    | .isFalse _ => Pool.pick t xs

/-- The pool's object for a term, put there if it had none. -/
def Pool.share (p : Pool) (t : Tm) : {t' : Tm // t' = t} × Pool :=
  let l := p.getD t.hcode []
  match Pool.pick t l with
  | some r => (r, p)
  | none => (⟨t, rfl⟩, p.insert t.hcode (t :: l))

/-- A converted part. -/
structure Conv where
  e : Expr
  t : Tm
  h : t.toExpr = e

/-- The conversion's memory: the parts met, of terms and of levels, by address, and the pool. -/
structure ConvSt where
  seen : Std.HashMap USize Conv := {}
  levels : LMem Lev.alg := LMem.none _
  pool : Pool

/-- The conversion's result: the term, and the memory where no proof can look into it. -/
abbrev ConvRes (e : Expr) := {t : Tm // t.toExpr = e} × Squash ConvSt

instance (e : Expr) : Subsingleton (ConvRes e) :=
  ⟨fun ⟨a, s⟩ ⟨b, t⟩ => by
    have h1 : a = b := Subtype.ext (Tm.toExpr_inj (a.2.trans b.2.symm))
    have h2 : s = t := Subsingleton.elim s t
    rw [h1, h2]⟩

/-- What is left of an allowance of nodes after a list of levels, walked as trees. -/
def listRoom : List Level → Nat → Nat
  | l :: ls, n + 1 => listRoom ls (Level.room l (n + 1))
  | _, n => n

/-- What is left of an allowance of nodes after `e`, walked as a tree, those of its levels among them: `0` when `e` has as many as
were allowed, or more. It stops there. (Until 0.9.2 a level counted as one, and a constant with one long level was converted, and looked up in the
pool, at every use.) -/
def exprRoom : Expr → Nat → Nat
  | _, 0 => 0
  | .app f a, n + 1 => exprRoom a (exprRoom f n)
  | .lam A b, n + 1 => exprRoom b (exprRoom A n)
  | .pi A B, n + 1 => exprRoom B (exprRoom A n)
  | .letE T v b, n + 1 => exprRoom b (exprRoom v (exprRoom T n))
  | .const _ ls, n + 1 => listRoom ls n
  | .sort l, n + 1 => Level.room l n
  | .bvar _, n + 1 => n

/-- Convert `e` by `k` unless it was met before. A small `e` is converted again (`Tm.worthTable`). -/
@[inline] def convMemo (e : Expr) (s : Squash ConvSt) (k : Squash ConvSt → ConvRes e) : ConvRes e :=
  if exprRoom e 8 > 0 then k s else
  withPtrAddr e (fun u =>
    s.lift (fun m =>
      match m.seen[u]? with
      | some c =>
        if h : withPtrEq c.e e (fun _ => decide (c.e = e)) (fun h => by simp [h]) = true then
          (⟨c.t, c.h.trans (of_decide_eq_true (by simpa [withPtrEq] using h))⟩, Squash.mk m)
        else k (Squash.mk m)
      | none =>
        let (r, s') := k (Squash.mk m)
        s'.lift (fun m' =>
          let (⟨t, ht⟩, p) := m'.pool.share r.1
          (⟨t, ht ▸ r.2⟩, Squash.mk { m' with seen := m'.seen.insert u ⟨e, t, ht ▸ r.2⟩, pool := p }))))
    (fun _ _ => Subsingleton.elim _ _)

instance (t : Tm) : Subsingleton {t' : Tm // t' = t} := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩

/-- What is kept of the conversions: only the pool, where no proof can look into it. -/
abbrev SPool := Squash Pool

/-- The pool's object for `t` if it has one, else `t`. -/
def SPool.pick (p : SPool) (t : Tm) : {t' : Tm // t' = t} :=
  p.lift fun p => (Pool.pick t (p.getD t.hcode [])).getD ⟨t, rfl⟩

instance (l : Level) : Subsingleton ({u : Lev // u.l = l} × Squash ConvSt) :=
  ⟨fun ⟨a, s⟩ ⟨b, t⟩ => by
    have h1 : a = b := Subtype.ext (Lev.ext (a.2.trans b.2.symm))
    have h2 : s = t := Subsingleton.elim s t
    rw [h1, h2]⟩

/-- A level converted, its larger stored parts remembered for the whole conversion. -/
def convLevel (l : Level) (s : Squash ConvSt) : {u : Lev // u.l = l} × Squash ConvSt :=
  if Level.room l 8 > 0 then (⟨Lev.alg.fold l, Lev.alg_fold l⟩, s) else
  s.lift fun m => let (u, k) := Lev.ofLevelGo l m.levels; (u, Squash.mk { m with levels := k })

def convLevels : (ls : List Level) → Squash ConvSt → {us : List Lev // lvs us = ls} × Squash ConvSt
  | [], s => (⟨[], rfl⟩, s)
  | l :: ls, s =>
    let (u, s) := convLevel l s
    let (us, s) := convLevels ls s
    (⟨u.1 :: us.1, by
      show u.1.l :: lvs us.1 = l :: ls
      rw [u.2, us.2]⟩, s)

/-- One object for equal nodes, when the node is worth it. -/
def convLeaf {e : Expr} (r : ConvRes e) : ConvRes e :=
  if !r.1.1.worthTable then r else
  r.2.lift fun m => let (⟨t, ht⟩, p) := m.pool.share r.1.1; (⟨t, ht ▸ r.1.2⟩, Squash.mk { m with pool := p })

/-- con-leche's term `e` as the core's. -/
def convGo : (e : Expr) → Squash ConvSt → ConvRes e
  | .bvar i, s => (⟨.bvar i, rfl⟩, s)
  | .sort l, s => convMemo (.sort l) s fun s => let (u, s) := convLevel l s; convLeaf (⟨.sort u.1, congrArg Expr.sort u.2⟩, s)
  | .const c ls, s => convMemo (.const c ls) s fun s =>
    let (us, s) := convLevels ls s; convLeaf (⟨.const c us.1, congrArg (Expr.const c) us.2⟩, s)
  | .app f a, s => convMemo (.app f a) s fun s =>
    let (f', s) := convGo f s
    let (a', s) := convGo a s
    (⟨.app f'.1 a'.1, by rw [Tm.toExpr_app, f'.2, a'.2]⟩, s)
  | .lam A b, s => convMemo (.lam A b) s fun s =>
    let (A', s) := convGo A s
    let (b', s) := convGo b s
    (⟨.lam A'.1 b'.1, by rw [Tm.toExpr_lam, A'.2, b'.2]⟩, s)
  | .pi A B, s => convMemo (.pi A B) s fun s =>
    let (A', s) := convGo A s
    let (B', s) := convGo B s
    (⟨.pi A'.1 B'.1, by rw [Tm.toExpr_pi, A'.2, B'.2]⟩, s)
  | .letE T v b, s => convMemo (.letE T v b) s fun s =>
    let (T', s) := convGo T s
    let (v', s) := convGo v s
    let (b', s) := convGo b s
    (⟨.letE T'.1 v'.1 b'.1, by rw [Tm.toExpr_letE, T'.2, v'.2, b'.2]⟩, s)

def SPool.start (p : SPool) : Squash ConvSt := p.lift (fun p => Squash.mk { pool := p })

def SPool.stop (s : Squash ConvSt) : SPool := s.lift (fun s => Squash.mk s.pool)

/-- Several terms, in one conversion. -/
def convList : (es : List Expr) → Squash ConvSt → {ts : List Tm // ts.map Tm.toExpr = es} × Squash ConvSt
  | [], s => (⟨[], rfl⟩, s)
  | e :: es, s =>
    let (t, s) := convGo e s
    let (ts, s) := convList es s
    (⟨t.1 :: ts.1, by rw [List.map_cons, t.2, ts.2]⟩, s)

/-- One term, on a pool that is not kept. -/
def toTm (p : SPool) (e : Expr) : {t : Tm // t.toExpr = e} := (convGo e p.start).1

/-- Two terms in one conversion, so that what they share stays shared. -/
def toTm2 (p : SPool) (a b : Expr) : {t : Tm // t.toExpr = a} × {t : Tm // t.toExpr = b} :=
  let (a', s) := convGo a p.start
  (a', (convGo b s).1)

/-- A list of terms, on a pool that is not kept. -/
def toTms (p : SPool) (es : List Expr) : {ts : List Tm // ts.map Tm.toExpr = es} := (convList es p.start).1

/-- A context, on a pool that is not kept. -/
def toCtxGo : (es : List Expr) → Squash ConvSt → {Γ : Ctx // Γ.toExprs = es}
  | [], _ => ⟨.nil, rfl⟩
  | e :: es, s =>
    let (t, s) := convGo e s
    let Γ := toCtxGo es s
    ⟨.cons t.1 Γ.1, by rw [Ctx.toExprs_cons, t.2, Γ.2]⟩

def toCtx (p : SPool) (es : List Expr) : {Γ : Ctx // Γ.toExprs = es} := toCtxGo es p.start

/-- (0.9.2) Entries put on a context that is there already, on a pool that is not kept. -/
def toCtxOn (p : SPool) (es : List Expr) (G : Ctx) : {Γ : Ctx // Γ.toExprs = es ++ G.toExprs} := go es p.start
where
  go : (es : List Expr) → Squash ConvSt → {Γ : Ctx // Γ.toExprs = es ++ G.toExprs}
    | [], _ => ⟨G, rfl⟩
    | e :: es, s =>
      let (t, s) := convGo e s
      let Γ := go es s
      ⟨.cons t.1 Γ.1, by rw [Ctx.toExprs_cons, t.2, Γ.2, List.cons_append]⟩

end ProvedCore
