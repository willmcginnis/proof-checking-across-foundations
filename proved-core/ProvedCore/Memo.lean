/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.8.2 (2026-12-23; first in 0.8.0): what a declaration's check has already worked out.
-/
import Std.Data.HashMap
import ProvedCore.Switch.Rules
import ProvedCore.Tm
import ProvedCore.Subst
import ProvedCore.Rename

/-!
# Tables whose entries carry their derivations

A table remembers what the check of one declaration has worked out: types (`InferE`), reducts (`RedE`), pairs
found equal (`EqE`), terms at given levels (`InstE`), and terms with a variable replaced or lifted (`SubE`,
`LiftE`). An entry holds the question, the answer, and the
fragment's derivation of that answer in the environment `E` the tables are indexed by (for the last three,
the equation), so it cannot be made without one. A lookup (`findInfer`, `findRed`, `findEq`, `findInst`, `findSub`,
`findLift`) goes by a
hash, and hands an entry back only after the stored question is shown equal to the asked
one (`tmDec`, `ctxDec`). So a hit is exactly what a run of the function would have to return: an answer with its
derivation.

Tables live for one run of the monad (one declaration; in a block's check, one step in one of its three
environments, `atEnv`). A comparison's `yes` is kept with its derivation. A `no` or a failure claims nothing and has no
derivation; (0.19.0) it is kept too, for speed (`NeqE`), when nothing in it was cut short by a budget or a depth
(`MemoSt.cuts`). A reduct always has its derivation, but may be less reduced than it could be, where a step of ι was not
taken after something only tried had run out: one that was worked out around such a try is not kept either. (Work on its share of the budget, `within`, is no such
try: where it ran out, what the ordinary rules give is kept.)
-/

namespace ProvedCore

open Fragment hiding Infer Red DefEq DefEqLams DefEqIn
open Sw

variable [Switch]

/-- An inferred type, with its derivation at every level oracle. -/
structure InferE (E : Env) where
  Γ : Ctx
  e : Tm
  T : Tm
  h : ∀ o : LevelOracle, @Infer _ o E Γ.toExprs e.toExpr T.toExpr

/-- A reduct, with its derivation. -/
structure RedE (E : Env) where
  Γ : Ctx
  e : Tm
  e' : Tm
  h : ∀ o : LevelOracle, @Red _ o E Γ.toExprs e.toExpr e'.toExpr

/-- Two terms found definitionally equal, with the derivation. -/
structure EqE (E : Env) where
  Γ : Ctx
  a : Tm
  b : Tm
  h : ∀ o : LevelOracle, @DefEq _ o E Γ.toExprs a.toExpr b.toExpr

/-- A term at given levels, with the equation. -/
structure InstE where
  ps : List Name
  ls : List Lev
  e : Tm
  r : Tm
  h : r.toExpr = e.toExpr.instL ps (lvs ls)

/-- A term with variables replaced (`subAt`), with the equation. -/
structure SubE where
  rs : Ctx
  d : Nat
  e : Tm
  r : Tm
  h : r.toExpr = subAt e.toExpr rs.toExprs d

/-- A term lifted (`Expr.liftN`), with the equation. -/
structure LiftE where
  n : Nat
  k : Nat
  e : Tm
  r : Tm
  h : r.toExpr = e.toExpr.liftN n k

/-- (0.19.0) Two terms that were not shown equal: for how much was asked (`Ask`: 0, only tried; 1, a `yes`; 2, a full answer), and what was answered (`none`: a decisive no; else why it is not known). `passed`: whether they are proofs was
passed over at the start, as only a full question does (`proofsFirst`): then it answers for full questions alone. -/
structure NeqE where
  Γ : Ctx
  a : Tm
  b : Tm
  ask : Nat
  passed : Bool
  why : Option String

/-- (0.19.0) Which entries of a context a smaller one has: for each of these, the innermost first, how many are left out just before it. As long as the smaller context, not the larger. Each node keeps a hash, how many of the innermost entries
come with none left out, and its length. -/
inductive Gaps where
  | nil
  | cons (g : Nat) (gs : Gaps)
with
  @[computed_field] hcode : Gaps → UInt64
    | .nil => 7
    | .cons g gs => mixHash (hash g) gs.hcode
  @[computed_field] front : Gaps → Nat
    | .nil => 0
    | .cons g gs => if g = 0 then gs.front + 1 else 0
  @[computed_field] len : Gaps → Nat
    | .nil => 0
    | .cons _ gs => gs.len + 1

/-- One object, or different hashes, or entry by entry. The tables hold one object for equal ones (`MemoSt.gaps`), so there it is one look. -/
def gapsDec : (a b : Gaps) → Decidable (a = b)
  | a, b => withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ =>
    if hh : a.hcode ≠ b.hcode then .isFalse (fun e => hh (by rw [e])) else
    match a, b with
    | .nil, .nil => .isTrue rfl
    | .cons x xs, .cons y ys =>
      if h : x = y then match gapsDec xs ys with
        | .isTrue h' => .isTrue (by rw [h, h'])
        | .isFalse h' => .isFalse (by simp [h'])
      else .isFalse (by simp [h])
    | .nil, .cons _ _ => .isFalse (by simp)
    | .cons _ _, .nil => .isFalse (by simp)

/-- (0.19.0) The names that the variables of a smaller context have in a larger one. -/
def th : Gaps → Nat → Nat
  | .nil, i => i
  | .cons g _, 0 => g
  | .cons g gs, i + 1 => th gs i + g + 1

/-- (0.19.0) A term under `d` binders of a smaller context, and what it is in the larger one, with the equation. -/
structure RenE where
  bs : Gaps
  d : Nat
  x : Tm
  y : Tm
  h : y.toExpr = ren (upn d (th bs)) x.toExpr

/-- (0.19.0) The part of a context that some variables need, with the fact. -/
structure ThinE where
  need : UInt64
  Γ : Ctx
  G : Ctx
  bs : Gaps
  h : Ren (th bs) G.toExprs Γ.toExprs

abbrev Tbl (α : Type) := Std.HashMap UInt64 (List α)

def Tbl.put {α : Type} (t : Tbl α) (k : UInt64) (x : α) : Tbl α :=
  t.alter k fun o => some (x :: o.getD [])

/-- The monad's state: the work budget left, and the tables. -/
structure MemoSt (E : Env) where
  left : Nat
  /-- (0.19.0) The budget the run began with, and how much of it is held back from what is being tried (`trying`, `capped`): so `start - held - left` were spent. -/
  start : Nat := left
  held : Nat := 0
  /-- (0.19.0) What was spent on two kinds of work that the core can do without: smaller contexts (`place`, Thin.lean), and operations reduced by the shape of their numbers (`callRed`, `subRed`, NumDrop.lean). Each has its share of the budget (`within`, Basics.lean). -/
  thinCost : Nat := 0
  numCost : Nat := 0
  /-- (0.19.0) How many times two terms were tried as proofs (`proofsFirst`, Typing.lean) and the ticks for it ran out: the next try gets fewer. -/
  proofsOut : Nat := 0
  infers : Tbl (InferE E) := {}
  cores : Tbl (RedE E) := {}
  whnfs : Tbl (RedE E) := {}
  eqs : Tbl (EqE E) := {}
  /-- (0.19.0) Comparisons that did not say yes, each only when no budget and no depth had a part in it (`cuts`). -/
  neqs : Tbl NeqE := {}
  /-- (0.19.0) How many times something that was only tried ran out of its ticks or of depth (`trying`, `capped`, Basics.lean). A reduct worked out, or a comparison that failed, while this number grew is not kept: another attempt may reach more. -/
  cuts : Nat := 0
  insts : Tbl InstE := {}
  subs : Tbl SubE := {}
  lifts : Tbl LiftE := {}
  /-- (0.19.0) Terms taken to a smaller context, by the term in the larger one, and back, by the term in the smaller one. -/
  thinned : Tbl RenE := {}
  thickened : Tbl RenE := {}
  /-- (0.19.0) Contexts taken to what some of their variables need. -/
  thinCtxs : Tbl ThinE := {}
  /-- (0.19.0) What was left out in each, one object for equal ones. -/
  gaps : Tbl Gaps := {}
  /-- Every node made in this run, one object for equal terms (`share`, `Basics.lean`). -/
  nodes : Tbl Tm := {}
  /-- The parts of contexts that were copied out in this run (`part`, `Basics.lean`), one object for equal ones. -/
  ctxs : Tbl Ctx := {}
  /-- (0.9.0) How many attempts at arithmetic (`capped`, `Basics.lean`) ran out of their own cap or of depth: the next gets less. -/
  lost : Nat := 0
  /-- (0.15.0) With the switch off: was a place reached where the rule for structure eta would have been asked (`want`, `StructEta.lean`)? When none was, a run with the switch on, in the same environment, is the same run. -/
  wanted : Bool := false
  /-- The stored constants' terms (`PEnv.pool`). -/
  pool : SPool

/-- The hash of a question about `e` in `Γ`. -/
@[inline] def keyHash (Γ : Ctx) (e : Tm) : UInt64 := mixHash Γ.hcode e.hcode

def findInfer {E : Env} (Γ : Ctx) (e : Tm) : List (InferE E) →
    Option {T : Tm // ∀ o : LevelOracle, @Infer _ o E Γ.toExprs e.toExpr T.toExpr}
  | [] => none
  | x :: xs =>
    match tmDec x.e e with
    | .isTrue he => match ctxDec x.Γ Γ with
      | .isTrue hg => some ⟨x.T, by have := x.h; rw [he, hg] at this; exact this⟩
      | .isFalse _ => findInfer Γ e xs
    | .isFalse _ => findInfer Γ e xs

def findRed {E : Env} (Γ : Ctx) (e : Tm) : List (RedE E) →
    Option {e' : Tm // ∀ o : LevelOracle, @Red _ o E Γ.toExprs e.toExpr e'.toExpr}
  | [] => none
  | x :: xs =>
    match tmDec x.e e with
    | .isTrue he => match ctxDec x.Γ Γ with
      | .isTrue hg => some ⟨x.e', by have := x.h; rw [he, hg] at this; exact this⟩
      | .isFalse _ => findRed Γ e xs
    | .isFalse _ => findRed Γ e xs

def findEq {E : Env} (Γ : Ctx) (a b : Tm) : List (EqE E) →
    Option (PLift (∀ o : LevelOracle, @DefEq _ o E Γ.toExprs a.toExpr b.toExpr))
  | [] => none
  | x :: xs =>
    match tmDec x.a a with
    | .isTrue ha => match tmDec x.b b with
      | .isTrue hb => match ctxDec x.Γ Γ with
        | .isTrue hg => some ⟨by have := x.h; rw [ha, hb, hg] at this; exact this⟩
        | .isFalse _ => findEq Γ a b xs
      | .isFalse _ => findEq Γ a b xs
    | .isFalse _ => findEq Γ a b xs

/-- (0.19.0) Was it asked before for as much, and not shown? -/
def findNeq (Γ : Ctx) (a b : Tm) (ask : Nat) : List NeqE → Option (Option String)
  | [] => none
  | x :: xs =>
    if x.ask < ask || (x.passed && ask < x.ask) then findNeq Γ a b ask xs else
    match tmDec x.a a, tmDec x.b b, ctxDec x.Γ Γ with
    | .isTrue _, .isTrue _, .isTrue _ => some x.why
    | _, _, _ => findNeq Γ a b ask xs

def pickGaps (G : Gaps) : List Gaps → Option {G' : Gaps // G' = G}
  | [] => none
  | x :: xs =>
    match gapsDec x G with
    | .isTrue h => some ⟨x, h⟩
    | .isFalse _ => pickGaps G xs

def pickCtx (G : Ctx) : List Ctx → Option {G' : Ctx // G' = G}
  | [] => none
  | x :: xs =>
    match ctxDec x G with
    | .isTrue h => some ⟨x, h⟩
    | .isFalse _ => pickCtx G xs

def findInst (ps : List Name) (ls : List Lev) (e : Tm) : List InstE →
    Option {r : Tm // r.toExpr = e.toExpr.instL ps (lvs ls)}
  | [] => none
  | x :: xs =>
    match tmDec x.e e with
    | .isTrue he =>
      if hp : x.ps = ps then
        match levsDec x.ls ls with
        | .isTrue hl => some ⟨x.r, by rw [x.h, he, hl, hp]⟩
        | .isFalse _ => findInst ps ls e xs
      else findInst ps ls e xs
    | .isFalse _ => findInst ps ls e xs

def findSub (rs : Ctx) (d : Nat) (e : Tm) : List SubE → Option {r : Tm // r.toExpr = subAt e.toExpr rs.toExprs d}
  | [] => none
  | x :: xs =>
    if hd : x.d = d then
      match tmDec x.e e with
      | .isTrue he => match ctxDec x.rs rs with
        | .isTrue ha => some ⟨x.r, by rw [x.h, he, ha, hd]⟩
        | .isFalse _ => findSub rs d e xs
      | .isFalse _ => findSub rs d e xs
    else findSub rs d e xs

def findLift (n k : Nat) (e : Tm) : List LiftE → Option {r : Tm // r.toExpr = e.toExpr.liftN n k}
  | [] => none
  | x :: xs =>
    if hk : x.k = k ∧ x.n = n then
      match tmDec x.e e with
      | .isTrue he => some ⟨x.r, by rw [x.h, he, hk.1, hk.2]⟩
      | .isFalse _ => findLift n k e xs
    else findLift n k e xs

def findThinned (bs : Gaps) (d : Nat) (y : Tm) : List RenE → Option {x : Tm // y.toExpr = ren (upn d (th bs)) x.toExpr}
  | [] => none
  | e :: es =>
    if hk : e.d = d then
      match gapsDec e.bs bs, tmDec e.y y with
      | .isTrue hb, .isTrue h => some ⟨e.x, by have := e.h; rw [h, hk, hb] at this; exact this⟩
      | _, _ => findThinned bs d y es
    else findThinned bs d y es

def findThickened (bs : Gaps) (d : Nat) (x : Tm) : List RenE → Option {y : Tm // y.toExpr = ren (upn d (th bs)) x.toExpr}
  | [] => none
  | e :: es =>
    if hk : e.d = d then
      match gapsDec e.bs bs, tmDec e.x x with
      | .isTrue hb, .isTrue h => some ⟨e.y, by have := e.h; rw [h, hk, hb] at this; exact this⟩
      | _, _ => findThickened bs d x es
    else findThickened bs d x es

def findThinCtx (need : UInt64) (Γ : Ctx) : List ThinE → Option {p : Ctx × Gaps // Ren (th p.2) p.1.toExprs Γ.toExprs}
  | [] => none
  | e :: es =>
    if e.need = need then
      match ctxDec e.Γ Γ with
      | .isTrue h => some ⟨(e.G, e.bs), by have := e.h; rw [h] at this; exact this⟩
      | .isFalse _ => findThinCtx need Γ es
    else findThinCtx need Γ es

end ProvedCore
