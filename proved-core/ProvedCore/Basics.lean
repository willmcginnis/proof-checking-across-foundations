/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.1.0 (2026-11-29). Adapted from the small checker's
`checker/Checker/Core.lean` at commit a87db5ac1 (the monad, spines).
-/
import ProvedCore.Switch.Contains
import ProvedCore.LevelDefs
import ProvedCore.Memo
import ProvedCore.Weaken

/-!
# The monad, the judgements at every oracle, spines

**The monad** is the small checker's: a run has a work budget (the ticked
term walks spend one tick per node, those along a telescope in
`InductSpec` one per Π binder; each call of `infer`, `whnfCore` and
`defEq` and each δ step, `unfold?`, spends one; the pure walks, such as
`specOfE`, `okGo`, `sizeLe` and the annotation consumption, spend none) and
every recursion carries a depth bound, so a run always ends; running out
of either is a decline. (What was measured is in `README.md`, "What a run costs".) (0.8.0) A run also has tables of what it has
worked
out (`Memo.lean`); a hit spends one tick, so a budget goes further than
0.3.2's. A failure is `reject` (a definite violation),
`decline` (no claim) or `limit` (a bound ran out, also a decline).

**Proved by construction.** Inference, reduction and equality each return, with a
successful answer, a derivation of the fragment's judgement for it (`Rules.lean`):
`Der` for `Infer`, `DerRed` for `Red`, `DerEq` for `DefEq`, each at
*every* level oracle. No function consults an oracle: level comparisons
use our own procedure, proved sound (`LevelSound.lean`), and the
fragment's rules use oracle verdicts only as premises `… = true`, which a
sound `true` gives at every oracle. A failure carries nothing: the
theorems are about acceptance only.
-/

namespace ProvedCore

open Fragment hiding Infer Red DefEq DefEqLams DefEqIn
open Sw

variable [Switch]

inductive Fail where
  | reject (msg : String)
  | decline (msg : String)
  | limit (msg : String)
  deriving Inhabited

def Fail.msg : Fail → String
  | .reject m => m
  | .decline m => m
  | .limit m => m

/-- The core's monad over the environment `E`: failures, and the state (`MemoSt`), the remaining work budget and
the tables, which a caught failure does not give back. (0.8.0; until 0.7.0 the state was the budget alone.) -/
abbrev CM (E : Env) := ExceptT Fail (StateM (MemoSt E))

def reject {E : Env} {α : Type} (msg : String) : CM E α := throw (.reject msg)
def decline {E : Env} {α : Type} (msg : String) : CM E α := throw (.decline msg)
def outOfDepth {E : Env} {α : Type} : CM E α := throw (.limit "depth: a term or a derivation is deeper than the checker's bound")

def tick {E : Env} : CM E Unit := do
  let z ← modifyGet fun s => (s.left == 0, { s with left := s.left - 1 })
  if z then throw (.limit "budget: the work budget for this declaration ran out")

/-- Spend `n` ticks at once. -/
def spend {E : Env} (n : Nat) : CM E Unit := do
  let short ← modifyGet fun s => (decide (s.left < n), { s with left := s.left - n })
  if short then throw (.limit "budget: the work budget for this declaration ran out")

/-- The different parameters of a level, walked as a tree. -/
def Level.paramSet : Level → Std.HashSet Name → Std.HashSet Name
  | .zero, s => s
  | .succ l, s => paramSet l s
  | .max a b, s => paramSet b (paramSet a s)
  | .imax a b, s => paramSet b (paramSet a s)
  | .param n, s => s.insert n

/-- What `isZeroIn` walks of a level, and what all the uses of it in the normal form of a level walk together (at each `imax`
its second argument again). -/
def Level.zeroSteps : Level → Nat × Nat
  | .zero => (1, 0)
  | .succ l => (1, (zeroSteps l).2)
  | .max a b => let (x, m) := zeroSteps a; let (y, n) := zeroSteps b; (x + y + 1, m + n)
  | .imax a b => let (_, m) := zeroSteps a; let (y, n) := zeroSteps b; (y + 1, m + n + y)
  | .param _ => (1, 0)

/-- (0.9.2) How many terms the normal form of a level has at most, of `k` different parameters, in the branch where the parameters `zs` are zero,
and the most names that are compared to make it: at each `max` and `imax` every term of the second part is looked for among those already there.
(0.9.3) An `imax` whose second argument is zero in the branch has none: `Level.nf` does not go into it. In 0.9.2 it was charged in every branch, and
a valid file could run out of the budget for work that is never done. -/
def Level.mergeSteps (k : Nat) (zs : List Name) : Level → Nat × Nat
  | .zero => (0, 0)
  | .succ l => mergeSteps k zs l
  | .max a b => let (x, m) := mergeSteps k zs a; let (y, n) := mergeSteps k zs b; (min k (x + y), m + n + y * min k (x + y))
  | .imax a b =>
    if ProvedCore.Level.isZeroIn zs b then (0, 0)
    else let (x, m) := mergeSteps k zs a; let (y, n) := mergeSteps k zs b; (min k (x + y), m + n + y * min k (x + y))
  | .param n => if zs.contains n then (0, 0) else (1, 0)

/-- Charge a comparison of two levels (`LevelDefs.lean`) before it is made. It walks both as trees, once for each way
to make some of the parameters it splits on zero (up to `2 ^ splitCap`; above the cap it stops at once). At a node it goes
through a list no longer than the `k` different parameters, and at an `imax` through its second argument once more
(`Level.zeroSteps`). Of fewer than 12 nodes together: nothing. Else one tick for every 16 nodes; one for every 1024 of the
`n * k` steps that find what to split on; and, for each way, one for every 1024 of `n * (1 + k / 8)` and of the second walks, and (0.9.2) one for
every 128 names that joining two normal forms may compare in it (`Level.mergeSteps`; until 0.9.1 that was taken for `n * k / 8` steps too, and it can be
the cube of the number of parameters). So a level that is small as stored and huge as a tree (the sort of a tower of function types) ends the run on its budget. -/
def chargeLevels {E : Env} (a b : Level) : CM E Unit := do
  if Level.room b (Level.room a 12) > 0 then return ()
  let most := 16 * ((← get).left + 1)
  let n := most - Level.room b (Level.room a most)
  spend (n / 16)
  let k := (Level.paramSet b (Level.paramSet a {})).size
  spend (n * k / 1024)
  let s := (ProvedCore.Level.splitParams a b).length
  if s ≤ ProvedCore.Level.splitCap then
    spend ((n * (1 + k / 8) + (Level.zeroSteps a).2 + (Level.zeroSteps b).2) * 2 ^ s / 1024)
    let ways := ProvedCore.Level.subsets (ProvedCore.Level.splitParams a b)
    spend (ways.foldl (fun n zs => n + (Level.mergeSteps k zs a).2 + (Level.mergeSteps k zs b).2) 0 / 128)

/-- A walk of a level by its stored parts (parameters declared, or replaced): a tick for every 16 nodes it has as a tree,
which are at least as many as it is stored in (counted up to `Lev.big`, about a million). -/
def chargeWalk {E : Env} (u : Lev) : CM E Unit := do
  if u.size ≥ 16 then spend (u.size / 16)

/-- `n` places of a list gone through at once: a tick for every 8. -/
def chargeList {E : Env} (n : Nat) : CM E Unit := do
  if n ≥ 8 then spend (n / 8)

/-- `chargeWalk` for each of several levels, and the list. -/
def chargeWalks {E : Env} (us : List Lev) : CM E Unit := do
  chargeList us.length
  us.forM chargeWalk

/-- `chargeLevels` for each pair, and the lists. -/
def chargeLevelLists {E : Env} (as bs : List Lev) : CM E Unit := do
  chargeList as.length
  go as bs
where
  go : List Lev → List Lev → CM E Unit
    | a :: as, b :: bs => do chargeLevels a.l b.l; go as bs
    | _, _ => pure ()

/-- What is left of an allowance of nodes after a level, of which at most 4096 count, so that a level stored in shared parts and huge as a tree is not
charged as the tree. -/
def levelRoom (l : Level) (n : Nat) : Nat := let m := min n 4096; n - (m - Level.room l m)

/-- What is left of an allowance of nodes after `e`, walked as a tree, the nodes of its levels among them (`levelRoom`): `0` when it has as
many as were allowed, or more. -/
def nodesRoom : Expr → Nat → Nat
  | _, 0 => 0
  | .app f a, n + 1 => nodesRoom a (nodesRoom f n)
  | .lam A b, n + 1 => nodesRoom b (nodesRoom A n)
  | .pi A B, n + 1 => nodesRoom B (nodesRoom A n)
  | .letE T v b, n + 1 => nodesRoom b (nodesRoom v (nodesRoom T n))
  | .sort u, n + 1 => levelRoom u n
  | .const _ ls, n + 1 => ls.foldl (fun n l => levelRoom l n) n
  | .bvar _, n + 1 => n

/-- (0.9.2) Several of con-leche's terms gone through once more, as the check of an inductive block does for each field, constructor, binder and rule: a
tick for every 16 nodes they have as trees, those of their levels among them. -/
def chargeNodes {E : Env} (es : List Expr) : CM E Unit := do
  let most := 16 * ((← get).left + 1)
  spend ((most - es.foldl (fun n e => nodesRoom e n) most) / 16)

/-- One object for equal terms: `t` itself when no equal term was made before in this run or is stored, else that
one. So two equal terms are nearly always one object, and comparing them (`tmDec`) is one step. Only speed depends
on it. A small term is not shared (`Tm.worthTable`). -/
def share {E : Env} (t : Tm) : CM E {t' : Tm // t' = t} := do
  if !t.worthTable then return ⟨t, rfl⟩
  let known := (← get).nodes.getD t.hcode []
  match Pool.pick t known with
  | some r => pure r
  | none =>
    let r := (← get).pool.pick t
    modify fun s => { s with nodes := s.nodes.put t.hcode r.1 }
    pure r

/-- The part of the context `Γ` that a term with free indices below `p` can reach (`Ctx.trim`). It is `Γ` itself or a
copy; a copy is kept once for equal ones, and costs a tick for every 64 entries, since the tables keep it. The search for it goes
through as many entries, a tick for every 512. -/
def part {E : Env} (Γ : Ctx) (p : Nat) : CM E {G : Ctx // ∃ Δ, Γ.toExprs = G.toExprs ++ Δ} := do
  let ⟨G, hG⟩ := Γ.trim p
  if G.len == Γ.len then
    if G.len ≥ 512 then spend (G.len / 512)
    return ⟨G, hG⟩
  if G.len ≥ 64 then spend (G.len / 64)
  match pickCtx G ((← get).ctxs.getD G.hcode []) with
  | some ⟨G', h⟩ => pure ⟨G', by rw [h]; exact hG⟩
  | none =>
    modify fun s => { s with ctxs := s.ctxs.put G.hcode G }
    pure ⟨G, hG⟩

/-- A step on a spine makes a node, or a place in a list, for each argument: a tick for every 8 of them. -/
def chargeArgs {E : Env} (as : List Tm) : CM E Unit := chargeList as.length

/-- How many arguments a spine has, and levels its head. -/
def Tm.argCount : Tm → Nat
  | .app f _ => argCount f + 1
  | .const _ ls => ls.length
  | _ => 0

/-- The spine of `e` walked, and its head's levels counted: a tick for every 8. -/
def chargeSpine {E : Env} (e : Tm) : CM E Unit := chargeList e.argCount

/-- `Tm.mkAppN`, every node shared. The caller has charged the arguments (`chargeArgs`). -/
def shareApps {E : Env} : (f : Tm) → (as : List Tm) → CM E {t : Tm // t = Tm.mkAppN f as}
  | f, [] => pure ⟨f, rfl⟩
  | f, a :: as => do
    let ⟨g, hg⟩ ← share (.app f a)
    let ⟨t, ht⟩ ← shareApps g as
    pure ⟨t, by rw [ht, hg]; rfl⟩

/-- The answer of a comparison: `yes` with its derivation, a decisive
`no`, or `unk` (a rule left out might apply). -/
inductive R (P : Prop) where
  | yes (h : P)
  | no
  | unk (why : String)

def R.map {P Q : Prop} (f : P → Q) : R P → R Q
  | .yes h => .yes (f h)
  | .no => .no
  | .unk w => .unk w

/-- Run `x`, returning its failure instead of raising it. -/
def attempt {E : Env} {α : Type} (x : CM E α) : CM E (Except Fail α) :=
  tryCatch (Except.ok <$> x) (fun e => pure (.error e))

/-- Run a comparison that is only tried, on at most `cap` ticks: what it spends is spent, and running out of them, or
of depth, is no answer, not the end of the run. The caller must go on with another attempt that has no such cap. When it is
the budget around it that ran out (the run's, or that of a try this one is part of), nothing is answered here: the failure
goes on to whoever gave that budget. So no function in between can take a budget that ran out for an answer about its
terms, and keep it in a table (until 0.8.1 one could). -/
def trying {E : Env} {P : Prop} (cap : Nat) (x : CM E (R P)) : CM E (R P) := do
  let left := (← get).left
  let give := min cap left
  modify fun s => { s with left := give, held := s.held + (left - give) }
  let r ← attempt x
  modify fun s => { s with left := left - (give - s.left), held := s.held - (left - give) }
  match r with
  | .ok r => pure r
  | .error (.limit m) =>
    if (← get).left = 0 then throw (.limit m)
    modify fun s => { s with cuts := s.cuts + 1 }
    pure (.unk m)
  | .error e => pure (.unk e.msg)

/-- (0.9.0) Run an attempt at arithmetic on at most `cap` ticks, and on at most `cap / (n + 1)` after `n` attempts that gave up, so that
`n` of them together cost no more than `cap * (1 + 1/2 + .. + 1/n)`. `none`: it ran out of them, or of depth, or failed; the caller
must go on by the ordinary rules. What it spends is spent. As in `trying`, a budget around it that ran out is not answered
here: the failure goes on to whoever gave that budget. `MemoSt.lost` counts the attempts that ended so, and what is
worked out around one is not kept in a table (`MemoSt.cuts`). -/
def capped {E : Env} {α : Type} (cap : Nat) (x : CM E α) : CM E (Option α) := do
  let s ← get
  let left := s.left
  let give := min (cap / (s.lost + 1)) left
  modify fun s => { s with left := give, held := s.held + (left - give) }
  let r ← attempt x
  modify fun s => { s with left := left - (give - s.left), held := s.held - (left - give) }
  match r with
  | .ok r => pure (some r)
  | .error e =>
    if e matches .limit _ then
      if (← get).left = 0 then throw e
    modify fun s => { s with lost := s.lost + 1, cuts := s.cuts + 1 }
    pure none

/-- (0.19.0) How much more may be spent on a kind of work that the core can do without, `cost` having been spent on it: so that it is never more than half of all that the run has spent, and half of `free`. -/
def MemoSt.room {E : Env} (s : MemoSt E) (cost free : Nat) : Nat := (s.start - s.held - s.left) + free - 2 * cost

/-- (0.19.0) Run work that the core can do without on its share of the budget (`MemoSt.room`): it is begun when there is room with `gate`, and stopped where there is none with `free`, which is more, so that what is begun is mostly also
finished. `none`: it was not begun, or its share ran out, or the work went out of depth, and the caller goes the way that it would have gone without this work. What was spent is
counted however it ends. As in `trying`, a budget around it that ran out is not answered here. `cost` and `set`: what was spent on this kind of work so far; when such work is done inside such work it is counted once. `none` is no answer about a
term, and the ordinary rules' answer is kept in the tables, so this is no cut (`MemoSt.cuts`); a reduct kept so can be one step less reduced than this work would have made it. -/
def within {E : Env} {α : Type} (gate free : Nat) (cost : MemoSt E → Nat) (set : MemoSt E → Nat → MemoSt E) (x : CM E (Option α)) : CM E (Option α) := do
  let s ← get
  let left := s.left
  let before := cost s
  if s.room before gate = 0 then return none
  let give := min (s.room before free) left
  modify fun s => { s with left := give, held := s.held + (left - give) }
  let r ← attempt x
  modify fun s => set { s with left := left - (give - s.left), held := s.held - (left - give) } (before + (give - s.left))
  match r with
  | .ok r => pure r
  | .error (.limit m) =>
    if (← get).left = 0 then throw (.limit m)
    pure none
  | .error e => throw e

/-- What is asked of a comparison: any answer; only a `yes`, so that the checks that make a `no` decisive are left out (ι's
comparisons); or only a `yes`, and another attempt follows if there is none (lazy δ trying the arguments of two uses of one
definition before it unfolds them). -/
inductive Ask where
  | all
  | yes
  | tried
  deriving DecidableEq

/-- (0.19.0) How much is asked: what fails for more fails for less, but for one thing that a full question passes over (`NeqE.passed`). -/
def Ask.rank : Ask → Nat
  | .tried => 0
  | .yes => 1
  | .all => 2

/-- Is only a `yes` of use? -/
def Ask.onlyYes : Ask → Bool
  | .all => false
  | .yes => true
  | .tried => true

/-- Give the run the stored constants' terms (`PEnv.pool`) to share with. -/
def usePool {E : Env} (p : SPool) : CM E Unit := modify fun s => { s with pool := p }

/-- Run with a budget, returning also the budget it leaves (a block's
check runs its parts on one budget, as 0.3.2's one `runCM`). -/
def runCMLeft {E : Env} {α : Type} (budget : Nat) (x : CM E α) (pool : SPool := Squash.mk {}) :
    Except Fail α × Nat :=
  let (r, s) := Id.run (x.run.run { left := budget, pool })
  (r, s.left)

/-- (0.15.0) Run with a budget; and was a place reached where structure eta would have been asked (`MemoSt.wanted`)? -/
def runCMAsked {E : Env} {α : Type} (budget : Nat) (x : CM E α) (pool : SPool := Squash.mk {}) : Except Fail α × Bool :=
  let (r, s) := Id.run (x.run.run { left := budget, pool })
  (r, s.wanted)

/-- Run with a budget. -/
def runCM {E : Env} {α : Type} (budget : Nat) (x : CM E α) (pool : SPool := Squash.mk {}) : Except Fail α :=
  (runCMLeft budget x pool).1

/-- Run a step in the environment `E'` on this one's budget, with tables of its own: an entry's derivation is in
the environment it was made in, and holds in no other. -/
def atEnv {E E' : Env} {α : Type} (x : CM E' α) : CM E α := do
  let (n, pool) ← modifyGet fun s => ((s.left, s.pool), s)
  let (r, left) := runCMLeft n x pool
  modify fun s => { s with left := left }
  match r with
  | .ok a => pure a
  | .error e => throw e

/-! ## The judgements, at every level oracle -/

/-- `Infer env Γ e T` at every level oracle. -/
abbrev Der (env : Env) (Γ : List Expr) (e T : Expr) : Prop :=
  ∀ o : LevelOracle, @Infer _ o env Γ e T

/-- `Red env Γ e e'` at every level oracle. -/
abbrev DerRed (env : Env) (Γ : List Expr) (e e' : Expr) : Prop :=
  ∀ o : LevelOracle, @Red _ o env Γ e e'

/-- `DefEq env Γ a b` at every level oracle. -/
abbrev DerEq (env : Env) (Γ : List Expr) (a b : Expr) : Prop :=
  ∀ o : LevelOracle, @DefEq _ o env Γ a b

/-- A relation between two lists, element by element. -/
inductive Forall2 {α : Type} (rel : α → α → Prop) : List α → List α → Prop
  | nil : Forall2 rel [] []
  | cons {a b : α} {as bs : List α} : rel a b → Forall2 rel as bs → Forall2 rel (a :: as) (b :: bs)

/-- Pairwise `DefEq` of two argument lists, at every level oracle. -/
abbrev DerArgs (env : Env) (Γ : List Expr) (as bs : List Expr) : Prop :=
  ∀ o : LevelOracle, Forall2 (@DefEq _ o env Γ) as bs

/-- `DefEqLams.inner`'s typed premise: the two terms' inferred types,
definitionally equal. -/
abbrev Typed (env : Env) (Γ : List Expr) (a b : Expr) : Prop :=
  ∀ o : LevelOracle, ∃ t₁ t₂, @Infer _ o env Γ a t₁ ∧ @Infer _ o env Γ b t₂ ∧ @DefEq _ o env Γ t₁ t₂

/-- What a λ-telescope comparison yields: a `DefEqLams` derivation, or a
`DefEq` with the typed premise, which an outer level turns into
`DefEqLams.inner`. -/
abbrev LamOk (env : Env) (Γ : List Expr) (a b : Expr) : Prop :=
  ∀ o : LevelOracle, @DefEqLams _ o env Γ a b ∨
    (@DefEq _ o env Γ a b ∧ ∃ t₁ t₂, @Infer _ o env Γ a t₁ ∧ @Infer _ o env Γ b t₂ ∧ @DefEq _ o env Γ t₁ t₂)

theorem LamOk.defEq {env : Env} {Γ : List Expr} {a b : Expr} (h : LamOk env Γ a b) :
    DerEq env Γ a b := fun o =>
  match h o with
  | .inl hl => .lams hl
  | .inr hr => hr.1

/-- An outer λ level: the domains, and the bodies' result. -/
theorem LamOk.outer {env : Env} {Γ : List Expr} {A₁ b₁ A₂ b₂ : Expr}
    (hA : DerEq env Γ A₁ A₂) (hb : LamOk env (A₂ :: Γ) b₁ b₂) :
    LamOk env Γ (.lam A₁ b₁) (.lam A₂ b₂) := fun o =>
  match hb o with
  | .inl hl => .inl (.outer (hA o) hl)
  | .inr ⟨hd, _, _, h₁, h₂, ht⟩ => .inl (.inner (hA o) hd h₁ h₂ ht)

/-! ## The same of the core's own terms (0.8.0)

What the functions return: the judgements above about con-leche's terms of the core's (`Tm.toExpr`,
`Ctx.toExprs`). -/

abbrev TDer (env : Env) (Γ : Ctx) (e T : Tm) : Prop := Der env Γ.toExprs e.toExpr T.toExpr
abbrev TRed (env : Env) (Γ : Ctx) (e e' : Tm) : Prop := DerRed env Γ.toExprs e.toExpr e'.toExpr
abbrev TEq (env : Env) (Γ : Ctx) (a b : Tm) : Prop := DerEq env Γ.toExprs a.toExpr b.toExpr
abbrev TArgs (env : Env) (Γ : Ctx) (as bs : List Tm) : Prop :=
  DerArgs env Γ.toExprs (as.map Tm.toExpr) (bs.map Tm.toExpr)
abbrev TTyped (env : Env) (Γ : Ctx) (a b : Tm) : Prop := Typed env Γ.toExprs a.toExpr b.toExpr
abbrev TLamOk (env : Env) (Γ : Ctx) (a b : Tm) : Prop := LamOk env Γ.toExprs a.toExpr b.toExpr

theorem TLamOk.outer {env : Env} {Γ : Ctx} {A₁ b₁ A₂ b₂ : Tm} (hA : TEq env Γ A₁ A₂)
    (hb : TLamOk env (.cons A₂ Γ) b₁ b₂) : TLamOk env Γ (.lam A₁ b₁) (.lam A₂ b₂) := LamOk.outer hA hb

/-- What holds in a part of the context holds in the whole (`Weaken.lean`). -/
theorem TDer.weaken {env : Env} {G Γ : Ctx} {e T : Tm} (h : TDer env G e T) (hG : ∃ Δ, Γ.toExprs = G.toExprs ++ Δ) :
    TDer env Γ e T := fun o => by
  obtain ⟨Δ, hG⟩ := hG
  rw [hG]
  exact Weaken.infer_append (h o)

theorem TRed.weaken {env : Env} {G Γ : Ctx} {e e' : Tm} (h : TRed env G e e')
    (hG : ∃ Δ, Γ.toExprs = G.toExprs ++ Δ) : TRed env Γ e e' := fun o => by
  obtain ⟨Δ, hG⟩ := hG
  rw [hG]
  exact Weaken.red_append (h o)

theorem TEq.weaken {env : Env} {G Γ : Ctx} {a b : Tm} (h : TEq env G a b)
    (hG : ∃ Δ, Γ.toExprs = G.toExprs ++ Δ) : TEq env Γ a b := fun o => by
  obtain ⟨Δ, hG⟩ := hG
  rw [hG]
  exact Weaken.defEq_append (h o)

/-! ## Spines -/

def spineAux : Expr → List Expr → Expr × List Expr
  | .app f a, acc => spineAux f (a :: acc)
  | e, acc => (e, acc)

/-- `e` as its head and its arguments, outermost first: `e = Expr.mkAppN h args`. -/
def spine (e : Expr) : Expr × List Expr := spineAux e []

def headOf (e : Expr) : Expr := (spine e).1

omit [Switch] in
theorem mkAppN_spineAux : ∀ (e : Expr) (acc : List Expr),
    Expr.mkAppN (spineAux e acc).1 (spineAux e acc).2 = Expr.mkAppN e acc
  | .app f a, acc => mkAppN_spineAux f (a :: acc)
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .lam _ _, _ => rfl
  | .pi _ _, _ => rfl
  | .letE _ _ _, _ => rfl

omit [Switch] in
theorem mkAppN_spine (e : Expr) : Expr.mkAppN (spine e).1 (spine e).2 = e :=
  mkAppN_spineAux e []

omit [Switch] in
theorem eq_of_spine {e h : Expr} {as : List Expr} (hs : spine e = (h, as)) : e = Expr.mkAppN h as := by
  have := mkAppN_spine e
  rw [hs] at this
  exact this.symm

omit [Switch] in
theorem headOf_eq {e h : Expr} (hh : headOf e = h) : e = Expr.mkAppN h (spine e).2 := by
  have := mkAppN_spine e
  unfold headOf at hh
  rw [hh] at this
  exact this.symm

/-- (0.8.0) The same for the core's own terms. -/
def Tm.spineAux : Tm → List Tm → Tm × List Tm
  | .app f a, acc => Tm.spineAux f (a :: acc)
  | e, acc => (e, acc)

/-- `e` as its head and its arguments, outermost first: `e = Tm.mkAppN h args`. -/
def Tm.spine (e : Tm) : Tm × List Tm := Tm.spineAux e []

def Tm.headOf (e : Tm) : Tm := (Tm.spine e).1

omit [Switch] in
theorem Tm.mkAppN_spineAux : ∀ (e : Tm) (acc : List Tm),
    Tm.mkAppN (Tm.spineAux e acc).1 (Tm.spineAux e acc).2 = Tm.mkAppN e acc
  | .app f a, acc => Tm.mkAppN_spineAux f (a :: acc)
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .lam _ _, _ => rfl
  | .pi _ _, _ => rfl
  | .letE _ _ _, _ => rfl

omit [Switch] in
theorem Tm.mkAppN_spine (e : Tm) : Tm.mkAppN (Tm.spine e).1 (Tm.spine e).2 = e :=
  Tm.mkAppN_spineAux e []

omit [Switch] in
theorem Tm.eq_of_spine {e h : Tm} {as : List Tm} (hs : Tm.spine e = (h, as)) : e = Tm.mkAppN h as := by
  have := Tm.mkAppN_spine e
  rw [hs] at this
  exact this.symm

omit [Switch] in
theorem Tm.headOf_eq {e h : Tm} (hh : Tm.headOf e = h) : e = Tm.mkAppN h (Tm.spine e).2 := by
  have := Tm.mkAppN_spine e
  unfold Tm.headOf at hh
  rw [hh] at this
  exact this.symm

/-! ## Reduction and congruence along a spine -/

theorem red_mkAppN [LevelOracle] {env : Env} {Γ : List Expr} :
    ∀ {f f' : Expr} (as : List Expr), Red env Γ f f' → Red env Γ (Expr.mkAppN f as) (Expr.mkAppN f' as)
  | _, _, [], h => h
  | f, f', a :: as, h => by
    show Red env Γ (Expr.mkAppN (.app f a) as) (Expr.mkAppN (.app f' a) as)
    exact red_mkAppN as (.appFn h)

theorem defEq_mkAppN [LevelOracle] {env : Env} {Γ : List Expr} :
    ∀ {f g : Expr} {as bs : List Expr}, DefEq env Γ f g → Forall2 (DefEq env Γ) as bs →
      DefEq env Γ (Expr.mkAppN f as) (Expr.mkAppN g bs)
  | _, _, [], [], h, .nil => h
  | f, g, a :: as, b :: bs, h, .cons ha hs => by
    show DefEq env Γ (Expr.mkAppN (.app f a) as) (Expr.mkAppN (.app g b) bs)
    exact defEq_mkAppN (.app h ha) hs

/-- Reduce the left side, then continue (`DefEq.redL`). -/
theorem DerEq.redL {env : Env} {Γ : List Expr} {a a' b : Expr} (ha : DerRed env Γ a a')
    (h : DerEq env Γ a' b) : DerEq env Γ a b := fun o => .redL (ha o) (h o)

/-- Reduce the right side, then continue (`DefEq.redL` through `DefEq.symm`). -/
theorem DerEq.redR {env : Env} {Γ : List Expr} {a b b' : Expr} (hb : DerRed env Γ b b')
    (h : DerEq env Γ a b') : DerEq env Γ a b := fun o => .symm (.redL (hb o) (.symm (h o)))

theorem DerRed.trans {env : Env} {Γ : List Expr} {a b c : Expr} (h₁ : DerRed env Γ a b)
    (h₂ : DerRed env Γ b c) : DerRed env Γ a c := fun o => .trans (h₁ o) (h₂ o)

theorem DerRed.refl {env : Env} {Γ : List Expr} {a : Expr} : DerRed env Γ a a := fun _ => .refl

end ProvedCore
