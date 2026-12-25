/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.1.0 (2026-11-29). Adapted from the small checker's
`checker/Checker/Core.lean` at commit a87db5ac1 (the budgeted term operations).
-/
import Fragment.Scope
import ProvedCore.Basics

/-!
# Term operations, budgeted, each returning its equation

The small checker re-implements the fragment's `Expr.liftN`, `Expr.inst`,
`Expr.instL` (`Syntax.lean`), `Expr.lparamsIn` (`Scope.lean`) and
syntactic equality in its monad, with a tick per node and a depth bound.
Here each copy works on the core's terms (`Tm`) and returns, with its
result, the equation saying that con-leche's term of it is the fragment's
function of con-leche's term of the argument
(`{x // x.toExpr = e.toExpr.liftN n k}`), or for a test the fact it
decides. The derivations are then about the fragment's own terms.
Two shortcuts of the small checker need a lemma each: a lift by zero is
the term itself (`liftN_zero`), and an instantiation of no level
parameters is the term itself (`instL_nil`).

(0.8.0) Three more come from the values a `Tm` carries: a lift or an
instantiation at or above every free index returns the part as it is
(`Tm.liftN_loose`, `Tm.subAt_loose`), an instantiation of levels returns a
part with no level parameter as it is (`Tm.instL_noPar`), and syntactic
equality is `tmDec`, one tick (its cost: `Tm.lean`).
-/

namespace ProvedCore

open Fragment

variable [Switch]

variable {E : Env}

/-- The bound on the depth of every walk over a term. -/
def termDepth : Nat := 3000

omit [Switch] in
theorem liftN_zero : ∀ (e : Expr) (k : Nat), Expr.liftN 0 e k = e
  | .bvar i, k => by simp
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app f a, k => by rw [Expr.liftN_app, liftN_zero f k, liftN_zero a k]
  | .lam A b, k => by rw [Expr.liftN_lam, liftN_zero A k, liftN_zero b (k + 1)]
  | .pi A B, k => by rw [Expr.liftN_pi, liftN_zero A k, liftN_zero B (k + 1)]
  | .letE T v b, k => by rw [Expr.liftN_letE, liftN_zero T k, liftN_zero v k, liftN_zero b (k + 1)]

omit [Switch] in
theorem subst_nil (ls : List Level) : ∀ l : Level, Level.subst [] ls l = l
  | .zero => rfl
  | .succ l => congrArg Level.succ (subst_nil ls l)
  | .max a b => by
    show Level.max (Level.subst [] ls a) (Level.subst [] ls b) = _
    rw [subst_nil ls a, subst_nil ls b]
  | .imax a b => by
    show Level.imax (Level.subst [] ls a) (Level.subst [] ls b) = _
    rw [subst_nil ls a, subst_nil ls b]
  | .param _ => rfl

omit [Switch] in
theorem instL_nil (ls : List Level) : ∀ e : Expr, Expr.instL [] ls e = e
  | .bvar _ => rfl
  | .sort u => by rw [Expr.instL_sort, subst_nil ls u]
  | .const c us => by
    rw [Expr.instL_const]
    have : Level.subst [] ls = id := funext (subst_nil ls)
    rw [this, List.map_id]
  | .app f a => by rw [Expr.instL_app, instL_nil ls f, instL_nil ls a]
  | .lam A b => by rw [Expr.instL_lam, instL_nil ls A, instL_nil ls b]
  | .pi A B => by rw [Expr.instL_pi, instL_nil ls A, instL_nil ls B]
  | .letE T v b => by rw [Expr.instL_letE, instL_nil ls T, instL_nil ls v, instL_nil ls b]

omit [Switch] in
theorem Tm.lparamsIn_noPar (ps : List Name) : ∀ e : Tm, e.noPar = true → e.toExpr.lparamsIn ps = true
  | .bvar _, _ => rfl
  | .sort u, h => u.paramsIn_noPar ps h
  | .const _ us, h => by
    simp only [Tm.noPar, List.all_eq_true] at h
    simp only [Tm.toExpr_const, Expr.lparamsIn, List.all_eq_true]
    intro l hl
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hl
    exact u.paramsIn_noPar ps (h u hu)
  | .app f a, h => by
    simp only [Tm.noPar, Bool.and_eq_true] at h
    simp only [Tm.toExpr_app, Expr.lparamsIn, lparamsIn_noPar ps f h.1, lparamsIn_noPar ps a h.2, Bool.and_self]
  | .lam f a, h => by
    simp only [Tm.noPar, Bool.and_eq_true] at h
    simp only [Tm.toExpr_lam, Expr.lparamsIn, lparamsIn_noPar ps f h.1, lparamsIn_noPar ps a h.2, Bool.and_self]
  | .pi f a, h => by
    simp only [Tm.noPar, Bool.and_eq_true] at h
    simp only [Tm.toExpr_pi, Expr.lparamsIn, lparamsIn_noPar ps f h.1, lparamsIn_noPar ps a h.2, Bool.and_self]
  | .letE T v b, h => by
    simp only [Tm.noPar, Bool.and_eq_true] at h
    simp only [Tm.toExpr_letE, Expr.lparamsIn, lparamsIn_noPar ps T h.1.1, lparamsIn_noPar ps v h.1.2,
      lparamsIn_noPar ps b h.2, Bool.and_self]

/-- `Expr.liftN n e k`. (0.8.0) What was lifted before in this declaration is looked up (`findLift`). -/
def liftGo (n : Nat) : Nat → (e : Tm) → (k : Nat) → CM E {x : Tm // x.toExpr = e.toExpr.liftN n k}
  | 0, _, _ => outOfDepth
  | d + 1, e, k => do
    tick
    if hl : e.loose ≤ k then return ⟨e, (e.liftN_loose n k hl).symm⟩
    let keep := e.worthTable
    let key := mixHash e.hcode (mixHash (hash n) (hash k))
    let known := (← get).lifts.getD key []
    match if keep then findLift n k e known else none with
    | some r => pure r
    | none =>
      let r₀ : {x : Tm // x.toExpr = e.toExpr.liftN n k} ← match he : e with
        | .bvar i => pure ⟨.bvar (if i < k then i else i + n), by subst he; rfl⟩
        | .sort u => pure ⟨.sort u, by subst he; rfl⟩
        | .const c ls => pure ⟨.const c ls, by subst he; rfl⟩
        | .app f a => do
          let ⟨f', hf⟩ ← liftGo n d f k
          let ⟨a', ha⟩ ← liftGo n d a k
          pure ⟨.app f' a', by subst he; simp only [Tm.toExpr_app, Expr.liftN_app, hf, ha]⟩
        | .lam A b => do
          let ⟨A', hA⟩ ← liftGo n d A k
          let ⟨b', hb⟩ ← liftGo n d b (k + 1)
          pure ⟨.lam A' b', by subst he; simp only [Tm.toExpr_lam, Expr.liftN_lam, hA, hb]⟩
        | .pi A B => do
          let ⟨A', hA⟩ ← liftGo n d A k
          let ⟨B', hB⟩ ← liftGo n d B (k + 1)
          pure ⟨.pi A' B', by subst he; simp only [Tm.toExpr_pi, Expr.liftN_pi, hA, hB]⟩
        | .letE T v b => do
          let ⟨T', hT⟩ ← liftGo n d T k
          let ⟨v', hv⟩ ← liftGo n d v k
          let ⟨b', hb⟩ ← liftGo n d b (k + 1)
          pure ⟨.letE T' v' b', by subst he; simp only [Tm.toExpr_letE, Expr.liftN_letE, hT, hv, hb]⟩
      if keep then
        let ⟨t, ht⟩ ← share r₀.1
        let r : {x : Tm // x.toExpr = e.toExpr.liftN n k} := ⟨t, by rw [ht]; exact r₀.2⟩
        modify fun s => { s with lifts := s.lifts.put key ⟨n, k, e, r.1, r.2⟩ }
        pure r
      else
        -- a small part can become a large one: what comes out is shared all the same, or two equal results would be two
        -- objects and a compare of them a walk
        let ⟨t, ht⟩ ← share r₀.1
        pure ⟨t, by rw [ht]; exact r₀.2⟩

/-- `Expr.liftN n e k`; a lift by zero is the term itself. -/
def liftN (n : Nat) (e : Tm) (k : Nat := 0) : CM E {x : Tm // x.toExpr = e.toExpr.liftN n k} :=
  if h : n = 0 then pure ⟨e, by subst h; exact (liftN_zero e.toExpr k).symm⟩ else liftGo n termDepth e k

/-- Entry `i` of a context, or of a list kept as one, looked up: a tick for every 512 entries passed. -/
def chargePast (i : Nat) : CM E Unit := do
  if i ≥ 512 then spend (i / 512)

/-- `subAt e rs d` (`Subst.lean`): the variables from `d` on replaced by `rs` in one walk. What was asked before in
this declaration is looked up (`findSub`): on ✱9, with one variable at a time, more than nine in ten of the parts
visited had been. -/
def subGo (rs : Ctx) : Nat → (e : Tm) → (d : Nat) → CM E {x : Tm // x.toExpr = subAt e.toExpr rs.toExprs d}
  | 0, _, _ => outOfDepth
  | n + 1, e, d => do
    tick
    if hl : e.loose ≤ d then return ⟨e, (e.subAt_loose rs.toExprs d hl).symm⟩
    let keep := e.worthTable
    let key := mixHash e.hcode (mixHash rs.hcode (hash d))
    let known := (← get).subs.getD key []
    match if keep then findSub rs d e known else none with
    | some r => pure r
    | none =>
      let r₀ : {x : Tm // x.toExpr = subAt e.toExpr rs.toExprs d} ← match he : e with
        | .bvar i =>
          if h1 : i < d then pure ⟨.bvar i, by subst he; rw [Tm.toExpr_bvar, subAt, ite_eq_left h1]⟩
          else
            chargePast (i - d)
            match ha : rs.at? (i - d) with
            | ⟨some a, h⟩ => do
              let ⟨x, hx⟩ ← liftN d a
              pure ⟨x, by subst he; rw [hx, Tm.toExpr_bvar, subAt, ite_eq_right h1, h]; rfl⟩
            | ⟨none, h⟩ => pure ⟨.bvar (i - rs.len), by
                subst he; rw [Tm.toExpr_bvar, Tm.toExpr_bvar, subAt, ite_eq_right h1, h, rs.len_eq]; rfl⟩
        | .sort u => pure ⟨.sort u, by subst he; rfl⟩
        | .const c ls => pure ⟨.const c ls, by subst he; rfl⟩
        | .app f b => do
          let ⟨f', hf⟩ ← subGo rs n f d
          let ⟨b', hb⟩ ← subGo rs n b d
          pure ⟨.app f' b', by subst he; simp only [Tm.toExpr_app, subAt, hf, hb]⟩
        | .lam A b => do
          let ⟨A', hA⟩ ← subGo rs n A d
          let ⟨b', hb⟩ ← subGo rs n b (d + 1)
          pure ⟨.lam A' b', by subst he; simp only [Tm.toExpr_lam, subAt, hA, hb]⟩
        | .pi A B => do
          let ⟨A', hA⟩ ← subGo rs n A d
          let ⟨B', hB⟩ ← subGo rs n B (d + 1)
          pure ⟨.pi A' B', by subst he; simp only [Tm.toExpr_pi, subAt, hA, hB]⟩
        | .letE T v b => do
          let ⟨T', hT⟩ ← subGo rs n T d
          let ⟨v', hv⟩ ← subGo rs n v d
          let ⟨b', hb⟩ ← subGo rs n b (d + 1)
          pure ⟨.letE T' v' b', by subst he; simp only [Tm.toExpr_letE, subAt, hT, hv, hb]⟩
      if keep then
        let ⟨t, ht⟩ ← share r₀.1
        let r : {x : Tm // x.toExpr = subAt e.toExpr rs.toExprs d} := ⟨t, by rw [ht]; exact r₀.2⟩
        modify fun s => { s with subs := s.subs.put key ⟨rs, d, e, r.1, r.2⟩ }
        pure r
      else
        -- a small part can become a large one: what comes out is shared all the same, or two equal results would be two
        -- objects and a compare of them a walk
        let ⟨t, ht⟩ ← share r₀.1
        pure ⟨t, by rw [ht]; exact r₀.2⟩

/-- `subAt e rs 0`. -/
def sub (rs : Ctx) (e : Tm) : CM E {x : Tm // x.toExpr = subAt e.toExpr rs.toExprs 0} := subGo rs termDepth e 0

/-- `Expr.inst e a`: `e[x := a]` for the innermost binder. -/
def inst (e a : Tm) : CM E {x : Tm // x.toExpr = e.toExpr.inst a.toExpr} := do
  let ⟨x, h⟩ ← sub (.cons a .nil) e
  pure ⟨x, by rw [h]; exact subAt_one _ _ 0⟩

/-- A part met before in one instantiation, and its result. -/
structure InstPart (ps : List Name) (ls : List Lev) where
  e : Tm
  r : Tm
  h : r.toExpr = e.toExpr.instL ps (lvs ls)

/-- The memory of one instantiation: the parts of eight nodes or more, by hash, and the parts of levels, by address. -/
structure InstSt {ps : List Name} {ls : List Lev} (M : ParamMap ps ls) where
  parts : Std.HashMap UInt64 (List (InstPart ps ls)) := {}
  levels : LMem (Lev.instAlg M) := LMem.none _

def findPart {ps : List Name} {ls : List Lev} (e : Tm) : List (InstPart ps ls) →
    Option {r : Tm // r.toExpr = e.toExpr.instL ps (lvs ls)}
  | [] => none
  | x :: xs => match tmDec x.e e with
    | .isTrue h => some ⟨x.r, by rw [← h]; exact x.h⟩
    | .isFalse _ => findPart e xs

/-- `Expr.instL ps ls e`. (0.8.2) Parts met before in this call can be looked up, and the walks of its levels share one memory of the larger parts.
-/
def instLGo {ps : List Name} {ls : List Lev} (M : ParamMap ps ls) : Nat → (e : Tm) → InstSt M →
    CM E ({x : Tm // x.toExpr = e.toExpr.instL ps (lvs ls)} × InstSt M)
  | 0, _, _ => outOfDepth
  | d + 1, e, s => do
    tick
    if hp : e.noPar = true then return (⟨e, (e.instL_noPar ps _ hp).symm⟩, s)
    let keep := e.worthTable
    match if keep then findPart e (s.parts.getD e.hcode []) else none with
    | some r => pure (r, s)
    | none =>
      let (r₀, s) ← (match he : e with
        | .bvar i => pure (⟨.bvar i, by subst he; rfl⟩, s)
        | .sort u => do
          chargeWalk u
          let (v, k) := Lev.instGo M u s.levels
          pure (⟨.sort v.1, by subst he; rw [Tm.toExpr_sort, v.2]; rfl⟩, { s with levels := k })
        | .const c us => do
          chargeWalks us
          let (vs, k) := Lev.instsGo M us s.levels
          pure (⟨.const c vs.1, by subst he; rw [Tm.toExpr_const, vs.2]; rfl⟩, { s with levels := k })
        | .app f a => do
          let (⟨f', hf⟩, s) ← instLGo M d f s
          let (⟨a', ha⟩, s) ← instLGo M d a s
          pure (⟨.app f' a', by subst he; simp only [Tm.toExpr_app, Expr.instL_app, hf, ha]⟩, s)
        | .lam A b => do
          let (⟨A', hA⟩, s) ← instLGo M d A s
          let (⟨b', hb⟩, s) ← instLGo M d b s
          pure (⟨.lam A' b', by subst he; simp only [Tm.toExpr_lam, Expr.instL_lam, hA, hb]⟩, s)
        | .pi A B => do
          let (⟨A', hA⟩, s) ← instLGo M d A s
          let (⟨B', hB⟩, s) ← instLGo M d B s
          pure (⟨.pi A' B', by subst he; simp only [Tm.toExpr_pi, Expr.instL_pi, hA, hB]⟩, s)
        | .letE T v b => do
          let (⟨T', hT⟩, s) ← instLGo M d T s
          let (⟨v', hv⟩, s) ← instLGo M d v s
          let (⟨b', hb⟩, s) ← instLGo M d b s
          pure (⟨.letE T' v' b', by subst he; simp only [Tm.toExpr_letE, Expr.instL_letE, hT, hv, hb]⟩, s) :
        CM E ({x : Tm // x.toExpr = e.toExpr.instL ps (lvs ls)} × InstSt M))
      let ⟨t, ht⟩ ← share r₀.1
      let r : {x : Tm // x.toExpr = e.toExpr.instL ps (lvs ls)} := ⟨t, by rw [ht]; exact r₀.2⟩
      pure (r, if keep then { s with parts := s.parts.alter e.hcode fun o => some (⟨e, r.1, r.2⟩ :: o.getD []) } else s)

/-- `Expr.instL ps ls e`; with no parameters it is the term itself. (0.8.0) What was asked before in this
declaration is looked up (`findInst`), so a constant used again at the same levels gives the same object. (0.8.2) The two
lists are gone through at each call, a tick for every 8 places. -/
def instL (ps : List Name) (ls : List Lev) (e : Tm) : CM E {x : Tm // x.toExpr = e.toExpr.instL ps (lvs ls)} :=
  if h : ps = [] then pure ⟨e, by subst h; exact (instL_nil _ e.toExpr).symm⟩
  else if hp : e.noPar = true then pure ⟨e, (e.instL_noPar ps _ hp).symm⟩
  else do
    chargeList ls.length
    let k := ls.foldl (fun h l => mixHash h l.code) e.hcode
    match findInst ps ls e ((← get).insts.getD k []) with
    | some r => do tick; pure r
    | none =>
      let (r, _) ← instLGo (ParamMap.make ps ls) termDepth e {}
      modify fun s => { s with insts := s.insts.put k ⟨ps, ls, e, r.1, r.2⟩ }
      pure r

/-- Syntactic equality, `true` only when `a = b`. (0.8.0) One tick: `tmDec`. -/
def synEq (a b : Tm) : CM E {r : Bool // r = true → a = b} := do
  tick
  match tmDec a b with
  | .isTrue h => pure ⟨true, fun _ => h⟩
  | .isFalse _ => pure ⟨false, fun h => absurd h Bool.false_ne_true⟩

/-- What a walk that asks for declared parameters remembers: the parts found in order, by hash (0.8.2), and the levels' parts,
by address. -/
structure DeclSt {ps : List Name} (P : ParamSet ps) where
  parts : Std.HashMap UInt64 (List {t : Tm // t.toExpr.lparamsIn ps = true}) := {}
  levels : LMem (Level.declaredAlg P) := LMem.none _

def findDecl {ps : List Name} (e : Tm) : List {t : Tm // t.toExpr.lparamsIn ps = true} →
    Option (PLift (e.toExpr.lparamsIn ps = true))
  | [] => none
  | x :: xs => match tmDec x.1 e with
    | .isTrue h => some ⟨h ▸ x.2⟩
    | .isFalse _ => findDecl e xs

/-- `Expr.lparamsIn ps e`: `true` only when it holds. A part without parameters is not walked, parts found in
order before in this walk can be looked up (0.8.2), and the walks of its levels share one memory of the larger
parts. -/
def lparamsInGo {ps : List Name} (P : ParamSet ps) : Nat → (e : Tm) → DeclSt P →
    CM E ({r : Bool // r = true → e.toExpr.lparamsIn ps = true} × DeclSt P)
  | 0, _, _ => outOfDepth
  | d + 1, e, s => do
    tick
    if hp : e.noPar = true then return (⟨true, fun _ => e.lparamsIn_noPar ps hp⟩, s)
    if e.worthTable then
      if let some ⟨h⟩ := findDecl e (s.parts.getD e.hcode []) then return (⟨true, fun _ => h⟩, s)
    let (⟨r, hr⟩, s) ← (match he : e with
      | .bvar _ => pure (⟨true, fun _ => by subst he; rfl⟩, s)
      | .sort u => do
        chargeWalk u
        let (b, k) := Level.declaredGo P u s.levels
        pure (⟨b.1, fun h => by subst he; rw [b.2] at h; exact h⟩, { s with levels := k })
      | .const _ ls => do
        chargeWalks ls
        let (b, k) := Level.allDeclaredGo P ls s.levels
        pure (⟨b.1, fun h => by subst he; rw [b.2] at h; exact h⟩, { s with levels := k })
      | .app f a => do
        let (⟨r1, h1⟩, s) ← lparamsInGo P d f s
        if hr1 : r1 = true then
          let (⟨r2, h2⟩, s) ← lparamsInGo P d a s
          pure (⟨r2, fun h => by subst he; simp only [Tm.toExpr_app, Expr.lparamsIn, h1 hr1, h2 h, Bool.and_self]⟩, s)
        else pure (⟨false, fun h => absurd h Bool.false_ne_true⟩, s)
      | .lam A b => do
        let (⟨r1, h1⟩, s) ← lparamsInGo P d A s
        if hr1 : r1 = true then
          let (⟨r2, h2⟩, s) ← lparamsInGo P d b s
          pure (⟨r2, fun h => by subst he; simp only [Tm.toExpr_lam, Expr.lparamsIn, h1 hr1, h2 h, Bool.and_self]⟩, s)
        else pure (⟨false, fun h => absurd h Bool.false_ne_true⟩, s)
      | .pi A B => do
        let (⟨r1, h1⟩, s) ← lparamsInGo P d A s
        if hr1 : r1 = true then
          let (⟨r2, h2⟩, s) ← lparamsInGo P d B s
          pure (⟨r2, fun h => by subst he; simp only [Tm.toExpr_pi, Expr.lparamsIn, h1 hr1, h2 h, Bool.and_self]⟩, s)
        else pure (⟨false, fun h => absurd h Bool.false_ne_true⟩, s)
      | .letE T v b => do
        let (⟨r1, h1⟩, s) ← lparamsInGo P d T s
        if hr1 : r1 = true then
          let (⟨r2, h2⟩, s) ← lparamsInGo P d v s
          if hr2 : r2 = true then
            let (⟨r3, h3⟩, s) ← lparamsInGo P d b s
            pure (⟨r3, fun h => by subst he; simp only [Tm.toExpr_letE, Expr.lparamsIn, h1 hr1, h2 hr2, h3 h, Bool.and_self]⟩, s)
          else pure (⟨false, fun h => absurd h Bool.false_ne_true⟩, s)
        else pure (⟨false, fun h => absurd h Bool.false_ne_true⟩, s) :
      CM E ({r : Bool // r = true → e.toExpr.lparamsIn ps = true} × DeclSt P))
    if h : r = true ∧ e.worthTable = true then
      pure (⟨r, hr⟩, { s with parts := s.parts.alter e.hcode fun o => some (⟨e, hr h.1⟩ :: o.getD []) })
    else pure (⟨r, hr⟩, s)

/-- The declaration's parameters are gone through at each call, to make their table: a tick for every 8 (0.9.2). -/
def lparamsIn (ps : List Name) (e : Tm) : CM E {r : Bool // r = true → e.toExpr.lparamsIn ps = true} := do
  chargeList ps.length
  let (r, _) ← lparamsInGo (ParamSet.make ps) termDepth e {}
  pure r

/-- `Expr.piResidual T as` (`Syntax.lean`): what is left of a syntactic
Π-telescope once each argument has met its binder and been substituted
in; `none` when the telescope is too short. No tick of its own (0.3.2's
`piResidual`, `Core.lean` 318-321, ticks only in `inst`; the tick per
binder this had until proved-core 0.3.2 made ι cost 0.3.2 more). (0.8.0)
The arguments met are kept (`rs`) and put in at the end, in one walk. -/
def piResidualGo : (T : Tm) → (rs : Ctx) → (as : List Tm) →
    CM E {r : Option Tm // r.map Tm.toExpr = Expr.piResidual (subAt T.toExpr rs.toExprs 0) (as.map Tm.toExpr)}
  | T, rs, [] => do
    let ⟨x, hx⟩ ← sub rs T
    pure ⟨some x, by rw [List.map_nil, Expr.piResidual_nil, ← hx]; rfl⟩
  | .pi A B, rs, a :: as => do
    let ⟨r, hr⟩ ← piResidualGo B (.cons a rs) as
    pure ⟨r, by rw [hr, List.map_cons, Tm.toExpr_pi, subAt, Expr.piResidual_pi_cons, subAt_inst]; rfl⟩
  | T, rs, a :: as => do
    -- not a Π as it stands: the arguments met so far are put in, and what comes out is looked at
    let ⟨x, hx⟩ ← sub rs T
    match hp : x with
    | .pi _ B =>
      let ⟨r, hr⟩ ← piResidualGo B (.cons a .nil) as
      pure ⟨r, by
        rw [hr, ← hx, hp, List.map_cons, Tm.toExpr_pi, Expr.piResidual_pi_cons, Ctx.toExprs_cons, Ctx.toExprs_nil,
          subAt_one]⟩
    | .bvar _ => pure ⟨none, by rw [← hx, hp]; rfl⟩
    | .sort _ => pure ⟨none, by rw [← hx, hp]; rfl⟩
    | .const _ _ => pure ⟨none, by rw [← hx, hp]; rfl⟩
    | .app _ _ => pure ⟨none, by rw [← hx, hp]; rfl⟩
    | .lam _ _ => pure ⟨none, by rw [← hx, hp]; rfl⟩
    | .letE _ _ _ => pure ⟨none, by rw [← hx, hp]; rfl⟩
termination_by _ _ as => as.length

/-- `Expr.piResidual T as`. -/
def piResidual (T : Tm) (as : List Tm) :
    CM E {r : Option Tm // r.map Tm.toExpr = Expr.piResidual T.toExpr (as.map Tm.toExpr)} := do
  let ⟨r, hr⟩ ← piResidualGo T .nil as
  pure ⟨r, by rw [hr, Ctx.toExprs_nil, subAt_nil]⟩

/-- `Expr.piDomains T as` (`Syntax.lean`): the binder domains the
arguments meet along a syntactic Π-telescope, each instantiated with the
arguments before it; `none` when the telescope is too short. No tick of
its own, as 0.3.2's `piDomains` (until proved-core 0.3.2, one per binder).
(0.8.0) As `piResidual`, the arguments put into each domain in one walk. -/
def piDomainsGo : (T : Tm) → (rs : Ctx) → (as : List Tm) →
    CM E {r : Option (List Tm) // r.map (·.map Tm.toExpr) =
      Expr.piDomains (subAt T.toExpr rs.toExprs 0) (as.map Tm.toExpr)}
  | T, rs, [] => pure ⟨some [], by cases h : subAt T.toExpr rs.toExprs 0 <;> rfl⟩
  | .pi A B, rs, a :: as => do
    let ⟨A', hA⟩ ← sub rs A
    let ⟨r, hr⟩ ← piDomainsGo B (.cons a rs) as
    pure ⟨r.map (A' :: ·), by
      rw [List.map_cons, Tm.toExpr_pi, subAt, Expr.piDomains, subAt_inst, ← Ctx.toExprs_cons, ← hr, ← hA]
      cases r <;> rfl⟩
  | T, rs, a :: as => do
    let ⟨x, hx⟩ ← sub rs T
    match hp : x with
    | .pi A B =>
      let ⟨r, hr⟩ ← piDomainsGo B (.cons a .nil) as
      pure ⟨r.map (A :: ·), by
        rw [← hx, hp, List.map_cons, Tm.toExpr_pi, Expr.piDomains, ← subAt_one, ← Ctx.toExprs_nil, ← Ctx.toExprs_cons,
          ← hr]
        cases r <;> rfl⟩
    | .bvar _ => pure ⟨none, by rw [← hx, hp]; rfl⟩
    | .sort _ => pure ⟨none, by rw [← hx, hp]; rfl⟩
    | .const _ _ => pure ⟨none, by rw [← hx, hp]; rfl⟩
    | .app _ _ => pure ⟨none, by rw [← hx, hp]; rfl⟩
    | .lam _ _ => pure ⟨none, by rw [← hx, hp]; rfl⟩
    | .letE _ _ _ => pure ⟨none, by rw [← hx, hp]; rfl⟩
termination_by _ _ as => as.length

/-- `Expr.piDomains T as`. -/
def piDomains (T : Tm) (as : List Tm) :
    CM E {r : Option (List Tm) // r.map (·.map Tm.toExpr) = Expr.piDomains T.toExpr (as.map Tm.toExpr)} := do
  let ⟨r, hr⟩ ← piDomainsGo T .nil as
  pure ⟨r, by rw [hr, Ctx.toExprs_nil, subAt_nil]⟩

/-- A test that must pass, with its fact. -/
def need (b : Bool) (msg : String) : CM E (PLift (b = true)) :=
  if h : b = true then pure ⟨h⟩ else reject msg

end ProvedCore
