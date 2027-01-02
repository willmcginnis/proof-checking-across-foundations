/-
SPDX-License-Identifier: MIT OR Apache-2.0
Adapted from kernel-acceptance 0.4.0. Lean's kernel checks the generated proofs.
-/
import FiniteTowerAcceptance.RulesBlock
import Lean

/-!
# The producer

It imitates proved-core's algorithm (`ProvedCore/Typing.lean`) on hash-consed terms (an id per distinct
term), with a memo table per function, and returns a proof term beside each answer. Proof terms are
closed and share subproofs by pointer.
-/

set_option autoImplicit false

namespace FiniteTowerAcceptance.Producer

-- Keep the original logarithmic freshness check without importing arithmetic reductions.
section
open Fragment KernelAcceptance

inductive NTree where
  | leaf
  | node (k v : Nat) (l r : NTree)

/-- The number at the key `n` (0 when there is none: the comparison with what is wanted then fails). -/
noncomputable def NTree.find (n : Nat) (t : NTree) : Nat :=
  NTree.rec (motive := fun _ => Nat) 0 (fun k v _ _ fl fr => bif Nat.beq n k then v else bif Nat.blt n k then fl else fr) t

/-- Every stored name has a number below `k`. -/
def Upto (b p : Nat) (T : NTree) (E : Env) (k : Nat) : Prop := ∀ c, E.find? c ≠ none → T.find (nkey b p c) < k

theorem Upto.empty (b p : Nat) (T : NTree) : Upto b p T Env.empty 0 := by intro c h; exact absurd rfl h
theorem Upto.add (b p : Nat) (T : NTree) (E : Env) (k : Nat) (c : Name) (ci : ConstInfo) (n : Nat) (h : Upto b p T E k)
    (hn : nkey b p c = n) (hk : T.find n = k) : Upto b p T (E.add c ci) (Nat.succ k) := by
  intro x hx
  rw [Env.find?_add] at hx
  by_cases hxc : x = c
  · subst hxc; rw [hn, hk]; exact Nat.lt_succ_self k
  · simp only [hxc, ↓reduceIte] at hx
    exact Nat.lt_succ_of_lt (h x hx)
theorem Upto.fresh (b p : Nat) (T : NTree) (E : Env) (k : Nat) (c : Name) (n m : Nat) (h : Upto b p T E k)
    (hn : nkey b p c = n) (hm : T.find n = m) (hk : Nat.ble k m = true) : Fresh E c := by
  unfold Fresh
  cases hx : E.find? c with
  | none => rfl
  | some ci =>
    have := h c (by simp [hx])
    rw [hn, hm] at this
    exact absurd (Nat.le_of_ble_eq_true hk) (Nat.not_le.mpr this)

end

open Lean Elab Command Meta
open KernelAcceptance (nkey sideB boundB)

abbrev FE := Fragment.Expr
abbrev FL := Fragment.Level
abbrev LE := Lean.Expr

deriving instance Hashable for Fragment.Level
deriving instance ToExpr for Fragment.Level
deriving instance ToExpr for Fragment.Expr
deriving instance ToExpr for Fragment.Field
deriving instance ToExpr for Fragment.CtorSpec
deriving instance ToExpr for Fragment.IndBase
deriving instance ToExpr for Fragment.NestInfo
deriving instance ToExpr for Fragment.IndSpec
deriving instance ToExpr for Fragment.RecRule
deriving instance ToExpr for Fragment.ConstKind

/-- Deliberate faults, for the controls: what the kernel must refuse. -/
structure Cfg where
  /-- Claim every argument's type equal to the domain without comparing them. -/
  lieArg : Bool := false
  /-- Use the wrong lemma for the instantiation of an application. -/
  lieInst : Bool := false
  /-- Take the step of ι by K without its type check. -/
  lieK : Bool := false
  /-- Say what the kernel would say, before the kernel is asked: a control must not take that for the kernel's refusal. -/
  lieSaid : Bool := false
  lieHeight : Bool := false
  liePart : Bool := false
  lieAdm : Bool := false
  /-- Try proof irrelevance before looking inside two terms (no lie: a choice of order). -/
  early : Bool := true
  deriving Inhabited

instance : Inhabited Fragment.ConstKind := ⟨.assumed⟩
instance : Inhabited Fragment.RecRule := ⟨⟨"", 0, .bvar 0, none, false⟩⟩

inductive Node where
  | bvar (i : Nat)
  | sort (u : FL)
  | const (c : String) (ls : List FL)
  | app (f a : Nat)
  | lam (A b : Nat)
  | pi (A b : Nat)
  | letE (T v b : Nat)
  deriving BEq, Hashable, Inhabited

/-- A stored constant, as the producer knows it. -/
structure CI where
  pos : Nat
  name : String
  ps : List String
  type : Nat
  kind : Fragment.ConstKind
  value : Option Nat
  kindE : LE
  ci : LE
  deriving Inhabited

structure St where
  cfg : Cfg := {}
  -- terms (kept across declarations)
  nodes : Array Node := #[]
  ids : Std.HashMap Node Nat := {}
  loose : Array Nat := #[]
  hasP : Array Bool := #[]
  lex : Array LE := #[]
  lvl : Std.HashMap FL LE := {}
  -- Retain the key term too, so its address cannot be reused during the run.
  byAddr : Std.HashMap USize (FE × Nat) := {}
  highest : Nat := 0
  admitted : Std.HashMap (String × List FL) LE := {}
  recUses : Std.HashMap String (List Nat) := {}
  -- contexts; 0 is the empty one, 1 stands for any context (a proof made in it is abstracted over it)
  ctxs : Array (Nat × Nat × LE) := #[(0, 0, mkApp (mkConst ``List.nil [0]) (mkConst ``Fragment.Expr)), (0, 0, .fvar ⟨`FiniteTowerAcceptance.Γ⟩)]
  ctxIds : Std.HashMap (Nat × Nat) Nat := {}
  -- theorems proved once, by their statement
  aux : Std.HashMap LE LE := {}
  auxMs : Nat := 0
  auxN : Nat := 0
  -- memos that do not mention the environment
  mAt : Std.HashMap (Nat × Nat) (Nat × LE) := {}
  mCl : Std.HashMap (Nat × Nat) LE := {}
  mLP : Std.HashMap (List String × Nat) LE := {}
  mLift : Std.HashMap (Nat × Nat × Nat) (Nat × LE) := {}
  mInst : Std.HashMap (Nat × Nat × Nat) (Nat × LE) := {}
  mSub : Std.HashMap (Nat × Nat × Nat) (Nat × LE) := {}
  mInstL : Std.HashMap (List String × List FL × Nat) (Nat × LE) := {}
  -- the environment
  consts : Std.HashMap String CI := {}
  size : Nat := 0
  base : Nat := 0
  modulus : Nat := 0
  -- the place of every name of the file among the constants
  place : Std.HashMap String Nat := {}
  -- memos of one declaration
  mExt : Std.HashMap Nat LE := {}
  mLook : Std.HashMap String LE := {}
  mCore : Std.HashMap Nat (Nat × Option LE) := {}
  mDelta : Std.HashMap Nat (Option (Nat × LE)) := {}
  mWhnf : Std.HashMap Nat (Nat × Option LE) := {}
  mJ : Std.HashMap (Nat × Nat) (Nat × LE) := {}
  mQ : Std.HashMap (Nat × Nat × Nat × Bool) (Option LE) := {}
  mStep : Std.HashMap (Nat × Nat) (Option (Nat × LE)) := {}
  mTy : Std.HashMap (Nat × Nat) Nat := {}
  mPrf : Std.HashMap (Nat × Nat) Bool := {}
  mCPrf : Std.HashMap String (Option Bool) := {}
  mP : Std.HashMap (Nat × Nat × Nat) (Option LE) := {}
  -- Large closed proofs are retained across declarations.
  gP : Std.HashMap (Nat × Nat) (Nat × LE) := {}
  lemN : Nat := 0
  lemMs : Nat := 0
  work : Nat := 0
  gCore : Std.HashMap Nat (Nat × Nat × LE) := {}
  gWhnf : Std.HashMap Nat (Nat × Nat × LE) := {}
  gJ : Std.HashMap Nat (Nat × Nat × LE) := {}
  gQ : Std.HashMap (Nat × Nat) (Nat × LE) := {}
  gNo : Std.HashSet (Nat × Nat × Bool) := {}
  -- give up on the declaration at this time (0: never)
  deadline : Nat := 0
  deriving Inhabited

abbrev M := StateRefT St CoreM

/-! ## Terms -/

def nat (n : Nat) : LE := .lit (.natVal n)
def str (s : String) : LE := .lit (.strVal s)
def reflTrue : LE := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
def isTrue' (b : LE) : LE := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) b (mkConst ``true)

def listE (ty : LE) (xs : List LE) : LE :=
  xs.foldr (fun x r => mkApp3 (mkConst ``List.cons [0]) ty x r) (mkApp (mkConst ``List.nil [0]) ty)
def strsE (xs : List String) : LE := listE (mkConst ``String) (xs.map str)

partial def lv (u : FL) : M LE := do
  if let some e := (← get).lvl[u]? then return e
  let e ← (do match u with
    | .zero => pure (mkConst ``Fragment.Level.zero)
    | .succ a => return mkApp (mkConst ``Fragment.Level.succ) (← lv a)
    | .max a b => return mkApp2 (mkConst ``Fragment.Level.max) (← lv a) (← lv b)
    | .imax a b => return mkApp2 (mkConst ``Fragment.Level.imax) (← lv a) (← lv b)
    | .param n => pure (mkApp (mkConst ``Fragment.Level.param) (str n)) : M LE)
  modify fun s => { s with lvl := s.lvl.insert u e }
  return e
def lvs (us : List FL) : M LE := return listE (mkConst ``Fragment.Level) (← us.mapM lv)

def lvlHasP : FL → Bool
  | .zero => false
  | .succ a => lvlHasP a
  | .max a b => lvlHasP a || lvlHasP b
  | .imax a b => lvlHasP a || lvlHasP b
  | .param _ => true

@[inline] def L (e : Nat) : M LE := return (← get).lex[e]!
@[inline] def lo (e : Nat) : M Nat := return (← get).loose[e]!
@[inline] def nd (e : Nat) : M Node := return (← get).nodes[e]!

def mk (n : Node) : M Nat := do
  if let some i := (← get).ids[n]? then return i
  let (le, l, p) ← match n with
    | .bvar i => pure (mkApp (mkConst ``Fragment.Expr.bvar) (nat i), i + 1, false)
    | .sort u => pure (mkApp (mkConst ``Fragment.Expr.sort) (← lv u), 0, lvlHasP u)
    | .const c ls => pure (mkApp2 (mkConst ``Fragment.Expr.const) (str c) (← lvs ls), 0, ls.any lvlHasP)
    | .app f a =>
      pure (mkApp2 (mkConst ``Fragment.Expr.app) (← L f) (← L a), max (← lo f) (← lo a), (← get).hasP[f]! || (← get).hasP[a]!)
    | .lam f a =>
      pure (mkApp2 (mkConst ``Fragment.Expr.lam) (← L f) (← L a), max (← lo f) ((← lo a) - 1), (← get).hasP[f]! || (← get).hasP[a]!)
    | .pi f a =>
      pure (mkApp2 (mkConst ``Fragment.Expr.pi) (← L f) (← L a), max (← lo f) ((← lo a) - 1), (← get).hasP[f]! || (← get).hasP[a]!)
    | .letE t v b =>
      pure (mkApp3 (mkConst ``Fragment.Expr.letE) (← L t) (← L v) (← L b),
        max (max (← lo t) (← lo v)) ((← lo b) - 1),
        (← get).hasP[t]! || (← get).hasP[v]! || (← get).hasP[b]!)
  modifyGet fun s =>
    let i := s.nodes.size
    (i, { s with nodes := s.nodes.push n, ids := s.ids.insert n i, loose := s.loose.push l,
                 hasP := s.hasP.push p, lex := s.lex.push le })

partial def ofFE : FE → M Nat
  | .bvar i => mk (.bvar i)
  | .sort u => mk (.sort u)
  | .const c ls => mk (.const c ls)
  | .app f a => do mk (.app (← ofFE f) (← ofFE a))
  | .lam f a => do mk (.lam (← ofFE f) (← ofFE a))
  | .pi f a => do mk (.pi (← ofFE f) (← ofFE a))
  | .letE t v b => do mk (.letE (← ofFE t) (← ofFE v) (← ofFE b))

unsafe def ofSharedImpl (e : FE) : M Nat := do
  let p := ptrAddrUnsafe e
  if let some (_, i) := (← get).byAddr[p]? then return i
  let r ← match e with
    | .app f a => do mk (.app (← ofSharedImpl f) (← ofSharedImpl a))
    | .lam f a => do mk (.lam (← ofSharedImpl f) (← ofSharedImpl a))
    | .pi f a => do mk (.pi (← ofSharedImpl f) (← ofSharedImpl a))
    | .letE t v b => do mk (.letE (← ofSharedImpl t) (← ofSharedImpl v) (← ofSharedImpl b))
    | e => ofFE e
  modify fun s => { s with byAddr := s.byAddr.insert p (e, r) }
  return r

/-- Visit each shared subterm of the input once. -/
@[implemented_by ofSharedImpl] opaque ofShared (e : FE) : M Nat

def cons (A Γ : Nat) : M Nat := do
  let s ← get
  if let some i := s.ctxIds[(A, Γ)]? then return i
  let le := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Fragment.Expr) s.lex[A]! s.ctxs[Γ]!.2.2
  let i := s.ctxs.size
  set { s with ctxs := s.ctxs.push (A, Γ, le), ctxIds := s.ctxIds.insert (A, Γ) i }
  return i
def G (Γ : Nat) : M LE := return (← get).ctxs[Γ]!.2.2

partial def pp (e : Nat) (d : Nat := 6) : M String := do
  if d == 0 then return "…"
  match ← nd e with
  | .bvar i => return s!"#{i}"
  | .sort u => return s!"Sort {(lvl u).getD 0}"
  | .const c _ => return c
  | .app f a => return s!"({← pp f (d - 1)} {← pp a (d - 1)})"
  | .lam A b => return s!"(λ {← pp A (d - 1)}. {← pp b (d - 1)})"
  | .pi A b => return s!"(Π {← pp A (d - 1)}. {← pp b (d - 1)})"
  | .letE _ v b => return s!"(let {← pp v (d - 1)}; {← pp b (d - 1)})"

/-! ## Adding theorems -/

/-- The namespace a subject's theorems are stored in. -/
class Ns where
  ns : Lean.Name
  setting : Setting
  W : LE

variable [Ns]

/-- Every judgment in this run uses the same setting constant. -/
def rule (n : Lean.Name) : LE := mkApp (mkConst n) Ns.W

def towerRule (n : Lean.Name) : LE :=
  mkApp3 (mkConst n) (.bvar 0) (mkApp (mkConst ``Setting.N) Ns.W) (rule ``Setting.adm)

def thmName (s : String) (k : Nat) : Lean.Name := .str Ns.ns s!"{s}{k}"
/-- The mark on an error that came out of a declaration's submission to the kernel, and from nowhere else. -/
def kernelMark : Lean.Name := `FiniteTowerAcceptance.refusedAtSubmission
/-- Lean's `addDecl`; its error carries the mark. -/
def submit (d : Declaration) : CoreM Unit := do
  try addDecl d catch
    | .error ref msg => throw (.error ref (.tagged kernelMark msg))
    | e => throw e
def addThm (n : Lean.Name) (type value : LE) : CoreM Unit :=
  submit (.thmDecl { name := n, levelParams := [], type, value })
def addDef (n : Lean.Name) (type value : LE) : CoreM Unit :=
  submit (.defnDecl { name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe })

/-- A small statement proved by evaluation in the kernel, once per statement (`pf`'s type evaluates to it). -/
def byEval (type pf : LE) : M LE := do
  if let some e := (← get).aux[type]? then return e
  let n := thmName "aux" (← get).auxN
  let t0 ← IO.monoMsNow
  addThm n type pf
  let t1 ← IO.monoMsNow
  let e := mkConst n
  modify fun s => { s with auxN := s.auxN + 1, aux := s.aux.insert type e, auxMs := s.auxMs + (t1 - t0) }
  return e

/-! ## Closedness, level parameters, lifting, instantiation -/

partial def cl (k e : Nat) : M LE := do
  if let some p := (← get).mCl[(k, e)]? then return p
  let r ← lo e
  let p ← (do
    if r < k then return mkApp5 (mkConst ``KernelAcceptance.Cl.mono) (nat r) (nat k) (← L e) reflTrue (← cl r e)
    else match ← nd e with
      | .bvar i => pure (mkApp (mkConst ``KernelAcceptance.Cl.bvar) (nat i))
      | .sort u => return mkApp (mkConst ``KernelAcceptance.Cl.sort) (← lv u)
      | .const c ls => return mkApp2 (mkConst ``KernelAcceptance.Cl.const) (str c) (← lvs ls)
      | .app f a => return mkApp5 (mkConst ``KernelAcceptance.Cl.app) (nat k) (← L f) (← L a) (← cl k f) (← cl k a)
      | .lam f a => return mkApp5 (mkConst ``KernelAcceptance.Cl.lam) (nat k) (← L f) (← L a) (← cl k f) (← cl (k + 1) a)
      | .pi f a => return mkApp5 (mkConst ``KernelAcceptance.Cl.pi) (nat k) (← L f) (← L a) (← cl k f) (← cl (k + 1) a)
      | .letE t v b =>
        return mkApp7 (mkConst ``KernelAcceptance.Cl.letE) (nat k) (← L t) (← L v) (← L b) (← cl k t) (← cl k v) (← cl (k + 1) b) : M LE)
  modify fun s => { s with mCl := s.mCl.insert (k, e) p }
  return p

partial def lp (ps : List String) (e : Nat) : M LE := do
  if let some p := (← get).mLP[(ps, e)]? then return p
  let pe := strsE ps
  let p ← (do match ← nd e with
    | .bvar i => pure (mkApp2 (mkConst ``KernelAcceptance.LP.bvar) pe (nat i))
    | .sort u => do
      unless Fragment.Level.paramsIn ps u do throwError "a level parameter that is not declared"
      let h ← byEval (isTrue' (mkApp2 (mkConst ``Fragment.Level.paramsIn) pe (← lv u))) reflTrue
      return mkApp3 (mkConst ``KernelAcceptance.LP.sort) pe (← lv u) h
    | .const c [] => pure (mkApp2 (mkConst ``KernelAcceptance.LP.const0) pe (str c))
    | .const c ls => do
      unless ls.all (Fragment.Level.paramsIn ps ·) do throwError "a level parameter that is not declared"
      let ll ← lvs ls
      let ty := isTrue' (mkApp3 (mkConst ``List.all [0]) (mkConst ``Fragment.Level) ll
        (mkApp (mkConst ``Fragment.Level.paramsIn) pe))
      return mkApp4 (mkConst ``KernelAcceptance.LP.const) pe (str c) ll (← byEval ty reflTrue)
    | .app f a => return mkApp5 (mkConst ``KernelAcceptance.LP.app) pe (← L f) (← L a) (← lp ps f) (← lp ps a)
    | .lam f a => return mkApp5 (mkConst ``KernelAcceptance.LP.lam) pe (← L f) (← L a) (← lp ps f) (← lp ps a)
    | .pi f a => return mkApp5 (mkConst ``KernelAcceptance.LP.pi) pe (← L f) (← L a) (← lp ps f) (← lp ps a)
    | .letE t v b =>
      return mkApp7 (mkConst ``KernelAcceptance.LP.letE) pe (← L t) (← L v) (← L b) (← lp ps t) (← lp ps v) (← lp ps b) : M LE)
  modify fun s => { s with mLP := s.mLP.insert (ps, e) p }
  return p

partial def lift (n e k : Nat) : M (Nat × LE) := do
  if let some p := (← get).mLift[(n, e, k)]? then return p
  let r ← (do
    if (← lo e) ≤ k then return (e, mkApp4 (mkConst ``KernelAcceptance.LiftEq.closed) (nat n) (← L e) (nat k) (← cl k e))
    else if n == 0 then return (e, mkApp2 (mkConst ``KernelAcceptance.LiftEq.zero) (← L e) (nat k))
    else match ← nd e with
      | .bvar i =>
        let j := i + n
        return (← mk (.bvar j), mkApp6 (mkConst ``KernelAcceptance.LiftEq.bvar) (nat n) (nat i) (nat k) (nat j) reflTrue
          (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (nat j)))
      | .app f a => go2 ``KernelAcceptance.LiftEq.app .app f a k k
      | .lam f a => go2 ``KernelAcceptance.LiftEq.lam .lam f a k (k + 1)
      | .pi f a => go2 ``KernelAcceptance.LiftEq.pi .pi f a k (k + 1)
      | .letE t v b => do
        let (t', ht) ← lift n t k
        let (v', hv) ← lift n v k
        let (b', hb) ← lift n b (k + 1)
        return (← mk (.letE t' v' b'), mkAppN (mkConst ``KernelAcceptance.LiftEq.letE)
          #[nat n, ← L t, ← L v, ← L b, nat k, ← L t', ← L v', ← L b', ht, hv, hb])
      | _ => throwError "lift" : M (Nat × LE))
  modify fun s => { s with mLift := s.mLift.insert (n, e, k) r }
  return r
where
  go2 (lem : Lean.Name) (c : Nat → Nat → Node) (f a k k' : Nat) : M (Nat × LE) := do
    let (f', hf) ← lift n f k
    let (a', ha) ← lift n a k'
    return (← mk (c f' a'), mkAppN (mkConst lem) #[nat n, ← L f, ← L a, nat k, ← L f', ← L a', hf, ha])

partial def inst (e a k : Nat) : M (Nat × LE) := do
  if let some p := (← get).mInst[(e, a, k)]? then return p
  let r ← (do
    if (← lo e) ≤ k then return (e, mkApp4 (mkConst ``KernelAcceptance.InstEq.closed) (← L e) (← L a) (nat k) (← cl k e))
    else match ← nd e with
      | .bvar i =>
        if i == k then
          let (a', h) ← lift k a 0
          return (a', mkApp4 (mkConst ``KernelAcceptance.InstEq.hit) (← L a) (nat k) (← L a') h)
        else return (← mk (.bvar (i - 1)), mkApp4 (mkConst ``KernelAcceptance.InstEq.above) (nat (i - 1)) (← L a) (nat k) reflTrue)
      | .app f b => go2 ``KernelAcceptance.InstEq.app .app f b k
      | .lam f b => go2 ``KernelAcceptance.InstEq.lam .lam f b (k + 1)
      | .pi f b => go2 ``KernelAcceptance.InstEq.pi .pi f b (k + 1)
      | .letE t v b => do
        let (t', ht) ← inst t a k
        let (v', hv) ← inst v a k
        let (b', hb) ← inst b a (k + 1)
        return (← mk (.letE t' v' b'), mkAppN (mkConst ``KernelAcceptance.InstEq.letE)
          #[← L t, ← L v, ← L b, ← L a, nat k, ← L t', ← L v', ← L b', ht, hv, hb])
      | _ => throwError "inst" : M (Nat × LE))
  modify fun s => { s with mInst := s.mInst.insert (e, a, k) r }
  return r
where
  go2 (lem : Lean.Name) (c : Nat → Nat → Node) (f b k' : Nat) : M (Nat × LE) := do
    let (f', hf) ← inst f a k
    let (b', hb) ← inst b a k'
    -- a lying producer uses the λ lemma for an application
    let lem := if (← get).cfg.lieInst && lem == ``KernelAcceptance.InstEq.app then ``KernelAcceptance.InstEq.lam else lem
    return (← mk (c f' b'), mkAppN (mkConst lem) #[← L f, ← L b, ← L a, nat k, ← L f', ← L b', hf, hb])

def levelTy : LE := mkConst ``Fragment.Level

partial def instL (ps : List String) (ls : List FL) (e : Nat) : M (Nat × LE) := do
  if let some p := (← get).mInstL[(ps, ls, e)]? then return p
  let pe := strsE ps
  let le ← lvs ls
  let r ← (do
    if !(← get).hasP[e]! then return (e, mkApp4 (mkConst ``KernelAcceptance.InstLEq.same) pe le (← L e) (← lp [] e))
    else match ← nd e with
      | .sort u => do
        let v := Fragment.Level.subst ps ls u
        let ty := mkApp3 (mkConst ``Eq [1]) levelTy (mkApp3 (mkConst ``Fragment.Level.subst) pe le (← lv u)) (← lv v)
        let h ← byEval ty (mkApp2 (mkConst ``Eq.refl [1]) levelTy (← lv v))
        return (← mk (.sort v), mkApp5 (mkConst ``KernelAcceptance.InstLEq.sort) pe le (← lv u) (← lv v) h)
      | .const c us => do
        let vs := us.map (Fragment.Level.subst ps ls)
        let lty := mkApp (mkConst ``List [0]) levelTy
        let ty := mkApp3 (mkConst ``Eq [1]) lty (mkApp4 (mkConst ``List.map [0, 0]) levelTy levelTy
          (mkApp2 (mkConst ``Fragment.Level.subst) pe le) (← lvs us)) (← lvs vs)
        let h ← byEval ty (mkApp2 (mkConst ``Eq.refl [1]) lty (← lvs vs))
        return (← mk (.const c vs), mkApp6 (mkConst ``KernelAcceptance.InstLEq.const) pe le (str c) (← lvs us) (← lvs vs) h)
      | .app f a => go2 ``KernelAcceptance.InstLEq.app .app f a pe le
      | .lam f a => go2 ``KernelAcceptance.InstLEq.lam .lam f a pe le
      | .pi f a => go2 ``KernelAcceptance.InstLEq.pi .pi f a pe le
      | .letE t v b => do
        let (t', ht) ← instL ps ls t
        let (v', hv) ← instL ps ls v
        let (b', hb) ← instL ps ls b
        return (← mk (.letE t' v' b'), mkAppN (mkConst ``KernelAcceptance.InstLEq.letE)
          #[pe, le, ← L t, ← L v, ← L b, ← L t', ← L v', ← L b', ht, hv, hb])
      | _ => throwError "instL" : M (Nat × LE))
  modify fun s => { s with mInstL := s.mInstL.insert (ps, ls, e) r }
  return r
where
  go2 (lem : Lean.Name) (c : Nat → Nat → Node) (f a : Nat) (pe le : LE) : M (Nat × LE) := do
    let (f', hf) ← instL ps ls f
    let (a', ha) ← instL ps ls a
    return (← mk (c f' a'), mkAppN (mkConst lem) #[pe, le, ← L f, ← L a, ← L f', ← L a', hf, ha])

/-! ## The environment -/

def V (k : Nat) : LE := mkConst (thmName "V" k)
def E : M LE := return V (← get).size

/-- `Ext V_a V_size`, along the dyadic steps `ext t a : Ext V_a V_(a+2^t)`. -/
partial def extTo (a : Nat) : M LE := do
  if let some p := (← get).mExt[a]? then return p
  let k := (← get).size
  let mut t := 0
  while (a % 2 ^ (t + 1) == 0) && a + 2 ^ (t + 1) ≤ k do t := t + 1
  let b := a + 2 ^ t
  let h := mkConst (thmName s!"ext{t}_" a)
  let p ← if b == k then pure h
    else pure (mkApp5 (mkConst ``KernelAcceptance.Ext.trans) (V a) (V b) (V k) h (← extTo b))
  modify fun s => { s with mExt := s.mExt.insert a p }
  return p

def look (c : CI) : M LE := do
  if let some p := (← get).mLook[c.name]? then return p
  let h := mkConst (thmName "look" c.pos)
  let k := (← get).size
  let p ← if c.pos + 1 == k then pure h
    else pure (mkApp6 (mkConst ``KernelAcceptance.Look.ext) (V (c.pos + 1)) (V k) (str c.name) c.ci (← extTo (c.pos + 1)) h)
  modify fun s => { s with mLook := s.mLook.insert c.name p }
  return p

def lenRefl (n : Nat) : LE := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (nat n)

/-! ## Head reduction (`C`, in every context) -/

def ctrans (a b c : Nat) (p q : Option LE) : M (Option LE) := do
  match p, q with
  | none, q => return q
  | p, none => return p
  | some p, some q => return some (mkApp6 (rule ``C.trans) (← E) (← L a) (← L b) (← L c) p q)

partial def headOf (e : Nat) : M Nat := do
  match ← nd e with
  | .app f _ => headOf f
  | _ => return e
partial def spineLen (e : Nat) : M Nat := do
  match ← nd e with
  | .app f _ => return (← spineLen f) + 1
  | _ => return 0

partial def argsOf (e : Nat) (acc : List Nat := []) : M (List Nat) := do
  match ← nd e with
  | .app f a => argsOf f (a :: acc)
  | _ => return acc

def instTy : LE := mkApp2 (mkConst ``Prod [0, 0]) (mkApp (mkConst ``List [0]) levelTy)
  (mkApp (mkConst ``List [0]) (mkConst ``Fragment.Expr))
def eqE (ty a b : LE) : LE := mkApp3 (mkConst ``Eq [1]) ty a b
def reflE (ty a : LE) : LE := mkApp2 (mkConst ``Eq.refl [1]) ty a

/-- A computation rule as a term (its right-hand side shared). -/
def ruleE (r : Fragment.RecRule) : M LE := do
  if r.inst.isSome then throwError "a nested rule"
  return mkApp5 (mkConst ``Fragment.RecRule.mk) (str r.ctor) (nat r.nfields) (← L (← ofFE r.rhs))
    (mkApp (mkConst ``Option.none [0]) instTy) (if r.k then mkConst ``true else mkConst ``false)

/-- The record of the constant `c`, at the place `k`: nothing is added to Lean's environment here. -/
def mkCI (k : Nat) (name : String) (i : Fragment.ConstInfo) : M CI := do
  let T ← ofShared i.type
  let (v, kindE) ← match i.kind with
    | .defn v => do let v ← ofShared v; pure (some v, mkApp (mkConst ``Fragment.ConstKind.defn) (← L v))
    | .recursor a b c d rs =>
      pure (none, mkApp5 (mkConst ``Fragment.ConstKind.recursor) (nat a) (nat b) (nat c) (nat d)
        (listE (mkConst ``Fragment.RecRule) (← rs.mapM ruleE)))
    | .ctor i a b => pure (none, mkApp3 (mkConst ``Fragment.ConstKind.ctor) (str i) (nat a) (nat b))
    | .induct a b cs _ =>
      pure (none, mkApp4 (mkConst ``Fragment.ConstKind.induct) (nat a) (nat b) (strsE cs) (mkConst (thmName "spec" k)))
    | .assumed => pure (none, mkConst ``Fragment.ConstKind.assumed)
  return { pos := k, name, ps := i.lparams, type := T, kind := i.kind, value := v, kindE, ci := mkConst (thmName "ci" k) }

/-- The constant `c`, if it is stored in the environment at hand. -/
def findC (c : String) : M (Option CI) := do
  return (← get).consts[c]?

def constOf (c : String) : M CI := do
  match ← findC c with
  | some i => return i
  | none => throwError "unknown constant {c}"

/-- The definition at the head: its position. -/
def deltaHead (e : Nat) : M (Option (Nat × String)) := do
  match ← nd (← headOf e) with
  | .const c ls =>
    match ← findC c with
    | some ci => return if ci.value.isSome && ls.length == ci.ps.length then some (ci.pos, c) else none
    | none => return none
  | _ => return none

/-- One δ step at the head. -/
partial def delta (e : Nat) : M (Option (Nat × LE)) := do
  if let some p := (← get).mDelta[e]? then return p
  let r ← match ← nd e with
    | .const c ls => do
      let some ci ← findC c | throwError "unknown constant {c}"
      match ci.value with
      | none => pure none
      | some v =>
        if ls.length != ci.ps.length then pure none
        else
          let hd := mkConst (thmName "dfeq" ci.pos)
          if ls.isEmpty then
            pure (some (v, mkApp7 (rule ``C.delta0) (← E) (str c) ci.ci (← L ci.type) (← L v) (← look ci) hd))
          else
            let (r, h) ← instL ci.ps ls v
            pure (some (r, mkAppN (rule ``C.delta) #[← E, str c, ← lvs ls, ci.ci, strsE ci.ps, ← L ci.type, ← L v,
              ← L r, ← look ci, hd, lenRefl ls.length, h]))
    | .app f a => do
      match ← delta f with
      | none => pure none
      | some (f', p) => pure (some (← mk (.app f' a), mkApp5 (rule ``C.appFn) (← E) (← L f) (← L f') (← L a) p))
    | _ => pure none
  modify fun s => { s with mDelta := s.mDelta.insert e r }
  return r

/-- A reduction's proof: `C` (every context) or `R` in the context at hand. -/
inductive RP where
  | c (p : LE)
  | r (p : LE)
  deriving Inhabited

/-- A reduction proof (or none: reflexivity) as an `R` proof. -/
def toR (Γ a b : Nat) (p : Option RP) : M LE := do
  match p with
  | none => return mkApp3 (rule ``R.refl) (← E) (← G Γ) (← L a)
  | some (.c p) => return mkApp5 (rule ``C.toR) (← E) (← G Γ) (← L a) (← L b) p
  | some (.r p) => return p

def rtrans (Γ a b c : Nat) (p q : Option RP) : M (Option RP) := do
  match p, q with
  | none, q => return q
  | p, none => return p
  | some (.c p), some (.c q) => return (← ctrans a b c (some p) (some q)).map .c
  | p, q => return some (.r (mkApp7 (rule ``R.trans) (← E) (← G Γ) (← L a) (← L b) (← L c) (← toR Γ a b p) (← toR Γ b c q)))

def overdue : M Unit := do
  let d := (← get).deadline
  if d != 0 then if (← IO.monoMsNow) > d then throwError "out of time"

/-- A speculative comparison may fail in the current context. A kernel rejection
of a generated auxiliary lemma must still reach the driver. -/
def attemptProof {α : Type} (m : M α) (fallback : α) : M α := do
  try m catch e =>
    if e.toMessageData.hasTag (· == kernelMark) then throw e
    overdue
    return fallback

/-! ## Longer derivations about closed terms, kept -/

/-- How much work a derivation has to be to become a theorem of its own. -/
def lemmaWork : Nat := 40

def tickWork : M Unit := modify fun s => { s with work := s.work + 1 }

/-- Put the theorem `pf : type` into Lean's environment, under a name of its own. -/
def addLemma (type pf : LE) : M LE := do
  let n := thmName "auxL" (← get).lemN
  let t0 ← IO.monoMsNow
  addThm n type pf
  let t1 ← IO.monoMsNow
  modify fun s => { s with lemN := s.lemN + 1, lemMs := s.lemMs + (t1 - t0) }
  return mkConst n

/-- A kept theorem `ext E_k E a b g thm` in the environment at hand. -/
def lift' (ext : Lean.Name) (k a b : Nat) (thm : LE) : M LE := do
  let n := (← get).size
  if k == n then return thm
  return mkApp6 (rule ext) (V k) (V n) (← L a) (← L b) (← extTo k) thm

/-- Run a reduction of the closed term `e` with its table of kept theorems. -/
def keepRed (table : St → Std.HashMap Nat (Nat × Nat × LE)) (put : St → Std.HashMap Nat (Nat × Nat × LE) → St) (e : Nat) (go : M (Nat × Option LE)) :
    M (Nat × Option LE) := do
  let s ← get
  if s.loose[e]! != 0 then return ← go
  if let some (k, r, thm) := (table s)[e]? then return (r, some (← lift' ``C.ext k e r thm))
  let w := s.work
  let (r, p) ← go
  let some p := p | return (r, p)
  if (← get).work - w < lemmaWork then return (r, some p)
  let thm ← addLemma (mkApp3 (rule ``C) (← E) (← L e) (← L r)) p
  modify fun s => { put s ((table s).insert e (s.size, r, thm)) with work := w + 1 }
  return (r, some thm)

/-- A proof made in the context that stands for any, in the context `Γ`. -/
def atCtx (Γ : Nat) (p : LE) : M LE := do
  if Γ == 1 then return p
  return p.replaceFVar (← G 1) (← G Γ)

/-- `∀ Γ, …` from a proof made in the context 1. -/
def anyCtx (p : LE) : M LE := do
  return .lam `Γ (mkApp (mkConst ``List [0]) (mkConst ``Fragment.Expr)) (p.abstract #[← G 1]) .default

/-! ## Inference and definitional equality -/

partial def at' (Γ i : Nat) : M (Nat × LE) := do
  if let some p := (← get).mAt[(Γ, i)]? then return p
  if Γ ≤ 1 then throwError "a bound variable with no binder"
  let (B, Δ, _) := (← get).ctxs[Γ]!
  let r ← (do match i with
    | 0 => return (B, mkApp2 (mkConst ``KernelAcceptance.At.zero) (← G Δ) (← L B))
    | i + 1 => do
      let (A, p) ← at' Δ i
      return (A, mkApp5 (mkConst ``KernelAcceptance.At.succ) (← G Δ) (← L B) (nat i) (← L A) p) : M (Nat × LE))
  modify fun s => { s with mAt := s.mAt.insert (Γ, i) r }
  return r

/-- How long the list of terms `σ` is. -/
partial def ctxLen (σ : Nat) : M Nat := do
  if σ == 0 then return 0
  return (← ctxLen (← get).ctxs[σ]!.2.1) + 1

/-- `e` with the terms `σ` (a list like a context, the last argument first) put in for the variables from `k` on: `SubEq σ k e r`. -/
partial def sub (σ k e : Nat) : M (Nat × LE) := do
  if σ == 0 then return (e, mkApp2 (mkConst ``KernelAcceptance.SubEq.none) (nat k) (← L e))
  if let some p := (← get).mSub[(σ, k, e)]? then return p
  let r ← (do
    if (← lo e) ≤ k then return (e, mkApp4 (mkConst ``KernelAcceptance.SubEq.closed) (← G σ) (nat k) (← L e) (← cl k e))
    else match ← nd e with
      | .bvar i => do
        let n ← ctxLen σ
        if i < k + n then
          let j := i - k
          let (a, h) ← at' σ j
          let (a', hl) ← lift k a 0
          return (a', mkApp8 (mkConst ``KernelAcceptance.SubEq.hit) (← G σ) (nat k) (nat j) (nat i) (← L a) (← L a') h (lenRefl i) |>.app hl)
        else
          let j := i - n
          return (← mk (.bvar j), mkApp8 (mkConst ``KernelAcceptance.SubEq.above)
            (← G σ) (nat k) (nat n) (nat j) (nat i) (lenRefl n) (lenRefl i) reflTrue)
      | .app f a => go2 ``KernelAcceptance.SubEq.app .app f a k
      | .lam f a => go2 ``KernelAcceptance.SubEq.lam .lam f a (k + 1)
      | .pi f a => go2 ``KernelAcceptance.SubEq.pi .pi f a (k + 1)
      | .letE t v b => do
        let (t', ht) ← sub σ k t
        let (v', hv) ← sub σ k v
        let (b', hb) ← sub σ (k + 1) b
        return (← mk (.letE t' v' b'), mkAppN (mkConst ``KernelAcceptance.SubEq.letE) #[← G σ, nat k, ← L t, ← L v, ← L b, ← L t', ← L v', ← L b', ht, hv, hb])
      | _ => throwError "sub" : M (Nat × LE))
  modify fun s => { s with mSub := s.mSub.insert (σ, k, e) r }
  return r
where
  go2 (lem : Lean.Name) (c : Nat → Nat → Node) (f a k' : Nat) : M (Nat × LE) := do
    let (f', hf) ← sub σ k f
    let (a', ha) ← sub σ k' a
    -- a lying producer uses the λ lemma for an application
    let lem := if (← get).cfg.lieInst && lem == ``KernelAcceptance.SubEq.app then ``KernelAcceptance.SubEq.lam else lem
    return (← mk (c f' a'), mkAppN (mkConst lem) #[← G σ, nat k, ← L f, ← L a, ← L f', ← L a', hf, ha])

def levelEq (u v : FL) : M (Option LE) := do
  if ProvedCore.Level.eqC u v then
    return some (← byEval (isTrue' (mkApp2 (mkConst ``ProvedCore.Level.eq) (← lv u) (← lv v))) reflTrue)
  else return none

/-- `c` applied to `args`, a missing argument filled with `Eq.refl` of its binder's left side. -/
def applyRefl (c : Lean.Name) (args : Array (Option LE)) : M LE := do
  let mut ty := (← getConstInfo c).type
  let mut e := mkConst c
  for a in args do
    let .forallE _ dom body _ := ty | throwError "applyRefl: too many arguments for {c}"
    let a ← match a with
      | some a => pure a
      | none =>
        unless dom.isAppOfArity ``Eq 3 do throwError "applyRefl: {c} wants an argument that is no equation"
        pure (mkApp2 (mkConst ``Eq.refl [1]) (dom.getArg! 0) (dom.getArg! 1))
    e := mkApp e a
    ty := body.instantiate1 a
  return e

def height (u : FL) : M Nat := do
  let some n := lvl u | throwError "expected a closed level"
  return n

def piHeight (u v : FL) : M Nat := do
  let a ← height u
  let b ← height v
  return if b == 0 then 0 else max (a + 1) b

def within (n : Nat) : M Unit := do
  if n > (← get).highest then modify fun s => { s with highest := n }
  if n > Ns.setting.N then throwError "height {n} is above the bound {Ns.setting.N}"

/-- Multiple entries may list levels of the same recursor. -/
def admission (c : String) (ls : List FL) : M LE := do
  if let some h := (← get).admitted[(c, ls)]? then return h
  let h ← match ls with
    | [] => pure (mkApp (rule ``Adm.nil) (str c))
    | [u] => do
      let k ← height u
      let entries := Ns.setting.elims
      let i := entries.findIdx fun e => e.1 == c && e.2.contains k
      if i == entries.length && !(← get).cfg.lieAdm then throwError "{c} at level {k} is not admitted"
      let ks := (entries[i]?.map Prod.snd).getD []
      let pf ← applyRefl ``Adm.elim #[Ns.W, str c, ← lv u, nat k, nat i, toExpr ks, none, reflTrue, none]
      byEval (mkApp2 (rule ``Adm) (str c) (← lvs ls)) pf
    | _ => throwError "{c} with {ls.length} levels is not admitted"
  modify fun s => { s with admitted := s.admitted.insert (c, ls) h }
  return h

def recordUse (c : String) (ls : List FL) : M Unit := do
  let ks ← ls.mapM height
  let old := (← get).recUses.getD c []
  modify fun s => { s with recUses := s.recUses.insert c ((ks ++ old).eraseDups.mergeSort) }

mutual

partial def whnfCore (e : Nat) : M (Nat × Option LE) := do
  if let some p := (← get).mCore[e]? then return p
  overdue
  tickWork
  let r ← keepRed (·.gCore) (fun s t => { s with gCore := t }) e do match ← nd e with
    | .app f a => do
      let h ← headOf e
      if (← nd h) matches .lam .. then
        -- β, as many arguments at once as there are binders
        let mut (cur, σ, t, args) := (h, 0, h, ← argsOf e)
        let mut p := mkApp2 (rule ``BN.nil) (← E) (← L h)
        while !args.isEmpty do
          let .lam A b ← nd cur | break
          let a := args.head!
          p := mkApp7 (rule ``BN.cons) (← E) (← L t) (← G σ) (← L A) (← L b) (← L a) p
          t ← mk (.app t a); σ ← cons a σ; cur := b; args := args.tail!
        let (r0, hs) ← sub σ 0 cur
        let mut r := r0
        let mut q := mkApp7 (rule ``BN.done) (← E) (← L t) (← G σ) (← L cur) (← L r) p hs
        for a in args do
          q := mkApp5 (rule ``C.appFn) (← E) (← L t) (← L r) (← L a) q
          t ← mk (.app t a); r ← mk (.app r a)
        let (r', q') ← whnfCore r
        pure (r', ← ctrans e r r' (some q) q')
      else do
        let (f', pf) ← whnfCore f
        let (e', p) ← match pf with
          | none => pure (e, none)
          | some pf => pure (← mk (.app f' a), some (mkApp5 (rule ``C.appFn) (← E) (← L f) (← L f') (← L a) pf))
        if (← nd (← headOf f')) matches .lam .. then
          let (r', q) ← whnfCore e'
          pure (r', ← ctrans e e' r' p q)
        else
        match ← iota none e' with
        | none => pure (e', p)
        | some (r, q) =>
          let (r', q') ← whnfCore r
          pure (r', ← ctrans e r r' (← ctrans e e' r p (some q)) q')
    | .letE t v b => do
      let (r, h) ← inst b v 0
      let p := mkApp6 (rule ``C.zeta) (← E) (← L t) (← L v) (← L b) (← L r) h
      let (r', q) ← whnfCore r
      pure (r', ← ctrans e r r' (some p) q)
    | _ => pure (e, none)
  modify fun s => { s with mCore := s.mCore.insert e r }
  return r

partial def whnf (e : Nat) : M (Nat × Option LE) := do
  if let some p := (← get).mWhnf[e]? then return p
  tickWork
  let r ← keepRed (·.gWhnf) (fun s t => { s with gWhnf := t }) e do
    let (e1, p1) ← whnfCore e
    match ← delta e1 with
    | none => pure (e1, p1)
    | some (e2, p2) => do
      let (e3, p3) ← whnf e2
      pure (e3, ← ctrans e e2 e3 (← ctrans e e1 e2 p1 (some p2)) p3)
  modify fun s => { s with mWhnf := s.mWhnf.insert e r }
  return r

/-- One step at the recursor at the head of `e` (a term `whnfCore` cannot reduce) in the context `Γ`: by K, or by
ι on a major that reaches its constructor only through such a step, or whose comparisons need the context. -/
partial def stepG (Γ e : Nat) : M (Option (Nat × LE)) := do
  let .const c us ← nd (← headOf e) | return none
  let some ci ← findC c | return none
  let .recursor nP nMot nMin nI rules := ci.kind | return none
  let n ← spineLen e
  let total := nP + nMot + nMin + nI + 1
  if n < total then return none
  if let some p := (← get).mStep[(Γ, e)]? then return p
  let r ← (do
    if n > total then
      let .app f a ← nd e | return none
      let some (f', p) ← stepG Γ f | return none
      return some (← mk (.app f' a), mkApp6 (rule ``R.appFn) (← E) (← G Γ) (← L f) (← L f') (← L a) p)
    if let some r ← (attemptProof (iota (some Γ) e) none) then return some r
    match rules.findIdx? (·.k) with
    | none => return none
    | some ri => (attemptProof (kStep Γ e c us ci ri) none) : M (Option (Nat × LE)))
  modify fun s => { s with mStep := s.mStep.insert (Γ, e) r }
  return r

/-- ι by K (`Red.iotaK`) at `e = c.{us} args`, `args` exactly the recursor's telescope, by its rule `ri`. -/
partial def kStep (Γ e : Nat) (c : String) (us : List FL) (ci : CI) (ri : Nat) : M (Option (Nat × LE)) := do
  let .recursor nP nMot nMin nI rules := ci.kind | return none
  if us.length != ci.ps.length then return none
  let args ← argsOf e
  let rl := rules[ri]!
  let pars := args.take nP
  let mm := (args.drop nP).take (nMot + nMin)
  let idx := (args.drop (nP + nMot + nMin)).take nI
  let maj := args.getLast!
  let (tM, hM) ← infer Γ maj
  let (tM', hr) ← whnfG Γ tM
  let .const I lsI ← nd (← headOf tM') | return none
  let targs ← argsOf tM'
  let mut F ← mk (.const rl.ctor lsI)
  for a in targs.take nP do F ← mk (.app F a)
  let (tF, hF) ← infer Γ F
  -- a lying producer skips K's type check
  let hq ← if (← get).cfg.lieK then pure (mkApp3 (rule ``Q.refl) (← E) (← G Γ) (← L tF))
    else match ← defEq Γ tF tM' false with
      | some h => pure h
      | none => return none
  let (rhs', hrhs) ← instL ci.ps us (← ofFE rl.rhs)
  let mut r := rhs'
  for a in pars ++ mm do r ← mk (.app r a)
  let nExpr := mkConst ``Fragment.Expr
  let el (xs : List Nat) : M LE := return listE nExpr (← xs.mapM L)
  let natE (a b : Nat) : LE := mkApp2 (mkConst ``Nat.add) (nat a) (nat b)
  let hpis ← byEval (isTrue' (mkApp2 (mkConst ``Fragment.Expr.hasPis) (← L ci.type) (natE (nP + nMot + nMin + nI) 1))) reflTrue
  let rlE ← ruleE rl
  let rulesE := listE (mkConst ``Fragment.RecRule) (← rules.mapM ruleE)
  let hrl := mkApp4 (mkConst ``KernelAcceptance.iotaRule) rulesE (nat ri) rlE
    (reflE (mkApp (mkConst ``Option [0]) (mkConst ``Fragment.RecRule))
      (mkApp2 (mkConst ``Option.some [0]) (mkConst ``Fragment.RecRule) rlE))
  return some (r, mkAppN (rule ``R.iotaK) #[← E, ← G Γ, str c, ← lvs us, strsE ci.ps, ← L ci.type, nat nP, nat nMot,
    nat nMin, nat nI, rulesE, ← el pars, ← el mm, ← el idx, ← L maj, rlE, ← L tM, ← L tM', str I, ← lvs lsI, ← el targs,
    ← L F, ← L tF, ← L rhs', ← L e, ← L r, ← look ci, lenRefl us.length, lenRefl nP, lenRefl (nMot + nMin), lenRefl nI,
    hpis, hrl, reflTrue, hM, ← toR Γ tM tM' hr, reflE nExpr (← L tM'), reflE nExpr (← L F), hF, hq, hrhs,
    reflE nExpr (← L e), reflE nExpr (← L r)])

/-- `whnfCore`, then the steps that need the context. -/
partial def whnfCoreG (Γ e : Nat) : M (Nat × Option RP) := do
  let (e1, p1) ← whnfCore e
  match ← stepG Γ e1 with
  | none => return (e1, p1.map .c)
  | some (e2, q) =>
    let (e3, p3) ← whnfCoreG Γ e2
    return (e3, ← rtrans Γ e e2 e3 (← rtrans Γ e e1 e2 (p1.map .c) (some (.r q))) p3)

/-- `whnf`, then the steps that need the context. -/
partial def whnfG (Γ e : Nat) : M (Nat × Option RP) := do
  let (e1, p1) ← whnf e
  match ← stepG Γ e1 with
  | none => return (e1, p1.map .c)
  | some (e2, q) =>
    let (e3, p3) ← whnfG Γ e2
    return (e3, ← rtrans Γ e e2 e3 (← rtrans Γ e e1 e2 (p1.map .c) (some (.r q))) p3)

/-- ι at `e = c.{us} args`, `args` exactly the recursor's telescope: `Red.iotaStrict` or `Red.iotaSlot`, in every
context (its comparisons are made in the context that stands for any). -/
partial def iota (g : Option Nat) (e : Nat) : M (Option (Nat × LE)) := do
  let .const c us ← nd (← headOf e) | return none
  let some ci ← findC c | return none
  let .recursor nP nMot nMin nI rules := ci.kind | return none
  let args ← argsOf e
  if args.length != nP + nMot + nMin + nI + 1 || us.length != ci.ps.length then return none
  let pars := args.take nP
  let mm := (args.drop nP).take (nMot + nMin)
  let idx := (args.drop (nP + nMot + nMin)).take nI
  let maj := args.getLast!
  let (major, hmaj) ← match g with
    | none => do let (m, h) ← whnf maj; pure (m, h.map RP.c)
    | some Γ => whnfG Γ maj
  let .const cj usj ← nd (← headOf major) | return none
  let some ri := rules.findIdx? (fun r => r.ctor == cj && r.inst.isNone) | return none
  let rl := rules[ri]!
  let cij ← constOf cj
  let margs ← argsOf major
  if margs.length != nP + rl.nfields || usj.length != cij.ps.length then return none
  let mpars := margs.take nP
  let fields := margs.drop nP
  let el (xs : List Nat) : M LE := return listE (mkConst ``Fragment.Expr) (← xs.mapM L)
  let E ← E
  let (Tc', hTc) ← instL ci.ps us ci.type
  let (slot, hslot) ← piRes Tc' (pars ++ mm ++ idx)
  let .pi dM bM ← nd slot | return none
  let usd := us.drop (us.length - usj.length)
  unless ProvedCore.Level.eqListC usj usd do return none
  let some hpar ← listEq g mpars pars | return none
  let (Tj', hTj) ← instL cij.ps usj cij.type
  let (res, hres) ← piRes Tj' margs
  let .const I lsI ← nd (← headOf res) | return none
  let rargs ← argsOf res
  let some hidx ← listEq g (rargs.drop nP) idx | return none
  let natE (a b : Nat) : LE := mkApp2 (mkConst ``Nat.add) (nat a) (nat b)
  let nExpr := mkConst ``Fragment.Expr
  let total := natE (nP + nMot + nMin + nI) 1
  let pis (T n : LE) : M LE := byEval (isTrue' (mkApp2 (mkConst ``Fragment.Expr.hasPis) T n)) reflTrue
  let hpis ← pis (← L ci.type) total
  let hpisj ← pis (← L cij.type) (natE nP rl.nfields)
  let eqL (a b : LE) : LE := isTrue' (mkApp2 (mkConst ``ProvedCore.Level.eqList) a b)
  let hlev ← byEval (eqL (← lvs usj) (← lvs usd)) reflTrue
  let rhs ← ofFE rl.rhs
  let rlE ← ruleE rl
  let rulesE := listE (mkConst ``Fragment.RecRule) (← rules.mapM ruleE)
  let hrl := mkApp4 (mkConst ``KernelAcceptance.iotaRule) rulesE (nat ri) rlE
    (reflE (mkApp (mkConst ``Option [0]) (mkConst ``Fragment.RecRule))
      (mkApp2 (mkConst ``Option.some [0]) (mkConst ``Fragment.RecRule) rlE))
  let Eg ← match g with
    | none => pure #[E]
    | some Γ => pure #[E, ← G Γ]
  let hcRes := mkAppN (rule (if g.isSome then ``iotaResG else ``iotaRes)) (Eg ++ #[← L Tj', ← el margs, nat nP, ← el idx, ← L res, str I, ← lvs lsI,
    ← el (rargs.take nP), ← el (rargs.drop nP), hres, reflE nExpr (← L res), lenRefl nP, hidx])
  let hred ← match hmaj, g with
    | none, none => pure (mkApp2 (rule ``C.refl) E (← L maj))
    | some (.c h), none => pure h
    | some (.r _), none => throwError "iota: a step in one context"
    | h, some Γ => toR Γ maj major h
  let optInst := mkApp (mkConst ``Option.none [0]) instTy
  let common := Eg ++ #[str c, ← lvs us, strsE ci.ps, ← L ci.type, nat nP, nat nMot, nat nMin, nat nI, rulesE,
    ← el pars, ← el mm, ← el idx, ← L maj, str cj, ← lvs usj, strsE cij.ps, ← L cij.type, cij.kindE, ← el mpars, ← el fields,
    rlE, ← L Tc', ← L dM, ← L bM, ← L Tj']
  let pre := mkAppN (rule (if g.isSome then ``IotaPreG.mk else ``IotaPre.mk)) (common ++ #[← look ci, lenRefl us.length, lenRefl nP, lenRefl (nMot + nMin),
    lenRefl nI, hpis, hred, hrl, reflE (mkConst ``String) (str cj), reflE (mkApp (mkConst ``Option [0]) instTy) optInst,
    ← look cij, lenRefl usj.length, lenRefl nP, lenRefl rl.nfields, hpisj, hTc, hslot, hlev, hpar, hTj, hcRes])
  let (rhs', hrhs) ← instL ci.ps us rhs
  let mut r := rhs'
  for a in pars ++ mm ++ fields do r ← mk (.app r a)
  let tail := #[← L rhs', ← L e, ← L r, hrhs, reflE nExpr (← L e), reflE nExpr (← L r)]
  -- the strict case: the major's domain is a stored family that is never a proposition
  if let .const I₀ ls₀ ← nd (← headOf dM) then
    if let some c₀ ← findC I₀ then
      if let .induct nP₀ nI₀ cs₀ S₀ := c₀.kind then
        let dargs ← argsOf dM
        if ls₀.length == c₀.ps.length && dargs.length == nP₀ + nI₀
            && ProvedCore.Level.leC (.succ .zero) (S₀.sort.subst c₀.ps ls₀) then
          let spec := mkConst (thmName "spec" c₀.pos)
          let u := mkApp3 (mkConst ``Fragment.Level.subst) (strsE c₀.ps) (← lvs ls₀)
            (mkApp (mkConst ``Fragment.IndBase.sort) (mkApp (mkConst ``Fragment.IndSpec.toIndBase) spec))
          let hle ← byEval (isTrue' (mkApp2 (mkConst ``ProvedCore.Level.le) (← lv (.succ .zero)) u)) reflTrue
          let hp₀ ← pis (← L c₀.type) (natE nP₀ nI₀)
          return some (r, mkAppN (rule (if g.isSome then ``R.iotaStrict else ``C.iotaStrict)) (common ++ #[pre, str I₀, ← lvs ls₀, ← el dargs, strsE c₀.ps,
            ← L c₀.type, nat nP₀, nat nI₀, strsE cs₀, spec, reflE nExpr (← L dM), ← look c₀, lenRefl ls₀.length,
            lenRefl (nP₀ + nI₀), hp₀, hle] ++ tail))
  -- otherwise the constructor's arguments are certified
  let hadm ← admission cj usj
  match g with
  | some Γ => return some (r, mkAppN (rule ``R.iotaSlot) (common ++ #[pre, ← tele Γ Tj' margs, hadm] ++ tail))
  | none => pure ()
  let some t ← (attemptProof (some <$> tele 1 Tj' margs) none) | return none
  return some (r, mkAppN (rule ``C.iotaSlot) (common ++ #[pre, ← anyCtx t, hadm] ++ tail))

partial def piRes (T : Nat) (as : List Nat) : M (Nat × LE) := do
  let (r, h) ← go 0 T as
  return (r, mkApp4 (mkConst ``KernelAcceptance.PR.start) (← L T) (listE (mkConst ``Fragment.Expr) (← as.mapM L)) (← L r) h)
where
  go (σ T : Nat) : List Nat → M (Nat × LE)
  | [] => do
    let (r, h) ← sub σ 0 T
    return (r, mkApp4 (mkConst ``KernelAcceptance.PR.nil) (← G σ) (← L T) (← L r) h)
  | a :: as => do
    match ← nd T with
    | .pi A B =>
      let (r, h) ← go (← cons a σ) B as
      return (r, mkApp7 (mkConst ``KernelAcceptance.PR.cons) (← G σ) (← L A) (← L B) (← L a) (listE (mkConst ``Fragment.Expr) (← as.mapM L)) (← L r) h)
    | _ =>
      if σ == 0 then throwError "piResidual: the telescope is too short"
      let (T', hs) ← sub σ 0 T
      let (r, h) ← go 0 T' (a :: as)
      return (r, mkApp7 (mkConst ``KernelAcceptance.PR.force) (← G σ) (← L T) (← L T') (listE (mkConst ``Fragment.Expr) (← (a :: as).mapM L)) (← L r) hs h)

/-- `QL E as bs`, or in one context `QLG E Γ as bs`. -/
partial def listEq (g : Option Nat) (as bs : List Nat) : M (Option LE) := do
  let el (xs : List Nat) : M LE := return listE (mkConst ``Fragment.Expr) (← xs.mapM L)
  if as == bs then
    match g with
    | none => return some (mkApp2 (rule ``QL.same) (← E) (← el as))
    | some Γ => return some (mkApp3 (rule ``QLG.same) (← E) (← G Γ) (← el as))
  match as, bs with
  | a :: as, b :: bs =>
    let some h ← (attemptProof (defEq (g.getD 1) a b g.isNone) none) | return none
    let some hs ← listEq g as bs | return none
    match g with
    | none => return some (mkApp7 (rule ``QL.cons) (← E) (← L a) (← L b) (← el as) (← el bs) (← anyCtx h) hs)
    | some Γ => return some (mkApp8 (rule ``QLG.cons) (← E) (← G Γ) (← L a) (← L b) (← el as) (← el bs) h hs)
  | _, _ => return none

/-- Inclusion is directional, including its memo table. -/
partial def part (Γ a b : Nat) : M (Option LE) := do
  if a == b then return some (mkApp3 (rule ``P.refl) (← E) (← G Γ) (← L a))
  if let some h := (← get).mP[(Γ, a, b)]? then return h
  overdue
  tickWork
  let closed := (← lo a) == 0 && (← lo b) == 0
  let r ← (do
    if !closed then return ← partGo Γ a b
    if Γ != 1 then
      let some p ← part 1 a b | return none
      return some (← atCtx Γ p)
    let use (p : LE) : M LE := return mkApp5 (rule ``PA.at) (← E) (← G 1) (← L a) (← L b) p
    if let some (k, thm) := (← get).gP[(a, b)]? then return some (← use (← lift' ``PA.ext k a b thm))
    let w := (← get).work
    let some p ← partGo Γ a b | return none
    if (← get).work - w < lemmaWork then return some p
    let thm ← addLemma (mkApp3 (rule ``PA) (← E) (← L a) (← L b)) (← anyCtx p)
    modify fun s => { s with gP := s.gP.insert (a, b) (s.size, thm), work := w + 1 }
    return some (← use thm) : M (Option LE))
  modify fun s => { s with mP := s.mP.insert (Γ, a, b) r }
  return r

partial def partGo (Γ a b : Nat) : M (Option LE) := do
  let ofEq (h : LE) : M LE := return mkApp5 (rule ``P.of) (← E) (← G Γ) (← L a) (← L b) h
  if let some (some h) ← known Γ a b false then return some (← ofEq h)
  -- Try congruence before unfolding two applications of the same definition.
  if (← nd a) matches .app .. then
    if (← headOf a) == (← headOf b) && (← spineLen a) == (← spineLen b) then
      if let some h ← spineEq Γ a b true then return some (← ofEq h)
  let (a', ha) ← whnfG Γ a
  let (b', hb) ← whnfG Γ b
  if a != a' || b != b' then
    let some h ← part Γ a' b' | return none
    let h ← match hb with
      | none => pure h
      | some (.c p) => pure (mkApp7 (rule ``P.cR) (← E) (← G Γ) (← L a') (← L b) (← L b') p h)
      | some (.r p) => pure (mkApp7 (rule ``P.redR) (← E) (← G Γ) (← L a') (← L b) (← L b') p h)
    match ha with
    | none => return some h
    | some (.c p) => return some (mkApp7 (rule ``P.cL) (← E) (← G Γ) (← L a) (← L a') (← L b) p h)
    | some (.r p) => return some (mkApp7 (rule ``P.redL) (← E) (← G Γ) (← L a) (← L a') (← L b) p h)
  match ← nd a, ← nd b with
  | .sort u, .sort v =>
    unless (← get).cfg.liePart || leB u v do return none
    return some (mkApp5 (rule ``P.sort) (← E) (← G Γ) (← lv u) (← lv v) reflTrue)
  | .pi A B, .pi A' B' =>
    let some hA ← defEq Γ A A' false | return none
    let some hB ← part (← cons A' Γ) B B' | return none
    return some (mkApp8 (rule ``P.pi) (← E) (← G Γ) (← L A) (← L B) (← L A') (← L B') hA hB)
  | _, _ =>
    let some h ← defEq Γ a b false | return none
    return some (← ofEq h)

partial def requirePart (Γ a b : Nat) : M LE := do
  let some h ← part Γ a b | throwError "{(← pp a).take 280} is not a part of {(← pp b).take 280}"
  return h

partial def argument (Γ a b : Nat) : M LE := do
  if (← get).cfg.lieArg then return mkApp3 (rule ``P.refl) (← E) (← G Γ) (← L a)
  requirePart Γ a b

/-- `Tele W E Γ T as`. -/
partial def tele (Γ T : Nat) : List Nat → M LE
  | [] => return mkApp3 (rule ``Tele.nil) (← E) (← G Γ) (← L T)
  | a :: as => do
    let .pi A B ← nd T | throwError "a constructor's telescope is too short"
    let (ta, ha) ← infer Γ a
    let hd ← argument Γ ta A
    let (B', h) ← inst B a 0
    let hs ← tele Γ B' as
    return mkAppN (rule ``Tele.cons) #[← E, ← G Γ, ← L A, ← L B, ← L a, ← L ta, ← L B',
      listE (mkConst ``Fragment.Expr) (← as.mapM L), ha, hd, h, hs]


/-- A closed term's type is found once, in the context that stands for any. -/
partial def infer (Γ e : Nat) : M (Nat × LE) := do
  if let some p := (← get).mJ[(Γ, e)]? then return p
  let s ← get
  if s.loose[e]! != 0 || s.nodes[e]! matches .const .. | .sort .. then return ← inferGo Γ e
  if Γ != 1 then
    let (T, p) ← infer 1 e
    let r := (T, ← atCtx Γ p)
    modify fun s => { s with mJ := s.mJ.insert (Γ, e) r }
    return r
  if let some (k, T, thm) := s.gJ[e]? then
    let r := (T, mkApp5 (rule ``JA.at) (← E) (← G 1) (← L e) (← L T) (← lift' ``JA.ext k e T thm))
    modify fun s => { s with mJ := s.mJ.insert (1, e) r }
    return r
  let w := s.work
  let (T, p) ← inferGo 1 e
  if (← get).work - w < lemmaWork then return (T, p)
  let thm ← addLemma (mkApp3 (rule ``JA) (← E) (← L e) (← L T)) (← anyCtx p)
  let r := (T, mkApp5 (rule ``JA.at) (← E) (← G 1) (← L e) (← L T) thm)
  modify fun s => { s with gJ := s.gJ.insert e (s.size, T, thm), mJ := s.mJ.insert (1, e) r, work := w + 1 }
  return r

partial def inferGo (Γ e : Nat) : M (Nat × LE) := do
  overdue
  tickWork
  let r ← (do match ← nd e with
    | .bvar i => do
      let (A, p) ← at' Γ i
      let (T, h) ← lift (i + 1) A 0
      return (T, mkApp7 (rule ``J.bvar) (← E) (← G Γ) (nat i) (← L A) (← L T) p h)
    | .sort u => do
      let n := (← height u) + 1
      within n
      let w := FiniteTower.num n
      return (← mk (.sort w), mkApp5 (rule ``J.sort) (← E) (← G Γ) (← lv u) (← lv w) reflTrue)
    | .const c ls => do
      let ci ← constOf c
      if ls.length != ci.ps.length then throwError "{c}: the wrong number of levels"
      if let .recursor .. := ci.kind then recordUse c ls
      if ls.isEmpty then
        return (ci.type, mkApp7 (rule ``J.const0) (← E) (← G Γ) (str c) ci.ci (← L ci.type) (← look ci)
          (mkConst (thmName "ty0" ci.pos)))
      else
        let ha ← admission c ls
        let (T, h) ← instL ci.ps ls ci.type
        return (T, mkAppN (rule ``J.const) #[← E, ← G Γ, str c, ← lvs ls, ci.ci, strsE ci.ps, ← L ci.type,
          mkConst (thmName "kind" ci.pos), ← L T, ← look ci, mkConst (thmName "cieq" ci.pos), lenRefl ls.length, h, ha])
    | .app .. => do
      -- down to a part whose type is known, or the head
      let mut h := e
      let mut args : List Nat := []
      repeat
        let .app f a ← nd h | break
        h := f; args := a :: args
        if (← get).mJ.contains (Γ, h) then break
      let (T0, hT) ← infer Γ h
      let mut (t, T, σ) := (h, T0, 0)
      let mut sp := mkApp5 (rule ``Sp.start) (← E) (← G Γ) (← L t) (← L T) hT
      for a in args do
        let whole ← mk (.app t a)
        match ← nd T with
        | .pi A B =>
          let (A', hA) ← sub σ 0 A
          let (ta, ha) ← infer Γ a
          let common := #[← E, ← G Γ, ← L t, ← L A, ← L B, ← G σ, ← L a, ← L A']
          if ta == A' then
            sp := mkAppN (rule ``Sp.app0) (common ++ #[sp, hA, ha])
          else
            let hd ← argument Γ ta A'
            sp := mkAppN (rule ``Sp.app) (common ++ #[← L ta, sp, hA, ha, hd])
          t := whole; T := B; σ ← cons a σ
        | _ =>
          let (T', hs) ← sub σ 0 T
          let hj := mkApp8 (rule ``Sp.done) (← E) (← G Γ) (← L t) (← L T) (← G σ) (← L T') sp hs
          let (p, hr) ← whnfG Γ T'
          let .pi A B ← nd p | throwError "a function type is expected: {← pp t} : {← pp T'}, that is {← pp p}"
          let (ta, ha) ← infer Γ a
          let hd ← argument Γ ta A
          sp := mkAppN (rule ``Sp.red) #[← E, ← G Γ, ← L t, ← L T', ← L A, ← L B, ← L a, ← L ta, hj, ← toR Γ T' p hr, ha, hd]
          t := whole; T := B; σ ← cons a 0
      let (R, hs) ← sub σ 0 T
      return (R, mkApp8 (rule ``Sp.done) (← E) (← G Γ) (← L t) (← L T) (← G σ) (← L R) sp hs)
    | .lam A b => do
      let (s, u, hA, hs) ← sortOf Γ A
      within (← height u)
      let Δ ← cons A Γ
      let (bt, hb) ← infer Δ b
      let T ← mk (.pi A bt)
      match hs with
      | none => return (T, mkAppN (rule ``J.lam0) #[← E, ← G Γ, ← L A, ← L b, ← lv u, ← L bt, hA, reflTrue, hb])
      | some hs => do
        let r ← mk (.sort u)
        return (T, mkAppN (rule ``J.lam) #[← E, ← G Γ, ← L A, ← L b, ← L s, ← lv u, ← L bt, hA,
          ← toR Γ s r (some hs), reflTrue, hb])
    | .pi A b => do
      let (s, u, hA, hs) ← sortOf Γ A
      within (← height u)
      let Δ ← cons A Γ
      let (t, v, hB, ht) ← sortOf Δ b
      let n ← piHeight u v
      let w := if (← get).cfg.lieHeight then n - 1 else n
      within w
      let result := FiniteTower.num w
      let T ← mk (.sort result)
      if hs.isNone && ht.isNone then
        return (T, mkAppN (rule ``J.pi0) #[← E, ← G Γ, ← L A, ← L b, ← lv u, ← lv v, ← lv result, hA, hB, reflTrue])
      else
        return (T, mkAppN (rule ``J.pi) #[← E, ← G Γ, ← L A, ← L b, ← L s, ← L t, ← lv u, ← lv v, ← lv result, hA,
          ← toR Γ s (← mk (.sort u)) hs, hB, ← toR Δ t (← mk (.sort v)) ht, reflTrue])
    | .letE t v b => do
      let (s, u, hT, hs) ← sortOf Γ t
      let (tv, hv) ← infer Γ v
      let hd ← requirePart Γ tv t
      let (b', hb) ← inst b v 0
      let (B, hB) ← infer Γ b'
      return (B, mkAppN (rule ``J.letE) #[← E, ← G Γ, ← L t, ← L v, ← L b, ← L s, ← lv u, ← L tv, ← L b', ← L B,
        hT, ← toR Γ s (← mk (.sort u)) hs, hv, hd, hb, hB]) : M (Nat × LE))
  modify fun s => { s with mJ := s.mJ.insert (Γ, e) r }
  return r

/-- `J Γ A s` and `s` reducing to `sort u`. -/
partial def sortOf (Γ A : Nat) : M (Nat × FL × LE × Option RP) := do
  let (s, h) ← infer Γ A
  let (s', hr) ← whnfG Γ s
  let .sort u ← nd s' | throwError "a type is expected: {← pp A} : {← pp s}"
  return (s, u, h, hr)

/-- A term's type without any check (a hint for `isProof`; nothing is proved from it). -/
partial def tyQ (Γ e : Nat) : M Nat := do
  if let some p := (← get).mTy[(Γ, e)]? then return p
  if let some (t, _) := (← get).mJ[(Γ, e)]? then return t
  overdue
  let t ← (do match ← nd e with
    | .bvar i => do
      let (A, _) ← at' Γ i
      return (← lift (i + 1) A 0).1
    | .sort u => do mk (.sort (FiniteTower.num ((← height u) + 1)))
    | .const c ls => do
      let ci ← constOf c
      if ls.isEmpty then return ci.type else return (← instL ci.ps ls ci.type).1
    | .app f a => do
      let mut tf ← tyQ Γ f
      unless (← nd tf) matches .pi _ _ do tf := (← whnfG Γ tf).1
      let .pi _ B ← nd tf | throwError "no function type"
      return (← inst B a 0).1
    | .lam A b => do mk (.pi A (← tyQ (← cons A Γ) b))
    | .pi A b => do
      let u ← sortQ Γ A
      let v ← sortQ (← cons A Γ) b
      mk (.sort (FiniteTower.num (← piHeight u v)))
    | .letE _ v b => do tyQ Γ (← inst b v 0).1 : M Nat)
  modify fun s => { s with mTy := s.mTy.insert (Γ, e) t }
  return t

partial def sortQ (Γ A : Nat) : M FL := do
  let .sort u ← nd (← whnfG Γ (← tyQ Γ A)).1 | throwError "no type"
  return u

/-- The end of a telescope of Π. -/
partial def codom (e : Nat) : M Nat := do
  match ← nd e with
  | .pi _ B => codom B
  | _ => return e

/-- What a constant applied to anything can be, from its type alone: a proof (`some true`), never a proof
(`some false`), or not known. -/
partial def constPrf (c : String) : M (Option Bool) := do
  if let some r := (← get).mCPrf[c]? then return r
  let some ci ← findC c | return none
  let r ← (do match ← nd (← headOf (← codom ci.type)) with
    | .sort _ => return some false
    | .const D ls => do
      let some di ← findC D | return none
      let .sort u ← nd (← codom di.type) | return none
      let u := if ls.length == di.ps.length then u.subst di.ps ls else u
      if ProvedCore.Level.eqC u .zero then return some true
      else if ProvedCore.Level.leC (.succ .zero) u then return some false
      else return none
    | _ => return none : M (Option Bool))
  modify fun s => { s with mCPrf := s.mCPrf.insert c r }
  return r

/-- Is `e` a proof, as far as `tyQ` can tell? -/
partial def isProof (Γ e : Nat) : M Bool := do
  if let some p := (← get).mPrf[(Γ, e)]? then return p
  let r ← isProofCore Γ e
  modify fun s => { s with mPrf := s.mPrf.insert (Γ, e) r }
  return r

partial def isProofCore (Γ e : Nat) : M Bool := do
  match ← nd e with
  | .sort _ => return false
  | .pi _ _ => return false
  | .lam A b =>
    let Δ ← cons A Γ
    return (← isProof Δ b)
  | _ =>
    if let .const c _ ← nd (← headOf e) then
      if let some r ← constPrf c then return r
    attemptProof (do
      let T ← tyQ Γ e
      let u ← sortQ Γ T
      return ProvedCore.Level.eqC u .zero) false

/-- What earlier comparisons say about `a ≡ b`: also the other way round, and a full comparison that failed
answers for a speculative one. -/
partial def known (Γ a b : Nat) (spec : Bool) : M (Option (Option LE)) := do
  let m := (← get).mQ
  if let some r := m[(Γ, a, b, spec)]? then return some r
  match m[(Γ, b, a, spec)]? with
  | some (some h) => return some (some (mkApp5 (rule ``Q.symm) (← E) (← G Γ) (← L b) (← L a) h))
  | some none => return some none
  | none =>
    if spec then
      if let some none := m[(Γ, a, b, false)]? then return some none
      if let some none := m[(Γ, b, a, false)]? then return some none
    return none

/-- A proof of `a ≡ b`, or none. An error met on the way (a term with no type in the context at hand) is no proof
either, and is remembered like one; only running out of time goes through. -/
partial def defEq (Γ a b : Nat) (spec : Bool) : M (Option LE) := do
  if a == b then return some (mkApp3 (rule ``Q.refl) (← E) (← G Γ) (← L a))
  if let some r ← known Γ a b spec then return r
  let s ← get
  if s.loose[a]! == 0 && s.loose[b]! == 0 then
    if Γ != 1 then
      let r ← defEq 1 a b spec
      let r ← match r with
        | some p => pure (some (← atCtx Γ p))
        | none => pure none
      modify fun s =>
        let m := s.mQ.insert (Γ, a, b, spec) r
        { s with mQ := if r.isSome then m.insert (Γ, a, b, !spec) r else m }
      return r
    let use (a b k : Nat) (thm : LE) : M LE := do return mkApp5 (rule ``QA.at) (← E) (← G 1) (← L a) (← L b) (← lift' ``QA.ext k a b thm)
    if let some (k, thm) := s.gQ[(a, b)]? then return some (← use a b k thm)
    if let some (k, thm) := s.gQ[(b, a)]? then return some (mkApp5 (rule ``Q.symm) (← E) (← G 1) (← L b) (← L a) (← use b a k thm))
    if s.gNo.contains (a, b, false) || s.gNo.contains (b, a, false) || spec && (s.gNo.contains (a, b, true) || s.gNo.contains (b, a, true)) then return none
    let w := s.work
    let r ← defEqGo 1 a b spec
    let some p := r | modify fun s => { s with gNo := s.gNo.insert (a, b, spec) }; return none
    if (← get).work - w < lemmaWork then return r
    let thm ← addLemma (mkApp3 (rule ``QA) (← E) (← L a) (← L b)) (← anyCtx p)
    modify fun s => { s with gQ := s.gQ.insert (a, b) (s.size, thm), work := w + 1 }
    let r := some (← use a b (← get).size thm)
    modify fun s => { s with mQ := (s.mQ.insert (1, a, b, spec) r).insert (1, a, b, !spec) r }
    return r
  defEqGo Γ a b spec

partial def defEqGo (Γ a b : Nat) (spec : Bool) : M (Option LE) := do
  overdue
  tickWork
  let r ← (attemptProof (cmpHeads Γ a b spec) none)
  modify fun s =>
    let m := s.mQ.insert (Γ, a, b, spec) r
    { s with mQ := if r.isSome then m.insert (Γ, a, b, !spec) r else m }
  return r

partial def cmpHeads (Γ a b : Nat) (spec : Bool) : M (Option LE) := do
  -- two proofs, seen from the head alone: before any reduction
  if (← get).cfg.early then
    if let .const c _ ← nd (← headOf a) then
      if (← constPrf c) == some true then
        if let some h ← (attemptProof (irrel Γ a b) none) then return some h
  let (a', ha) ← whnfCoreG Γ a
  let (b', hb) ← whnfCoreG Γ b
  if a' == b' then
    match ha, hb with
    | some (.c ha), none => return some (mkApp5 (rule ``Q.cL0) (← E) (← G Γ) (← L a) (← L b) ha)
    | none, some (.c hb) => return some (mkApp5 (rule ``Q.cR0) (← E) (← G Γ) (← L a) (← L b) hb)
    | some (.c ha), some (.c hb) => return some (mkApp7 (rule ``Q.cL) (← E) (← G Γ) (← L a) (← L a') (← L b) ha
        (mkApp5 (rule ``Q.cR0) (← E) (← G Γ) (← L a') (← L b) hb))
    | ha, hb => return some (← redBoth Γ a a' b b' ha hb (mkApp3 (rule ``Q.refl) (← E) (← G Γ) (← L a')))
  let h ← (do
    if (← get).cfg.early then
      if ← isProof Γ a' then
        if let some h ← (attemptProof (irrel Γ a' b') none) then return some h
        if spec then return none
    defEqCore Γ a' b' spec : M (Option LE))
  match h with
  | none => return none
  | some h => return some (← redBoth Γ a a' b b' ha hb h)

partial def redBoth (Γ a a' b b' : Nat) (ha hb : Option RP) (h : LE) : M LE := do
  let h ← match hb with
    | none => pure h
    | some (.c hb) => pure (mkApp7 (rule ``Q.cR) (← E) (← G Γ) (← L a') (← L b) (← L b') hb h)
    | some (.r hb) => pure (mkApp7 (rule ``Q.redR) (← E) (← G Γ) (← L a') (← L b) (← L b') hb h)
  match ha with
  | none => return h
  | some (.c ha) => return mkApp7 (rule ``Q.cL) (← E) (← G Γ) (← L a) (← L a') (← L b) ha h
  | some (.r ha) => return mkApp7 (rule ``Q.redL) (← E) (← G Γ) (← L a) (← L a') (← L b) ha h

partial def defEqCore (Γ a b : Nat) (spec : Bool) : M (Option LE) := do
  match ← nd a, ← nd b with
  | .sort u, .sort v =>
    match ← levelEq u v with
    | some h => return some (mkApp5 (rule ``Q.sort) (← E) (← G Γ) (← lv u) (← lv v) h)
    | none => return none
  | .pi A B, .pi A' B' =>
    let some hA ← defEq Γ A A' spec | return none
    let some hB ← defEq (← cons A' Γ) B B' spec | return none
    return some (mkAppN (rule ``Q.pi) #[← E, ← G Γ, ← L A, ← L B, ← L A', ← L B', hA, hB])
  | .lam .., .lam .. =>
    if let some h ← attemptProof (lams Γ a b spec) none then
      return some (mkApp5 (rule ``Q.lam) (← E) (← G Γ) (← L a) (← L b) h)
    if spec then return none
    -- The inferred body types may only be included in the reverse direction.
    if let some h ← attemptProof (lams Γ b a false) none then
      let q := mkApp5 (rule ``Q.lam) (← E) (← G Γ) (← L b) (← L a) h
      return some (mkApp5 (rule ``Q.symm) (← E) (← G Γ) (← L b) (← L a) q)
    irrel Γ a b
  | _, _ => lazyDelta Γ a b spec

/-- `LOk Γ a b`. -/
partial def lams (Γ a b : Nat) (spec : Bool) : M (Option LE) := do
  if a == b then return some (mkApp3 (rule ``LOk.refl) (← E) (← G Γ) (← L a))
  match ← nd a, ← nd b with
  | .lam A c, .lam A' c' =>
    let some hA ← defEq Γ A A' spec | return none
    let some hb ← lams (← cons A' Γ) c c' spec | return none
    return some (mkAppN (rule ``LOk.outer) #[← E, ← G Γ, ← L A, ← L c, ← L A', ← L c', hA, hb])
  | _, _ =>
    let some h ← defEq Γ a b spec | return none
    let (t, ha) ← infer Γ a
    let (t', hb) ← infer Γ b
    let some ht ← part Γ t t' | return none
    return some (mkAppN (rule ``LOk.typed) #[← E, ← G Γ, ← L a, ← L b, ← L t, ← L t', h, ha, hb, ht])

partial def lazyDelta (Γ a b : Nat) (spec : Bool) : M (Option LE) := do
  let left : M (Option LE) := do
    let some (a', h) ← delta a | return none
    let some q ← defEq Γ a' b spec | return none
    return some (mkApp7 (rule ``Q.cL) (← E) (← G Γ) (← L a) (← L a') (← L b) h q)
  let right : M (Option LE) := do
    let some (b', h) ← delta b | return none
    let some q ← defEq Γ a b' spec | return none
    return some (mkApp7 (rule ``Q.cR) (← E) (← G Γ) (← L a) (← L b) (← L b') h q)
  match ← deltaHead a, ← deltaHead b with
  | none, none => structural Γ a b spec
  | some _, none => left
  | none, some _ => right
  | some (i, c), some (j, c') =>
    if c == c' then
      if (← spineLen a) == (← spineLen b) then
        if let some h ← spineEq Γ a b true then return some h
      let some (a', ha) ← delta a | return none
      let some (b', hb) ← delta b | return none
      let some q ← defEq Γ a' b' spec | return none
      return some (← redBoth Γ a a' b b' (some (.c ha)) (some (.c hb)) q)
    else if i > j then left else right

/-- Congruence down two spines of the same length. -/
partial def spineEq (Γ a b : Nat) (spec : Bool) : M (Option LE) := do
  if a == b then return some (mkApp3 (rule ``Q.refl) (← E) (← G Γ) (← L a))
  match ← nd a, ← nd b with
  | .app f x, .app g y =>
    if f == g then
      let some h ← defEq Γ x y spec | return none
      return some (mkApp6 (rule ``Q.appA) (← E) (← G Γ) (← L f) (← L x) (← L y) h)
    let some hf ← spineEq Γ f g spec | return none
    if x == y then return some (mkApp6 (rule ``Q.appF) (← E) (← G Γ) (← L f) (← L g) (← L x) hf)
    let some h ← defEq Γ x y spec | return none
    return some (mkAppN (rule ``Q.app) #[← E, ← G Γ, ← L f, ← L x, ← L g, ← L y, hf, h])
  | .const c us, .const c' vs =>
    if c == c' && ProvedCore.Level.eqListC us vs then
      let h ← byEval (isTrue' (mkApp2 (mkConst ``ProvedCore.Level.eqList) (← lvs us) (← lvs vs))) reflTrue
      return some (mkApp6 (rule ``Q.const) (← E) (← G Γ) (str c) (← lvs us) (← lvs vs) h)
    else return none
  | _, _ => return none

/-- η: the λ `a` against `f`, whose type reduces to a Π. -/
partial def eta (Γ a f : Nat) : M (Option LE) := do
  let .lam A b ← nd a | return none
  let (tb, h1) ← infer Γ f
  let (p, h2) ← whnfG Γ tb
  let .pi A' B ← nd p | return none
  let some h3 ← defEq Γ A' A false | return none
  let Δ ← cons A Γ
  let (f', hf) ← lift 1 f 0
  let fx ← mk (.app f' (← mk (.bvar 0)))
  let some h4 ← defEq Δ b fx false | return none
  let (t, h5) ← infer Δ b
  let args := #[← E, ← G Γ, ← L A, ← L b, ← L f, ← L tb, ← L A', ← L B, ← L f', ← L t, h1, ← toR Γ tb p h2, h3, hf, h4, h5]
  if let some h6 ← part Δ t B then return some (mkApp (mkAppN (rule ``Q.eta) args) h6)
  let some h6 ← part Δ B t | return none
  return some (mkApp (mkAppN (rule ``Q.etaR) args) h6)

partial def structural (Γ a b : Nat) (spec : Bool) : M (Option LE) := do
  if (← nd a) matches .lam .. then
    if let some h ← (attemptProof (eta Γ a b) none) then return some h
  else if (← nd b) matches .lam .. then
    if let some h ← (attemptProof (eta Γ b a) none) then
      return some (mkApp5 (rule ``Q.symm) (← E) (← G Γ) (← L b) (← L a) h)
  if (← spineLen a) == (← spineLen b) then
    if let some h ← spineEq Γ a b spec then return some h
  if spec then return none else irrel Γ a b

/-- Proof irrelevance. -/
partial def irrel (Γ a b : Nat) : M (Option LE) := do
  let (ta, h1) ← infer Γ a
  let (sa, u, h2, h3) ← sortOf Γ ta
  let some h4 ← levelEq u .zero | return none
  let (tb, h5) ← infer Γ b
  let (sb, v, h6, h7) ← sortOf Γ tb
  let some h8 ← levelEq v .zero | return none
  if (← defEq Γ ta tb false).isNone then return none
  return some (mkAppN (rule ``Q.irrel) #[← E, ← G Γ, ← L a, ← L ta, ← L sa, ← lv u, ← L b, ← L tb, ← L sb, ← lv v,
    h1, h2, ← toR Γ sa (← mk (.sort u)) h3, h4, h5, h6, ← toR Γ sb (← mk (.sort v)) h7, h8])

end

/-! ## Storing constants -/

def envTy : LE := mkConst ``Fragment.Env
def ciTy : LE := mkConst ``Fragment.ConstInfo

/-- Forget what was found for one declaration. -/
def St.clear (s : St) : St := { s with
  mExt := {}, mLook := {}, mCore := {}, mDelta := {}, mWhnf := {}, mJ := {}, mQ := {}, mStep := {}, mTy := {}, mPrf := {}, mP := {} }

def treeE : LE := mkConst (thmName "names" 0)

/-- A balanced search tree from the names' keys, sorted, to their places. -/
partial def treeOf (a : Array (Nat × Nat)) (lo hi : Nat) : LE :=
  if lo ≥ hi then mkConst ``NTree.leaf
  else
    let m := (lo + hi) / 2
    mkApp4 (mkConst ``NTree.node) (nat a[m]!.1) (nat a[m]!.2) (treeOf a lo m) (treeOf a (m + 1) hi)

/-- The places of the names, the modulus and the base of their keys: what every module of a file needs to know. -/
def setNames (b p : Nat) (names : List String) : M Unit := do
  let mut place : Std.HashMap String Nat := {}
  let mut k := 0
  for n in names do
    if place.contains n then throwError "{n} is declared twice"
    place := place.insert n k
    k := k + 1
  modify fun s => { s with base := b, modulus := p, place }

/-- The empty environment, with the tree of all the names of the file. -/
def startEnv (b p : Nat) (names : List String) : M Unit := do
  setNames b p names
  let keys := ((names.map (nkey b p)).toArray.zipIdx).qsort fun x y => x.1 < y.1
  addDef (thmName "names" 0) (mkConst ``NTree) (treeOf keys 0 keys.size)
  addDef (thmName "V" 0) envTy (mkConst ``Fragment.Env.empty)
  addThm (thmName "upto" 0) (mkApp5 (mkConst ``Upto) (nat b) (nat p) treeE (V 0) (nat 0)) (mkApp3 (mkConst ``Upto.empty) (nat b) (nat p) treeE)

def placeOf (name : String) : M Nat := do
  let some k := (← get).place[name]? | throwError "{name} is not among the names of the file"
  return k

/-- The key of `name`, and its proof. -/
def keyOf (name : String) : M (Nat × LE) := do
  let s ← get
  let n := nkey s.base s.modulus name
  let nm := str name
  return (n, mkApp7 (mkConst ``KernelAcceptance.nkey_eq) (nat s.base) (nat s.modulus) nm (toExpr name.toList) (nat n) (reflE (mkConst ``String) nm) (lenRefl n))

/-- `Fresh V_size name`: the place of `name` is not below the size. -/
def freshHere (name : String) : M LE := do
  let s ← get
  let m ← placeOf name
  if m < s.size then throwError "{name} is declared twice"
  let (n, hkey) ← keyOf name
  return mkAppN (mkConst ``Upto.fresh) #[nat s.base, nat s.modulus, treeE, V s.size, nat s.size, str name, nat n, nat m,
    mkConst (thmName "upto" s.size), hkey, lenRefl m, reflTrue]

/-- Store a constant and the facts needed by later lookups. -/
def store (name : String) (i : Fragment.ConstInfo) : M Unit := do
  let s ← get
  let k := s.size
  if (← placeOf name) != k then throwError "{name} is not the constant number {k}"
  if let .induct _ _ _ S := i.kind then addDef (thmName "spec" k) (mkConst ``Fragment.IndSpec) (toExpr S)
  let c ← mkCI k name i
  let ps := i.lparams; let T := c.type; let kindE := c.kindE; let ci := c.ci
  let lit := mkApp3 (mkConst ``Fragment.ConstInfo.mk) (strsE ps) (← L T) kindE
  addDef (thmName "ci" k) ciTy lit
  if ps.isEmpty then
    addThm (thmName "ty0" k) (mkApp2 (mkConst ``KernelAcceptance.Ty0) ci (← L T)) (mkApp4 (mkConst ``Exists.intro [1])
      (mkConst ``Fragment.ConstKind)
      (.lam `k (mkConst ``Fragment.ConstKind) (eqE ciTy ci (mkApp3 (mkConst ``Fragment.ConstInfo.mk) (strsE ps) (← L T)
        (.bvar 0))) .default)
      kindE (reflE ciTy ci))
  else
    addDef (thmName "kind" k) (mkConst ``Fragment.ConstKind) kindE
    addThm (thmName "cieq" k) (eqE ciTy ci (mkApp3 (mkConst ``Fragment.ConstInfo.mk) (strsE ps) (← L T)
      (mkConst (thmName "kind" k)))) (reflE ciTy ci)
  if c.value.isSome then addThm (thmName "dfeq" k) (eqE ciTy ci lit) (reflE ciTy ci)
  -- the environment
  let nm := str name
  addDef (thmName "V" (k + 1)) envTy (mkApp3 (mkConst ``Fragment.Env.add) (V k) nm ci)
  addThm (thmName "look" k) (mkApp3 (mkConst ``KernelAcceptance.Look) (V (k + 1)) nm ci) (mkApp3 (mkConst ``KernelAcceptance.Look.new) (V k) nm ci)
  let b := nat s.base; let p := nat s.modulus
  let (n, hkey) ← keyOf name
  addThm (thmName "key" k) (eqE (mkConst ``Nat) (mkApp3 (mkConst ``nkey) b p nm) (nat n)) hkey
  let key := mkConst (thmName "key" k)
  let upto := mkConst (thmName "upto" k)
  addThm (thmName "fresh" k) (mkApp2 (mkConst ``KernelAcceptance.Fresh) (V k) nm)
    (mkAppN (mkConst ``Upto.fresh) #[b, p, treeE, V k, nat k, nm, nat n, nat k, upto, key, lenRefl k, reflTrue])
  addThm (thmName "upto" (k + 1)) (mkApp5 (mkConst ``Upto) b p treeE (V (k + 1)) (nat (k + 1)))
    (mkAppN (mkConst ``Upto.add) #[b, p, treeE, V k, nat k, nm, ci, nat n, upto, key, lenRefl k])
  addThm (thmName "ext0_" k) (mkApp2 (mkConst ``KernelAcceptance.Ext) (V k) (V (k + 1)))
    (mkApp4 (mkConst ``KernelAcceptance.Ext.step) (V k) nm ci (mkConst (thmName "fresh" k)))
  let e := k + 1
  let mut t := 1
  while e % 2 ^ t == 0 do
    let a := e - 2 ^ t; let m := e - 2 ^ (t - 1)
    addThm (thmName s!"ext{t}_" a) (mkApp2 (mkConst ``KernelAcceptance.Ext) (V a) (V e))
      (mkApp5 (mkConst ``KernelAcceptance.Ext.trans) (V a) (V m) (V e) (mkConst (thmName s!"ext{t-1}_" a)) (mkConst (thmName s!"ext{t-1}_" m)))
    t := t + 1
  modify fun s => { s with size := k + 1, consts := s.consts.insert name c }.clear

/-- The constants a declaration stores, latest last. -/
def members : Checker.Translate.FDecl → Except String (List (String × Fragment.ConstInfo))
  | .defn c v => .ok [(c.name, ⟨c.lparams, c.type, .defn v⟩)]
  | .thm c _ => .ok [(c.name, ⟨c.lparams, c.type, .assumed⟩)]
  | .induct ts cs rs =>
    match ProvedCore.specOfE ts cs rs with
    | .error e => .error e.msg
    | .ok S => .ok ((S.name, S.indInfo) :: S.ctors.map (fun c => (c.name, S.ctorInfo c)) ++ [(S.recName, S.recInfo)])

def storeDecl (d : Checker.Translate.FDecl) : M Unit := do
  match members d with
  | .error e => throwError "no specification: {e}"
  | .ok ms => ms.forM fun (n, ci) => store n ci

/-! ## One declaration's check -/

structure Row where
  name : String
  isThm : Bool
  produceMs : Nat
  kernelMs : Nat
  auxMs : Nat
  linkMs : Nat

/-- Build and add `ok k : ∀ o, ThmOk V_k c ci v` (or `DefOk`), for the declaration about to be stored
at position `k`. The value of a theorem is the definition `val k`. -/
def check (d : Checker.Translate.FDecl) (dE : LE) : M Row := do
  let (c, v, isThm) ← match d with
    | .defn c v => pure (c, v, false)
    | .thm c v => pure (c, v, true)
    | .induct .. => throwError "expected a definition or theorem"
  let k := (← get).size
  let t0 ← IO.monoMsNow
  let aux0 := (← get).auxMs
  unless c.lparams.isEmpty do throwError "level parameters are not allowed"
  let T ← ofShared c.type
  let v ← ofShared v
  let (s, u, hT, hs) ← sortOf 0 T
  let (Tv, hv) ← infer 0 v
  let hd ← requirePart 0 Tv T
  let hu ← if isThm then do
      let some h ← levelEq u .zero | throwError "the statement is not a proposition"
      pure #[h]
    else pure #[]
  let hpT ← lp c.lparams T
  let hpv ← lp c.lparams v
  -- freshness of the name, proved here (the constant is stored later)
  let nm := str c.name
  let hf ← freshHere c.name
  let r ← mk (.sort u)
  let args := #[← E, nm, ← L T, ← L v, ← L s, ← lv u, ← L Tv, hf, hT, ← toR 0 s r hs, hv, hd, hpT, hpv] ++ hu
  let pf := mkAppN (rule (if isThm then ``thmOk else ``defOk)) args
  let vE ← L v
  let envE ← E
  let kindE := if isThm then mkConst ``Fragment.ConstKind.assumed else mkApp (mkConst ``Fragment.ConstKind.defn) vE
  let ci := mkApp3 (mkConst ``Fragment.ConstInfo.mk) (strsE c.lparams) (← L T) kindE
  let val := mkConst (thmName "val" k)
  if isThm then addDef (thmName "val" k) (mkConst ``Fragment.Expr) (← L v)
  let body := if isThm then mkAppN (towerRule ``FiniteTower.ThmOk) #[envE, nm, ci, val]
    else mkAppN (towerRule ``FiniteTower.DefOk) #[envE, nm, ci]
  let type := Lean.Expr.forallE `o (mkConst ``Fragment.LevelOracle) body .default
  let t1 ← IO.monoMsNow
  let aux1 := (← get).auxMs
  addThm (thmName "ok" k) type pf
  let t3 ← IO.monoMsNow
  -- the same about the subject's own declaration `dE`
  let declTy := mkConst ``Fragment.Decl
  let x := if isThm then mkApp3 (mkConst ``Fragment.Decl.thm) nm ci val else mkApp2 (mkConst ``Fragment.Decl.defn) nm ci
  let hd := reflE (mkApp (mkConst ``List [0]) declTy) (listE declTy [x])
  let okE := mkConst (thmName "ok" k)
  addThm (thmName "acc" k) (mkApp2 (rule ``DeclOk) envE dE)
    (if isThm then mkAppN (rule ``DeclOk.thm) #[envE, dE, nm, ci, val, hd, okE]
      else mkAppN (rule ``DeclOk.defn) #[envE, dE, nm, ci, hd, okE])
  let t4 ← IO.monoMsNow
  return { name := c.name, isThm, produceMs := t1 - t0 - (aux1 - aux0), auxMs := aux1 - aux0, kernelMs := t3 - t1, linkMs := t4 - t3 }

/-- Clear the per-declaration memos. -/
def fresh : M Unit := modify St.clear

/-! ## An inductive block -/

/-- `CtxTy V_size B tail l i`, for the context `l` over the context `tail`. -/
partial def ctxTy (B : LE) (test : Nat → FL → Bool) (failure : String) (tail : Nat) (l : List Nat) (i : Nat) : M LE := do
  match l with
  | [] => return mkApp4 (rule ``CtxTy.nil) (← E) B (← G tail) (nat i)
  | A :: l =>
    let Γ ← l.foldrM (fun A Γ => cons A Γ) tail
    let (s, v, h, h') ← sortOf Γ A
    unless test i v do throwError "{← pp A} at height {← height v} {failure}"
    let hs ← ctxTy B test failure tail l (i + 1)
    return mkAppN (rule ``CtxTy.cons) #[← E, B, ← G tail, ← L A, listE (mkConst ``Fragment.Expr) (← l.mapM L), nat i,
      ← L s, ← lv v, h, ← toR Γ s (← mk (.sort v)) h', reflTrue, hs]

def exprList (l : List Nat) : M LE := return listE (mkConst ``Fragment.Expr) (← l.mapM L)

/-- `TelesTy V_size S ctx fs i`. -/
partial def telesTy (spec : Fragment.IndSpec) (S : LE) (params : Nat) (ctx : List Nat) (fs : List Fragment.Field) (i : Nat) : M LE := do
  let fT := mkConst ``Fragment.Field
  match fs with
  | [] => return mkApp4 (rule ``TelesTy.nil) (← E) S (← exprList ctx) (nat i)
  | f :: fs =>
    let h ← telesTy spec S params ctx fs (i + 1)
    let rest := listE fT (fs.map toExpr)
    match f with
    | .ordinary A => return mkApp7 (rule ``TelesTy.ord) (← E) S (← exprList ctx) (toExpr A) rest (nat i) h
    | .reflexive tele es =>
      let tail ← (ctx.drop (i + 1)).foldrM (fun A Γ => cons A Γ) params
      let B := mkApp2 (mkConst ``teleB) (rule ``Setting.N) S
      let ht ← ctxTy B (teleB Ns.setting.N spec) "is not strictly below the block" tail (← tele.mapM ofFE) 0
      return mkAppN (rule ``TelesTy.refl) #[← E, S, ← exprList ctx, toExpr tele, toExpr es, rest, nat i, ht, h]
    | .container => throwError "a container field"

/-- Check the recursor and every rule at each admitted valuation, in the constructor environment. -/
def recTy (S : Fragment.IndSpec) (SE : LE) (vs : List (List Nat)) : M LE := do
  let E ← E
  let mut recs := mkApp2 (rule ``RecTy.nil) E SE
  let mut rest : List (List Nat) := []
  let recType ← ofFE S.recType
  let rules ← S.ctors.reverse.mapM fun c => do pure (c, ← ofFE (S.ruleType c))
  for vals in vs.reverse do
    let ls := vals.map FiniteTower.num
    let (T, h) ← infer 0 (← instL S.recLparams ls recType).1
    let mut hr := mkApp3 (rule ``RulesTy.nil) E SE (toExpr vals)
    let mut cs : List Fragment.CtorSpec := []
    for (c, ty) in rules do
      let (U, hu) ← infer 0 (← instL S.recLparams ls ty).1
      hr := mkApp8 (rule ``RulesTy.cons) E SE (toExpr vals) (toExpr c) (toExpr cs) (← L U) hu hr
      cs := c :: cs
    recs := mkApp8 (rule ``RecTy.cons) E SE (toExpr vals) (toExpr rest) (← L T) h hr recs
    rest := vals :: rest
  return recs

/-- Store a block and prove its acceptance in the environment before the former. -/
def checkBlock (d : Checker.Translate.FDecl) (dE : LE) : M Row := do
  let .induct ts cs rs := d | throwError "not a block"
  let S ← match ProvedCore.specOfE ts cs rs with
    | .ok S => pure S
    | .error e => throwError "no specification: {e.msg}"
  let t0 ← IO.monoMsNow
  let aux0 := (← get).auxMs
  let k := (← get).size
  let E0 ← E
  let SE := mkConst (thmName "spec" k)
  unless S.lparams.isEmpty do throwError "level parameters are not allowed"
  unless zeroB Ns.setting S do throwError "0 is not listed for {S.recName}"
  let names := S.name :: S.recName :: S.ctors.map (·.name)
  let mut hfr := mkApp (mkConst ``KernelAcceptance.AllFr.nil) E0
  let mut tl : List String := []
  for n in names.reverse do
    hfr := mkApp5 (mkConst ``KernelAcceptance.AllFr.cons) E0 (str n) (strsE tl) (← freshHere n) hfr
    tl := n :: tl
  let used := ((ProvedCore.Induct.specPieces S).flatMap Fragment.Expr.consts).eraseDups
  unless sideB S used do throwError "invalid inductive specification for {S.name}"
  let mut hst := mkApp (mkConst ``KernelAcceptance.AllSt.nil) E0
  let mut st : List String := []
  for n in used.reverse do
    let ci ← constOf n
    hst := mkApp6 (mkConst ``KernelAcceptance.AllSt.cons) E0 (str n) ci.ci (strsE st) (← look ci) hst
    st := n :: st
  let (T, hT) ← infer 0 (← ofFE S.indType)
  store S.name S.indInfo
  let E1 ← E
  let params ← S.params.mapM ofFE
  let Γp ← params.foldrM (fun A Γ => cons A Γ) 0
  let mut parts : List (Fragment.CtorSpec × Nat × FL × LE × LE × LE × LE) := []
  for c in S.ctors do
    let (s, u, h1, h1') ← sortOf 0 (← ofFE (S.ctorType c))
    let r ← toR 0 s (← mk (.sort u)) h1'
    let ctx ← (S.fieldCtx c.fields).mapM ofFE
    let h3 ← telesTy S SE Γp ctx c.fields 0
    let h2 ← ctxTy (mkApp2 (mkConst ``boundB) SE (toExpr c)) (boundB S c) "fails the field bound" Γp ctx 0
    parts := (c, s, u, h1, r, h2, h3) :: parts
  for c in S.ctors do store c.name (S.ctorInfo c)
  let E2 ← E
  let mut hcs := mkApp2 (rule ``CtorsTy.nil) E1 SE
  let mut done : List Fragment.CtorSpec := []
  for (c, s, u, h1, r, h2, h3) in parts do
    hcs := mkAppN (rule ``CtorsTy.cons) #[E1, SE, toExpr c, toExpr done, ← L s, ← lv u, h1, r, h2, h3, hcs]
    done := c :: done
  let vs := recVals Ns.setting S
  let hrec ← recTy S SE vs
  let pf ← applyRefl ``blockOk #[Ns.W, E0, E1, E2, SE, strsE used, ← L T, toExpr vs,
    none, none, none, reflTrue, hst, hfr, hT, hcs, reflTrue, none, hrec]
  store S.recName S.recInfo
  let t1 ← IO.monoMsNow
  let aux1 := (← get).auxMs
  let type := Lean.Expr.forallE `o (mkConst ``Fragment.LevelOracle) (mkApp2 (towerRule ``FiniteTower.IndOk) E0 SE) .default
  addThm (thmName "ok" k) type pf
  let t3 ← IO.monoMsNow
  addThm (thmName "acc" k) (mkApp2 (rule ``DeclOk) E0 dE)
    (← applyRefl ``DeclOk.ind #[Ns.W, E0, dE, SE, none, mkConst (thmName "ok" k)])
  let t4 ← IO.monoMsNow
  return { name := S.name, isThm := false, produceMs := t1 - t0 - (aux1 - aux0), auxMs := aux1 - aux0,
           kernelMs := t3 - t1, linkMs := t4 - t3 }

/-- Assemble the list backwards, with a named tail and environment at each step. -/
def assemble (dEs : Array LE) (pos : Array Nat) : M Unit := do
  let dT := mkConst ``Checker.Translate.FDecl
  let n := dEs.size
  let lT := mkApp (mkConst ``List [0]) dT
  addDef (thmName "tl" n) lT (mkApp (mkConst ``List.nil [0]) dT)
  addThm (thmName "listOk" n) (mkApp2 (rule ``ListOk) (V pos[n]!) (mkConst (thmName "tl" n))) (mkApp (rule ``ListOk.nil) (V pos[n]!))
  for j in [0:n] do
    let i := n - 1 - j
    let t := mkConst (thmName "tl" (i + 1))
    let a := V pos[i]!; let b := V pos[i + 1]!
    addDef (thmName "tl" i) lT (mkApp3 (mkConst ``List.cons [0]) dT dEs[i]! t)
    let me := mkConst (thmName "tl" i)
    addThm (thmName "listOk" i) (mkApp2 (rule ``ListOk) a me)
      (mkApp7 (rule ``ListOk.cons) a b dEs[i]! t (mkConst (thmName "acc" pos[i]!)) (mkConst (thmName "env" i))
        (mkConst (thmName "listOk" (i + 1))))

end FiniteTowerAcceptance.Producer
