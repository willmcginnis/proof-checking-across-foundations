/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance.

UNTRUSTED. This file writes proof terms; Lean's kernel checks each of them when it is added. Nothing
here is part of what a theorem says: a mistake (or a lie, see `Cfg`) can make a proof fail to check, never
a false theorem. The statements proved are checked against hand-written ones in the subject files.
-/
import KernelAcceptance.RulesK
import KernelAcceptance.RulesInd
import Checker.Translate
import ProvedCore.InductSpec
import Lean

/-!
# The producer

It imitates proved-core's algorithm (`ProvedCore/Typing.lean`) on hash-consed terms (an id per distinct
term), with a memo table per function, and returns a proof term beside each answer. Proof terms are
closed and share subproofs by pointer.
-/

set_option autoImplicit false

namespace KernelAcceptance.Producer

open Lean Elab Command Meta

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
  -- contexts; 0 is the empty one, 1 stands for any context (a proof made in it is abstracted over it)
  ctxs : Array (Nat × Nat × LE) := #[(0, 0, mkApp (mkConst ``List.nil [0]) (mkConst ``Fragment.Expr)), (0, 0, .fvar ⟨`KernelAcceptance.Γ⟩)]
  ctxIds : Std.HashMap (Nat × Nat) Nat := {}
  -- theorems proved once, by their statement
  aux : Std.HashMap LE LE := {}
  auxMs : Nat := 0
  auxN : Nat := 0
  -- memos that do not mention the environment
  mCl : Std.HashMap (Nat × Nat) LE := {}
  mLP : Std.HashMap (List String × Nat) LE := {}
  mLift : Std.HashMap (Nat × Nat × Nat) (Nat × LE) := {}
  mInst : Std.HashMap (Nat × Nat × Nat) (Nat × LE) := {}
  mInstL : Std.HashMap (List String × List FL × Nat) (Nat × LE) := {}
  -- the environment
  consts : Std.HashMap String CI := {}
  size : Nat := 0
  mask : Nat := 0
  base : Nat := 0
  modulus : Nat := 0
  -- memos of one declaration
  mExt : Std.HashMap Nat LE := {}
  mLook : Std.HashMap String LE := {}
  mCore : Std.HashMap Nat (Nat × Option LE) := {}
  mDelta : Std.HashMap Nat (Option (Nat × LE)) := {}
  mWhnf : Std.HashMap Nat (Nat × Option LE) := {}
  mAt : Std.HashMap (Nat × Nat) (Nat × LE) := {}
  mJ : Std.HashMap (Nat × Nat) (Nat × LE) := {}
  mQ : Std.HashMap (Nat × Nat × Nat × Bool) (Option LE) := {}
  mStep : Std.HashMap (Nat × Nat) (Option (Nat × LE)) := {}
  mTy : Std.HashMap (Nat × Nat) Nat := {}
  mPrf : Std.HashMap (Nat × Nat) Bool := {}
  mCPrf : Std.HashMap String (Option Bool) := {}
  iotaMissed : Std.HashMap String Nat := {}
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
  | .sort _ => return "Sort"
  | .const c _ => return c
  | .app f a => return s!"({← pp f d} {← pp a (d - 1)})"
  | .lam A b => return s!"(λ {← pp A (d - 1)}. {← pp b (d - 1)})"
  | .pi A b => return s!"(Π {← pp A (d - 1)}. {← pp b (d - 1)})"
  | .letE _ v b => return s!"(let {← pp v (d - 1)}; {← pp b (d - 1)})"

/-! ## Adding theorems -/

/-- The namespace a subject's theorems are stored in. -/
class Ns where
  ns : Lean.Name

variable [Ns]

def thmName (s : String) (k : Nat) : Lean.Name := .str Ns.ns s!"{s}{k}"
def addThm (n : Lean.Name) (type value : LE) : CoreM Unit :=
  addDecl (.thmDecl { name := n, levelParams := [], type, value })
def addDef (n : Lean.Name) (type value : LE) : CoreM Unit :=
  addDecl (.defnDecl { name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe })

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
    if r < k then return mkApp5 (mkConst ``Cl.mono) (nat r) (nat k) (← L e) reflTrue (← cl r e)
    else match ← nd e with
      | .bvar i => pure (mkApp (mkConst ``Cl.bvar) (nat i))
      | .sort u => return mkApp (mkConst ``Cl.sort) (← lv u)
      | .const c ls => return mkApp2 (mkConst ``Cl.const) (str c) (← lvs ls)
      | .app f a => return mkApp5 (mkConst ``Cl.app) (nat k) (← L f) (← L a) (← cl k f) (← cl k a)
      | .lam f a => return mkApp5 (mkConst ``Cl.lam) (nat k) (← L f) (← L a) (← cl k f) (← cl (k + 1) a)
      | .pi f a => return mkApp5 (mkConst ``Cl.pi) (nat k) (← L f) (← L a) (← cl k f) (← cl (k + 1) a)
      | .letE t v b =>
        return mkApp7 (mkConst ``Cl.letE) (nat k) (← L t) (← L v) (← L b) (← cl k t) (← cl k v) (← cl (k + 1) b) : M LE)
  modify fun s => { s with mCl := s.mCl.insert (k, e) p }
  return p

partial def lp (ps : List String) (e : Nat) : M LE := do
  if let some p := (← get).mLP[(ps, e)]? then return p
  let pe := strsE ps
  let p ← (do match ← nd e with
    | .bvar i => pure (mkApp2 (mkConst ``LP.bvar) pe (nat i))
    | .sort u => do
      unless Fragment.Level.paramsIn ps u do throwError "a level parameter that is not declared"
      let h ← byEval (isTrue' (mkApp2 (mkConst ``Fragment.Level.paramsIn) pe (← lv u))) reflTrue
      return mkApp3 (mkConst ``LP.sort) pe (← lv u) h
    | .const c [] => pure (mkApp2 (mkConst ``LP.const0) pe (str c))
    | .const c ls => do
      unless ls.all (Fragment.Level.paramsIn ps ·) do throwError "a level parameter that is not declared"
      let ll ← lvs ls
      let ty := isTrue' (mkApp3 (mkConst ``List.all [0]) (mkConst ``Fragment.Level) ll
        (mkApp (mkConst ``Fragment.Level.paramsIn) pe))
      return mkApp4 (mkConst ``LP.const) pe (str c) ll (← byEval ty reflTrue)
    | .app f a => return mkApp5 (mkConst ``LP.app) pe (← L f) (← L a) (← lp ps f) (← lp ps a)
    | .lam f a => return mkApp5 (mkConst ``LP.lam) pe (← L f) (← L a) (← lp ps f) (← lp ps a)
    | .pi f a => return mkApp5 (mkConst ``LP.pi) pe (← L f) (← L a) (← lp ps f) (← lp ps a)
    | .letE t v b =>
      return mkApp7 (mkConst ``LP.letE) pe (← L t) (← L v) (← L b) (← lp ps t) (← lp ps v) (← lp ps b) : M LE)
  modify fun s => { s with mLP := s.mLP.insert (ps, e) p }
  return p

partial def lift (n e k : Nat) : M (Nat × LE) := do
  if let some p := (← get).mLift[(n, e, k)]? then return p
  let r ← (do
    if (← lo e) ≤ k then return (e, mkApp4 (mkConst ``LiftEq.closed) (nat n) (← L e) (nat k) (← cl k e))
    else if n == 0 then return (e, mkApp2 (mkConst ``LiftEq.zero) (← L e) (nat k))
    else match ← nd e with
      | .bvar i =>
        let j := i + n
        return (← mk (.bvar j), mkApp6 (mkConst ``LiftEq.bvar) (nat n) (nat i) (nat k) (nat j) reflTrue
          (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (nat j)))
      | .app f a => go2 ``LiftEq.app .app f a k k
      | .lam f a => go2 ``LiftEq.lam .lam f a k (k + 1)
      | .pi f a => go2 ``LiftEq.pi .pi f a k (k + 1)
      | .letE t v b => do
        let (t', ht) ← lift n t k
        let (v', hv) ← lift n v k
        let (b', hb) ← lift n b (k + 1)
        return (← mk (.letE t' v' b'), mkAppN (mkConst ``LiftEq.letE)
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
    if (← lo e) ≤ k then return (e, mkApp4 (mkConst ``InstEq.closed) (← L e) (← L a) (nat k) (← cl k e))
    else match ← nd e with
      | .bvar i =>
        if i == k then
          let (a', h) ← lift k a 0
          return (a', mkApp4 (mkConst ``InstEq.hit) (← L a) (nat k) (← L a') h)
        else return (← mk (.bvar (i - 1)), mkApp4 (mkConst ``InstEq.above) (nat (i - 1)) (← L a) (nat k) reflTrue)
      | .app f b => go2 ``InstEq.app .app f b k
      | .lam f b => go2 ``InstEq.lam .lam f b (k + 1)
      | .pi f b => go2 ``InstEq.pi .pi f b (k + 1)
      | .letE t v b => do
        let (t', ht) ← inst t a k
        let (v', hv) ← inst v a k
        let (b', hb) ← inst b a (k + 1)
        return (← mk (.letE t' v' b'), mkAppN (mkConst ``InstEq.letE)
          #[← L t, ← L v, ← L b, ← L a, nat k, ← L t', ← L v', ← L b', ht, hv, hb])
      | _ => throwError "inst" : M (Nat × LE))
  modify fun s => { s with mInst := s.mInst.insert (e, a, k) r }
  return r
where
  go2 (lem : Lean.Name) (c : Nat → Nat → Node) (f b k' : Nat) : M (Nat × LE) := do
    let (f', hf) ← inst f a k
    let (b', hb) ← inst b a k'
    -- a lying producer uses the λ lemma for an application
    let lem := if (← get).cfg.lieInst && lem == ``InstEq.app then ``InstEq.lam else lem
    return (← mk (c f' b'), mkAppN (mkConst lem) #[← L f, ← L b, ← L a, nat k, ← L f', ← L b', hf, hb])

def levelTy : LE := mkConst ``Fragment.Level

partial def instL (ps : List String) (ls : List FL) (e : Nat) : M (Nat × LE) := do
  if let some p := (← get).mInstL[(ps, ls, e)]? then return p
  let pe := strsE ps
  let le ← lvs ls
  let r ← (do
    if !(← get).hasP[e]! then return (e, mkApp4 (mkConst ``InstLEq.same) pe le (← L e) (← lp [] e))
    else match ← nd e with
      | .sort u => do
        let v := Fragment.Level.subst ps ls u
        let ty := mkApp3 (mkConst ``Eq [1]) levelTy (mkApp3 (mkConst ``Fragment.Level.subst) pe le (← lv u)) (← lv v)
        let h ← byEval ty (mkApp2 (mkConst ``Eq.refl [1]) levelTy (← lv v))
        return (← mk (.sort v), mkApp5 (mkConst ``InstLEq.sort) pe le (← lv u) (← lv v) h)
      | .const c us => do
        let vs := us.map (Fragment.Level.subst ps ls)
        let lty := mkApp (mkConst ``List [0]) levelTy
        let ty := mkApp3 (mkConst ``Eq [1]) lty (mkApp4 (mkConst ``List.map [0, 0]) levelTy levelTy
          (mkApp2 (mkConst ``Fragment.Level.subst) pe le) (← lvs us)) (← lvs vs)
        let h ← byEval ty (mkApp2 (mkConst ``Eq.refl [1]) lty (← lvs vs))
        return (← mk (.const c vs), mkApp6 (mkConst ``InstLEq.const) pe le (str c) (← lvs us) (← lvs vs) h)
      | .app f a => go2 ``InstLEq.app .app f a pe le
      | .lam f a => go2 ``InstLEq.lam .lam f a pe le
      | .pi f a => go2 ``InstLEq.pi .pi f a pe le
      | .letE t v b => do
        let (t', ht) ← instL ps ls t
        let (v', hv) ← instL ps ls v
        let (b', hb) ← instL ps ls b
        return (← mk (.letE t' v' b'), mkAppN (mkConst ``InstLEq.letE)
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
    else pure (mkApp5 (mkConst ``Ext.trans) (V a) (V b) (V k) h (← extTo b))
  modify fun s => { s with mExt := s.mExt.insert a p }
  return p

def look (c : CI) : M LE := do
  if let some p := (← get).mLook[c.name]? then return p
  let h := mkConst (thmName "look" c.pos)
  let k := (← get).size
  let p ← if c.pos + 1 == k then pure h
    else pure (mkApp6 (mkConst ``Look.ext) (V (c.pos + 1)) (V k) (str c.name) c.ci (← extTo (c.pos + 1)) h)
  modify fun s => { s with mLook := s.mLook.insert c.name p }
  return p

def lenRefl (n : Nat) : LE := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (nat n)

/-! ## Head reduction (`C`, in every context) -/

def ctrans (a b c : Nat) (p q : Option LE) : M (Option LE) := do
  match p, q with
  | none, q => return q
  | p, none => return p
  | some p, some q => return some (mkApp6 (mkConst ``C.trans) (← E) (← L a) (← L b) (← L c) p q)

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

def constOf (c : String) : M CI := do
  match (← get).consts[c]? with
  | some i => return i
  | none => throwError "unknown constant {c}"

/-- The definition at the head: its position. -/
def deltaHead (e : Nat) : M (Option (Nat × String)) := do
  match ← nd (← headOf e) with
  | .const c ls =>
    match (← get).consts[c]? with
    | some ci => return if ci.value.isSome && ls.length == ci.ps.length then some (ci.pos, c) else none
    | none => return none
  | _ => return none

/-- One δ step at the head. -/
partial def delta (e : Nat) : M (Option (Nat × LE)) := do
  if let some p := (← get).mDelta[e]? then return p
  let r ← match ← nd e with
    | .const c ls => do
      let some ci := (← get).consts[c]? | throwError "unknown constant {c}"
      match ci.value with
      | none =>
        if let .recursor .. := ci.kind then
          modify fun s => { s with iotaMissed := s.iotaMissed.insertIfNew c ci.pos }
        pure none
      | some v =>
        if ls.length != ci.ps.length then pure none
        else
          let hd := mkConst (thmName "dfeq" ci.pos)
          if ls.isEmpty then
            pure (some (v, mkApp7 (mkConst ``C.delta0) (← E) (str c) ci.ci (← L ci.type) (← L v) (← look ci) hd))
          else
            let (r, h) ← instL ci.ps ls v
            pure (some (r, mkAppN (mkConst ``C.delta) #[← E, str c, ← lvs ls, ci.ci, strsE ci.ps, ← L ci.type, ← L v,
              ← L r, ← look ci, hd, lenRefl ls.length, h]))
    | .app f a => do
      match ← delta f with
      | none => pure none
      | some (f', p) => pure (some (← mk (.app f' a), mkApp5 (mkConst ``C.appFn) (← E) (← L f) (← L f') (← L a) p))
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
  | none => return mkApp3 (mkConst ``R.refl) (← E) (← G Γ) (← L a)
  | some (.c p) => return mkApp5 (mkConst ``C.toR) (← E) (← G Γ) (← L a) (← L b) p
  | some (.r p) => return p

def rtrans (Γ a b c : Nat) (p q : Option RP) : M (Option RP) := do
  match p, q with
  | none, q => return q
  | p, none => return p
  | some (.c p), some (.c q) => return (← ctrans a b c (some p) (some q)).map .c
  | p, q => return some (.r (mkApp7 (mkConst ``R.trans) (← E) (← G Γ) (← L a) (← L b) (← L c) (← toR Γ a b p) (← toR Γ b c q)))

def overdue : M Unit := do
  let d := (← get).deadline
  if d != 0 then if (← IO.monoMsNow) > d then throwError "out of time"

/-! ## Inference and definitional equality -/

partial def at' (Γ i : Nat) : M (Nat × LE) := do
  if let some p := (← get).mAt[(Γ, i)]? then return p
  if Γ ≤ 1 then throwError "a bound variable with no binder"
  let (B, Δ, _) := (← get).ctxs[Γ]!
  let r ← (do match i with
    | 0 => return (B, mkApp2 (mkConst ``At.zero) (← G Δ) (← L B))
    | i + 1 => do
      let (A, p) ← at' Δ i
      return (A, mkApp5 (mkConst ``At.succ) (← G Δ) (← L B) (nat i) (← L A) p) : M (Nat × LE))
  modify fun s => { s with mAt := s.mAt.insert (Γ, i) r }
  return r

def levelEq (u v : FL) : M (Option LE) := do
  if ProvedCore.Level.eqC u v then
    return some (← byEval (isTrue' (mkApp2 (mkConst ``ProvedCore.Level.eq) (← lv u) (← lv v))) reflTrue)
  else return none

mutual

partial def whnfCore (e : Nat) : M (Nat × Option LE) := do
  if let some p := (← get).mCore[e]? then return p
  overdue
  let r ← match ← nd e with
    | .app f a => do
      let (f', pf) ← whnfCore f
      match ← nd f' with
      | .lam A b => do
        let (r, h) ← inst b a 0
        let p ← match pf with
          | none => pure (mkApp6 (mkConst ``C.beta0) (← E) (← L A) (← L b) (← L a) (← L r) h)
          | some pf => pure (mkAppN (mkConst ``C.beta) #[← E, ← L f, ← L A, ← L b, ← L a, ← L r, pf, h])
        let (r', q) ← whnfCore r
        pure (r', ← ctrans e r r' (some p) q)
      | _ => do
        let (e', p) ← match pf with
          | none => pure (e, none)
          | some pf => pure (← mk (.app f' a), some (mkApp5 (mkConst ``C.appFn) (← E) (← L f) (← L f') (← L a) pf))
        match ← iota none e' with
        | none => pure (e', p)
        | some (r, q) =>
          let (r', q') ← whnfCore r
          pure (r', ← ctrans e r r' (← ctrans e e' r p (some q)) q')
    | .letE t v b => do
      let (r, h) ← inst b v 0
      let p := mkApp6 (mkConst ``C.zeta) (← E) (← L t) (← L v) (← L b) (← L r) h
      let (r', q) ← whnfCore r
      pure (r', ← ctrans e r r' (some p) q)
    | _ => pure (e, none)
  modify fun s => { s with mCore := s.mCore.insert e r }
  return r

partial def whnf (e : Nat) : M (Nat × Option LE) := do
  if let some p := (← get).mWhnf[e]? then return p
  let (e1, p1) ← whnfCore e
  let r ← match ← delta e1 with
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
  let some ci := (← get).consts[c]? | return none
  let .recursor nP nMot nMin nI rules := ci.kind | return none
  let n ← spineLen e
  let total := nP + nMot + nMin + nI + 1
  if n < total then return none
  if let some p := (← get).mStep[(Γ, e)]? then return p
  let r ← (do
    if n > total then
      let .app f a ← nd e | return none
      let some (f', p) ← stepG Γ f | return none
      return some (← mk (.app f' a), mkApp6 (mkConst ``R.appFn) (← E) (← G Γ) (← L f) (← L f') (← L a) p)
    if let some r ← (try iota (some Γ) e catch _ => pure none) then return some r
    match rules.findIdx? (·.k) with
    | none => return none
    | some ri => (try kStep Γ e c us ci ri catch _ => pure none) : M (Option (Nat × LE)))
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
  let hq ← if (← get).cfg.lieK then pure (mkApp3 (mkConst ``Q.refl) (← E) (← G Γ) (← L tF))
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
  let hrl := mkApp4 (mkConst ``iotaRule) rulesE (nat ri) rlE
    (reflE (mkApp (mkConst ``Option [0]) (mkConst ``Fragment.RecRule))
      (mkApp2 (mkConst ``Option.some [0]) (mkConst ``Fragment.RecRule) rlE))
  return some (r, mkAppN (mkConst ``R.iotaK) #[← E, ← G Γ, str c, ← lvs us, strsE ci.ps, ← L ci.type, nat nP, nat nMot,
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
  let some ci := (← get).consts[c]? | return none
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
  let miss : M (Option (Nat × LE)) := do
    modify fun s => { s with iotaMissed := s.iotaMissed.insertIfNew c ci.pos }
    return none
  let .const cj usj ← nd (← headOf major) | miss
  let some ri := rules.findIdx? (fun r => r.ctor == cj && r.inst.isNone) | miss
  let rl := rules[ri]!
  let cij ← constOf cj
  let margs ← argsOf major
  if margs.length != nP + rl.nfields || usj.length != cij.ps.length then return ← miss
  let mpars := margs.take nP
  let fields := margs.drop nP
  let el (xs : List Nat) : M LE := return listE (mkConst ``Fragment.Expr) (← xs.mapM L)
  let E ← E
  let (Tc', hTc) ← instL ci.ps us ci.type
  let (slot, hslot) ← piRes Tc' (pars ++ mm ++ idx)
  let .pi dM bM ← nd slot | miss
  let usd := us.drop (us.length - usj.length)
  unless ProvedCore.Level.eqListC usj usd do return ← miss
  let some hpar ← listEq g mpars pars | miss
  let (Tj', hTj) ← instL cij.ps usj cij.type
  let (res, hres) ← piRes Tj' margs
  let .const I lsI ← nd (← headOf res) | miss
  let rargs ← argsOf res
  let some hidx ← listEq g (rargs.drop nP) idx | miss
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
  let hrl := mkApp4 (mkConst ``iotaRule) rulesE (nat ri) rlE
    (reflE (mkApp (mkConst ``Option [0]) (mkConst ``Fragment.RecRule))
      (mkApp2 (mkConst ``Option.some [0]) (mkConst ``Fragment.RecRule) rlE))
  let Eg ← match g with
    | none => pure #[E]
    | some Γ => pure #[E, ← G Γ]
  let hcRes := mkAppN (mkConst (if g.isSome then ``iotaResG else ``iotaRes)) (Eg ++ #[← L Tj', ← el margs, nat nP, ← el idx, ← L res, str I, ← lvs lsI,
    ← el (rargs.take nP), ← el (rargs.drop nP), hres, reflE nExpr (← L res), lenRefl nP, hidx])
  let hred ← match hmaj, g with
    | none, none => pure (mkApp2 (mkConst ``C.refl) E (← L maj))
    | some (.c h), none => pure h
    | some (.r _), none => throwError "iota: a step in one context"
    | h, some Γ => toR Γ maj major h
  let optInst := mkApp (mkConst ``Option.none [0]) instTy
  let common := Eg ++ #[str c, ← lvs us, strsE ci.ps, ← L ci.type, nat nP, nat nMot, nat nMin, nat nI, rulesE,
    ← el pars, ← el mm, ← el idx, ← L maj, str cj, ← lvs usj, strsE cij.ps, ← L cij.type, cij.kindE, ← el mpars, ← el fields,
    rlE, ← L Tc', ← L dM, ← L bM, ← L Tj']
  let pre := mkAppN (mkConst (if g.isSome then ``IotaPreG.mk else ``IotaPre.mk)) (common ++ #[← look ci, lenRefl us.length, lenRefl nP, lenRefl (nMot + nMin),
    lenRefl nI, hpis, hred, hrl, reflE (mkConst ``String) (str cj), reflE (mkApp (mkConst ``Option [0]) instTy) optInst,
    ← look cij, lenRefl usj.length, lenRefl nP, lenRefl rl.nfields, hpisj, hTc, hslot, hlev, hpar, hTj, hcRes])
  let (rhs', hrhs) ← instL ci.ps us rhs
  let mut r := rhs'
  for a in pars ++ mm ++ fields do r ← mk (.app r a)
  let tail := #[← L rhs', ← L e, ← L r, hrhs, reflE nExpr (← L e), reflE nExpr (← L r)]
  -- the strict case: the major's domain is a stored family that is never a proposition
  if let .const I₀ ls₀ ← nd (← headOf dM) then
    if let some c₀ := (← get).consts[I₀]? then
      if let .induct nP₀ nI₀ cs₀ S₀ := c₀.kind then
        let dargs ← argsOf dM
        if ls₀.length == c₀.ps.length && dargs.length == nP₀ + nI₀
            && ProvedCore.Level.leC (.succ .zero) (S₀.sort.subst c₀.ps ls₀) then
          let spec := mkConst (thmName "spec" c₀.pos)
          let u := mkApp3 (mkConst ``Fragment.Level.subst) (strsE c₀.ps) (← lvs ls₀)
            (mkApp (mkConst ``Fragment.IndBase.sort) (mkApp (mkConst ``Fragment.IndSpec.toIndBase) spec))
          let hle ← byEval (isTrue' (mkApp2 (mkConst ``ProvedCore.Level.le) (← lv (.succ .zero)) u)) reflTrue
          let hp₀ ← pis (← L c₀.type) (natE nP₀ nI₀)
          return some (r, mkAppN (mkConst (if g.isSome then ``R.iotaStrict else ``C.iotaStrict)) (common ++ #[pre, str I₀, ← lvs ls₀, ← el dargs, strsE c₀.ps,
            ← L c₀.type, nat nP₀, nat nI₀, strsE cs₀, spec, reflE nExpr (← L dM), ← look c₀, lenRefl ls₀.length,
            lenRefl (nP₀ + nI₀), hp₀, hle] ++ tail))
  -- otherwise the constructor's arguments are certified
  match g with
  | some Γ => return some (r, mkAppN (mkConst ``R.iotaSlot) (common ++ #[pre, ← tele Γ Tj' margs] ++ tail))
  | none => pure ()
  let some t ← (try some <$> tele 1 Tj' margs catch _ => pure none) | miss
  return some (r, mkAppN (mkConst ``C.iotaSlot) (common ++ #[pre, ← anyCtx t] ++ tail))

/-- `∀ Γ, …` from a proof made in the context 1. -/
partial def anyCtx (p : LE) : M LE := do
  return .lam `Γ (mkApp (mkConst ``List [0]) (mkConst ``Fragment.Expr)) (p.abstract #[← G 1]) .default

partial def piRes (T : Nat) : List Nat → M (Nat × LE)
  | [] => return (T, mkApp (mkConst ``PiRes.nil) (← L T))
  | a :: as => do
    let .pi A B ← nd T | throwError "piResidual: the telescope is too short"
    let (B', h) ← inst B a 0
    let (r, h') ← piRes B' as
    return (r, mkAppN (mkConst ``PiRes.cons) #[← L A, ← L B, ← L a, ← L B', listE (mkConst ``Fragment.Expr) (← as.mapM L),
      ← L r, h, h'])

/-- `QL E as bs`, or in one context `QLG E Γ as bs`. -/
partial def listEq (g : Option Nat) (as bs : List Nat) : M (Option LE) := do
  let el (xs : List Nat) : M LE := return listE (mkConst ``Fragment.Expr) (← xs.mapM L)
  if as == bs then
    match g with
    | none => return some (mkApp2 (mkConst ``QL.same) (← E) (← el as))
    | some Γ => return some (mkApp3 (mkConst ``QLG.same) (← E) (← G Γ) (← el as))
  match as, bs with
  | a :: as, b :: bs =>
    let some h ← (try defEq (g.getD 1) a b g.isNone catch _ => pure none) | return none
    let some hs ← listEq g as bs | return none
    match g with
    | none => return some (mkApp7 (mkConst ``QL.cons) (← E) (← L a) (← L b) (← el as) (← el bs) (← anyCtx h) hs)
    | some Γ => return some (mkApp8 (mkConst ``QLG.cons) (← E) (← G Γ) (← L a) (← L b) (← el as) (← el bs) h hs)
  | _, _ => return none

/-- `Tele E Γ T as`. -/
partial def tele (Γ T : Nat) : List Nat → M LE
  | [] => return mkApp3 (mkConst ``Tele.nil) (← E) (← G Γ) (← L T)
  | a :: as => do
    let .pi A B ← nd T | throwError "a constructor's telescope is too short"
    let (ta, ha) ← infer Γ a
    let some hd ← defEq Γ ta A true | throwError "a constructor's argument does not fit"
    let (B', h) ← inst B a 0
    let hs ← tele Γ B' as
    return mkAppN (mkConst ``Tele.cons) #[← E, ← G Γ, ← L A, ← L B, ← L a, ← L ta, ← L B',
      listE (mkConst ``Fragment.Expr) (← as.mapM L), ha, hd, h, hs]


partial def infer (Γ e : Nat) : M (Nat × LE) := do
  if let some p := (← get).mJ[(Γ, e)]? then return p
  overdue
  let r ← (do match ← nd e with
    | .bvar i => do
      let (A, p) ← at' Γ i
      let (T, h) ← lift (i + 1) A 0
      return (T, mkApp7 (mkConst ``J.bvar) (← E) (← G Γ) (nat i) (← L A) (← L T) p h)
    | .sort u => return (← mk (.sort (.succ u)), mkApp3 (mkConst ``J.sort) (← E) (← G Γ) (← lv u))
    | .const c ls => do
      let ci ← constOf c
      if ls.length != ci.ps.length then throwError "{c}: the wrong number of levels"
      if ls.isEmpty then
        return (ci.type, mkApp7 (mkConst ``J.const0) (← E) (← G Γ) (str c) ci.ci (← L ci.type) (← look ci)
          (mkConst (thmName "ty0" ci.pos)))
      else
        let (T, h) ← instL ci.ps ls ci.type
        return (T, mkAppN (mkConst ``J.const) #[← E, ← G Γ, str c, ← lvs ls, ci.ci, strsE ci.ps, ← L ci.type,
          mkConst (thmName "kind" ci.pos), ← L T, ← look ci, mkConst (thmName "cieq" ci.pos), lenRefl ls.length, h])
    | .app f a => do
      let (tf, hf) ← infer Γ f
      let (p, hr) ← whnfG Γ tf
      let .pi A B ← nd p | throwError "a function type is expected: {← pp e} : {← pp tf}, that is {← pp p}"
      let (ta, ha) ← infer Γ a
      let (T, h) ← inst B a 0
      let hd ← if ta == A then pure none
        else if (← get).cfg.lieArg then pure (some (mkApp3 (mkConst ``Q.refl) (← E) (← G Γ) (← L ta)))
        else match ← defEq Γ ta A false with
          | some h => pure (some h)
          | none => throwError "an argument's type is not the domain, in {← pp e}: {← pp ta} against {← pp A}"
      match hr, hd with
      | none, none => return (T, mkAppN (mkConst ``J.app0) #[← E, ← G Γ, ← L f, ← L a, ← L A, ← L B, ← L T, hf, ha, h])
      | none, some hd =>
        return (T, mkAppN (mkConst ``J.app1) #[← E, ← G Γ, ← L f, ← L a, ← L A, ← L B, ← L ta, ← L T, hf, ha, hd, h])
      | hr, hd => do
        let hd ← match hd with
          | some h => pure h
          | none => pure (mkApp3 (mkConst ``Q.refl) (← E) (← G Γ) (← L ta))
        return (T, mkAppN (mkConst ``J.app) #[← E, ← G Γ, ← L f, ← L a, ← L tf, ← L A, ← L B, ← L ta, ← L T, hf,
          ← toR Γ tf p hr, ha, hd, h])
    | .lam A b => do
      let (s, u, hA, hs) ← sortOf Γ A
      let Δ ← cons A Γ
      let (bt, hb) ← infer Δ b
      let T ← mk (.pi A bt)
      match hs with
      | none => return (T, mkAppN (mkConst ``J.lam0) #[← E, ← G Γ, ← L A, ← L b, ← lv u, ← L bt, hA, hb])
      | some hs => do
        let r ← mk (.sort u)
        return (T, mkAppN (mkConst ``J.lam) #[← E, ← G Γ, ← L A, ← L b, ← L s, ← lv u, ← L bt, hA,
          ← toR Γ s r (some hs), hb])
    | .pi A b => do
      let (s, u, hA, hs) ← sortOf Γ A
      let Δ ← cons A Γ
      let (t, v, hB, ht) ← sortOf Δ b
      let T ← mk (.sort (.imax u v))
      if hs.isNone && ht.isNone then
        return (T, mkAppN (mkConst ``J.pi0) #[← E, ← G Γ, ← L A, ← L b, ← lv u, ← lv v, hA, hB])
      else
        return (T, mkAppN (mkConst ``J.pi) #[← E, ← G Γ, ← L A, ← L b, ← L s, ← L t, ← lv u, ← lv v, hA,
          ← toR Γ s (← mk (.sort u)) hs, hB, ← toR Δ t (← mk (.sort v)) ht])
    | .letE t v b => do
      let (s, u, hT, hs) ← sortOf Γ t
      let (tv, hv) ← infer Γ v
      let some hd ← defEq Γ tv t false | throwError "a let value's type is not its annotation"
      let (b', hb) ← inst b v 0
      let (B, hB) ← infer Γ b'
      return (B, mkAppN (mkConst ``J.letE) #[← E, ← G Γ, ← L t, ← L v, ← L b, ← L s, ← lv u, ← L tv, ← L b', ← L B,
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
    | .sort u => mk (.sort (.succ u))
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
      mk (.sort (.imax u v))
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
  let some ci := (← get).consts[c]? | return none
  let r ← (do match ← nd (← headOf (← codom ci.type)) with
    | .sort _ => return some false
    | .const D ls => do
      let some di := (← get).consts[D]? | return none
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
    try
      let T ← tyQ Γ e
      let u ← sortQ Γ T
      return ProvedCore.Level.eqC u .zero
    catch _ => return false

/-- What earlier comparisons say about `a ≡ b`: also the other way round, and a full comparison that failed
answers for a speculative one. -/
partial def known (Γ a b : Nat) (spec : Bool) : M (Option (Option LE)) := do
  let m := (← get).mQ
  if let some r := m[(Γ, a, b, spec)]? then return some r
  match m[(Γ, b, a, spec)]? with
  | some (some h) => return some (some (mkApp5 (mkConst ``Q.symm) (← E) (← G Γ) (← L b) (← L a) h))
  | some none => return some none
  | none =>
    if spec then
      if let some none := m[(Γ, a, b, false)]? then return some none
      if let some none := m[(Γ, b, a, false)]? then return some none
    return none

/-- A proof of `a ≡ b`, or none. An error met on the way (a term with no type in the context at hand) is no proof
either, and is remembered like one; only running out of time goes through. -/
partial def defEq (Γ a b : Nat) (spec : Bool) : M (Option LE) := do
  if a == b then return some (mkApp3 (mkConst ``Q.refl) (← E) (← G Γ) (← L a))
  if let some r ← known Γ a b spec then return r
  overdue
  let r ← (try cmpHeads Γ a b spec catch _ => do overdue; pure none)
  modify fun s =>
    let m := s.mQ.insert (Γ, a, b, spec) r
    { s with mQ := if r.isSome then m.insert (Γ, a, b, !spec) r else m }
  return r

partial def cmpHeads (Γ a b : Nat) (spec : Bool) : M (Option LE) := do
  -- two proofs, seen from the head alone: before any reduction
  if (← get).cfg.early then
    if let .const c _ ← nd (← headOf a) then
      if (← constPrf c) == some true then
        if let some h ← (try irrel Γ a b catch _ => pure none) then return some h
  let (a', ha) ← whnfCoreG Γ a
  let (b', hb) ← whnfCoreG Γ b
  if a' == b' then
    match ha, hb with
    | some (.c ha), none => return some (mkApp5 (mkConst ``Q.cL0) (← E) (← G Γ) (← L a) (← L b) ha)
    | none, some (.c hb) => return some (mkApp5 (mkConst ``Q.cR0) (← E) (← G Γ) (← L a) (← L b) hb)
    | some (.c ha), some (.c hb) => return some (mkApp7 (mkConst ``Q.cL) (← E) (← G Γ) (← L a) (← L a') (← L b) ha
        (mkApp5 (mkConst ``Q.cR0) (← E) (← G Γ) (← L a') (← L b) hb))
    | ha, hb => return some (← redBoth Γ a a' b b' ha hb (mkApp3 (mkConst ``Q.refl) (← E) (← G Γ) (← L a')))
  let h ← (do
    if (← get).cfg.early then
      if ← isProof Γ a' then
        if let some h ← (try irrel Γ a' b' catch _ => pure none) then return some h
        if spec then return none
    defEqCore Γ a' b' spec : M (Option LE))
  match h with
  | none => return none
  | some h => return some (← redBoth Γ a a' b b' ha hb h)

partial def redBoth (Γ a a' b b' : Nat) (ha hb : Option RP) (h : LE) : M LE := do
  let h ← match hb with
    | none => pure h
    | some (.c hb) => pure (mkApp7 (mkConst ``Q.cR) (← E) (← G Γ) (← L a') (← L b) (← L b') hb h)
    | some (.r hb) => pure (mkApp7 (mkConst ``Q.redR) (← E) (← G Γ) (← L a') (← L b) (← L b') hb h)
  match ha with
  | none => return h
  | some (.c ha) => return mkApp7 (mkConst ``Q.cL) (← E) (← G Γ) (← L a) (← L a') (← L b) ha h
  | some (.r ha) => return mkApp7 (mkConst ``Q.redL) (← E) (← G Γ) (← L a) (← L a') (← L b) ha h

partial def defEqCore (Γ a b : Nat) (spec : Bool) : M (Option LE) := do
  match ← nd a, ← nd b with
  | .sort u, .sort v =>
    match ← levelEq u v with
    | some h => return some (mkApp5 (mkConst ``Q.sort) (← E) (← G Γ) (← lv u) (← lv v) h)
    | none => return none
  | .pi A B, .pi A' B' =>
    let some hA ← defEq Γ A A' spec | return none
    let some hB ← defEq (← cons A' Γ) B B' spec | return none
    return some (mkAppN (mkConst ``Q.pi) #[← E, ← G Γ, ← L A, ← L B, ← L A', ← L B', hA, hB])
  | .lam .., .lam .. =>
    match ← lams Γ a b spec with
    | some h => return some (mkApp5 (mkConst ``Q.lam) (← E) (← G Γ) (← L a) (← L b) h)
    | none => if spec then return none else irrel Γ a b
  | _, _ => lazyDelta Γ a b spec

/-- `LOk Γ a b`. -/
partial def lams (Γ a b : Nat) (spec : Bool) : M (Option LE) := do
  if a == b then return some (mkApp3 (mkConst ``LOk.refl) (← E) (← G Γ) (← L a))
  match ← nd a, ← nd b with
  | .lam A c, .lam A' c' =>
    let some hA ← defEq Γ A A' spec | return none
    let some hb ← lams (← cons A' Γ) c c' spec | return none
    return some (mkAppN (mkConst ``LOk.outer) #[← E, ← G Γ, ← L A, ← L c, ← L A', ← L c', hA, hb])
  | _, _ =>
    let some h ← defEq Γ a b spec | return none
    let (t, ha) ← infer Γ a
    let (t', hb) ← infer Γ b
    let some ht ← defEq Γ t t' spec | return none
    return some (mkAppN (mkConst ``LOk.typed) #[← E, ← G Γ, ← L a, ← L b, ← L t, ← L t', h, ha, hb, ht])

partial def lazyDelta (Γ a b : Nat) (spec : Bool) : M (Option LE) := do
  let left : M (Option LE) := do
    let some (a', h) ← delta a | return none
    let some q ← defEq Γ a' b spec | return none
    return some (mkApp7 (mkConst ``Q.cL) (← E) (← G Γ) (← L a) (← L a') (← L b) h q)
  let right : M (Option LE) := do
    let some (b', h) ← delta b | return none
    let some q ← defEq Γ a b' spec | return none
    return some (mkApp7 (mkConst ``Q.cR) (← E) (← G Γ) (← L a) (← L b) (← L b') h q)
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
  if a == b then return some (mkApp3 (mkConst ``Q.refl) (← E) (← G Γ) (← L a))
  match ← nd a, ← nd b with
  | .app f x, .app g y =>
    if f == g then
      let some h ← defEq Γ x y spec | return none
      return some (mkApp6 (mkConst ``Q.appA) (← E) (← G Γ) (← L f) (← L x) (← L y) h)
    let some hf ← spineEq Γ f g spec | return none
    if x == y then return some (mkApp6 (mkConst ``Q.appF) (← E) (← G Γ) (← L f) (← L g) (← L x) hf)
    let some h ← defEq Γ x y spec | return none
    return some (mkAppN (mkConst ``Q.app) #[← E, ← G Γ, ← L f, ← L x, ← L g, ← L y, hf, h])
  | .const c us, .const c' vs =>
    if c == c' && ProvedCore.Level.eqListC us vs then
      let h ← byEval (isTrue' (mkApp2 (mkConst ``ProvedCore.Level.eqList) (← lvs us) (← lvs vs))) reflTrue
      return some (mkApp6 (mkConst ``Q.const) (← E) (← G Γ) (str c) (← lvs us) (← lvs vs) h)
    else return none
  | _, _ => return none

partial def structural (Γ a b : Nat) (spec : Bool) : M (Option LE) := do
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
  return some (mkAppN (mkConst ``Q.irrel) #[← E, ← G Γ, ← L a, ← L ta, ← L sa, ← lv u, ← L b, ← L tb, ← L sb, ← lv v,
    h1, h2, ← toR Γ sa (← mk (.sort u)) h3, h4, h5, h6, ← toR Γ sb (← mk (.sort v)) h7, h8])

end

/-! ## Storing constants -/

def envTy : LE := mkConst ``Fragment.Env
def ciTy : LE := mkConst ``Fragment.ConstInfo

def startEnv (b p : Nat) : M Unit := do
  addDef (thmName "V" 0) envTy (mkConst ``Fragment.Env.empty)
  addThm (thmName "cov" 0) (mkApp4 (mkConst ``Cov) (nat b) (nat p) (V 0) (nat 0)) (mkApp2 (mkConst ``Cov.empty) (nat b) (nat p))
  modify fun s => { s with base := b, modulus := p }

/-- Store a constant: its record `ci k`, the environment `V (k+1)`, and the facts the rules read. -/
def store (name : String) (ps : List String) (type : FE) (kind : Fragment.ConstKind) : M Unit := do
  let s ← get
  if s.consts.contains name then throwError "{name} is declared twice"
  let k := s.size
  let T ← ofFE type
  let v ← match kind with
    | .defn v => pure (some (← ofFE v))
    | _ => pure none
  let kindE ← match v with
    | some v => pure (mkApp (mkConst ``Fragment.ConstKind.defn) (← L v))
    | none => match kind with
      | .recursor a b c d rs =>
        pure (mkApp5 (mkConst ``Fragment.ConstKind.recursor) (nat a) (nat b) (nat c) (nat d)
          (listE (mkConst ``Fragment.RecRule) (← rs.mapM ruleE)))
      | .ctor i a b => pure (mkApp3 (mkConst ``Fragment.ConstKind.ctor) (str i) (nat a) (nat b))
      | .induct a b cs S => do
        addDef (thmName "spec" k) (mkConst ``Fragment.IndSpec) (toExpr S)
        pure (mkApp4 (mkConst ``Fragment.ConstKind.induct) (nat a) (nat b) (strsE cs) (mkConst (thmName "spec" k)))
      | .assumed => pure (mkConst ``Fragment.ConstKind.assumed)
      | .defn _ => throwError "unreachable"
  let lit := mkApp3 (mkConst ``Fragment.ConstInfo.mk) (strsE ps) (← L T) kindE
  let ci := mkConst (thmName "ci" k)
  addDef (thmName "ci" k) ciTy lit
  if ps.isEmpty then
    addThm (thmName "ty0" k) (mkApp2 (mkConst ``Ty0) ci (← L T)) (mkApp4 (mkConst ``Exists.intro [1])
      (mkConst ``Fragment.ConstKind)
      (.lam `k (mkConst ``Fragment.ConstKind) (eqE ciTy ci (mkApp3 (mkConst ``Fragment.ConstInfo.mk) (strsE ps) (← L T)
        (.bvar 0))) .default)
      kindE (reflE ciTy ci))
  else
    addDef (thmName "kind" k) (mkConst ``Fragment.ConstKind) kindE
    addThm (thmName "cieq" k) (eqE ciTy ci (mkApp3 (mkConst ``Fragment.ConstInfo.mk) (strsE ps) (← L T)
      (mkConst (thmName "kind" k)))) (reflE ciTy ci)
  if v.isSome then addThm (thmName "dfeq" k) (eqE ciTy ci lit) (reflE ciTy ci)
  -- the environment
  let nm := str name
  addDef (thmName "V" (k + 1)) envTy (mkApp3 (mkConst ``Fragment.Env.add) (V k) nm ci)
  addThm (thmName "look" k) (mkApp3 (mkConst ``Look) (V (k + 1)) nm ci) (mkApp3 (mkConst ``Look.new) (V k) nm ci)
  let n := nkey s.base s.modulus name
  let b := nat s.base; let p := nat s.modulus
  let chars := toExpr name.toList
  addThm (thmName "key" k) (eqE (mkConst ``Nat) (mkApp3 (mkConst ``nkey) b p nm) (nat n))
    (mkApp7 (mkConst ``nkey_eq) b p nm chars (nat n) (reflE (mkConst ``String) nm) (lenRefl n))
  let key := mkConst (thmName "key" k)
  let cov := mkConst (thmName "cov" k)
  if s.mask.testBit n then throwError "two names with the same number: {name}"
  let falseE := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``false)
  addThm (thmName "fresh" k) (mkApp2 (mkConst ``Fresh) (V k) nm)
    (mkAppN (mkConst ``Cov.fresh) #[b, p, V k, nat s.mask, nm, nat n, cov, key, falseE])
  let m' := s.mask ||| (1 <<< n)
  addThm (thmName "cov" (k + 1)) (mkApp4 (mkConst ``Cov) b p (V (k + 1)) (nat m'))
    (mkAppN (mkConst ``Cov.add) #[b, p, V k, nat s.mask, nm, ci, nat n, nat m', cov, key, lenRefl m'])
  addThm (thmName "ext0_" k) (mkApp2 (mkConst ``Ext) (V k) (V (k + 1)))
    (mkApp4 (mkConst ``Ext.step) (V k) nm ci (mkConst (thmName "fresh" k)))
  let e := k + 1
  let mut t := 1
  while e % 2 ^ t == 0 do
    let a := e - 2 ^ t; let m := e - 2 ^ (t - 1)
    addThm (thmName s!"ext{t}_" a) (mkApp2 (mkConst ``Ext) (V a) (V e))
      (mkApp5 (mkConst ``Ext.trans) (V a) (V m) (V e) (mkConst (thmName s!"ext{t-1}_" a)) (mkConst (thmName s!"ext{t-1}_" m)))
    t := t + 1
  modify fun s => { s with
    size := k + 1, mask := m'
    consts := s.consts.insert name { pos := k, name, ps, type := T, kind, value := v, kindE, ci }
    mExt := {}, mLook := {}, mCore := {}, mDelta := {}, mWhnf := {}, mAt := {}, mJ := {}, mQ := {}, mStep := {}, mTy := {}, mPrf := {}, iotaMissed := {} }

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
  | .ok ms => ms.forM fun (n, ci) => store n ci.lparams ci.type ci.kind

/-! ## One declaration's check -/

structure Row where
  name : String
  isThm : Bool
  produceMs : Nat
  kernelMs : Nat
  auxMs : Nat
  objs : Nat
  linkMs : Nat

/-- Build and add `ok k : ∀ o, ThmOk V_k c ci v` (or `DefOk`), for the declaration about to be stored
at position `k`. The value of a theorem is the definition `val k`. -/
def check (d : Checker.Translate.FDecl) (dE : LE) : M (Option Row) := do
  let (c, v, isThm) ← match d with
    | .defn c v => pure (c, v, false)
    | .thm c v => pure (c, v, true)
    | .induct .. => return none
  let k := (← get).size
  let t0 ← IO.monoMsNow
  let aux0 := (← get).auxMs
  let T ← ofFE c.type
  let v ← ofFE v
  let (s, u, hT, hs) ← sortOf 0 T
  let (Tv, hv) ← infer 0 v
  let some hd ← defEq 0 Tv T false | throwError "the value's type is not the declared one"
  let hu ← if isThm then do
      let some h ← levelEq u .zero | throwError "the statement is not a proposition"
      pure #[h]
    else pure #[]
  let hpT ← lp c.lparams T
  let hpv ← lp c.lparams v
  -- freshness of the name, proved here (the constant is stored later)
  let st ← get
  let nm := str c.name
  let b := nat st.base; let p := nat st.modulus
  if st.consts.contains c.name then throwError "{c.name} is declared twice"
  let n := nkey st.base st.modulus c.name
  let hkey := mkApp7 (mkConst ``nkey_eq) b p nm (toExpr c.name.toList) (nat n) (reflE (mkConst ``String) nm) (lenRefl n)
  let hf := mkAppN (mkConst ``Cov.fresh) #[b, p, V k, nat st.mask, nm, nat n, mkConst (thmName "cov" k), hkey,
    mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``false)]
  let r ← mk (.sort u)
  let args := #[← E, nm, strsE c.lparams, ← L T, ← L v, ← L s, ← lv u, ← L Tv, hf, hT, ← toR 0 s r hs, hv, hd, hpT, hpv] ++ hu
  let pf := mkAppN (mkConst (if isThm then ``thmOk else ``defOk)) args
  let vE ← L v
  let envE ← E
  let kindE := if isThm then mkConst ``Fragment.ConstKind.assumed else mkApp (mkConst ``Fragment.ConstKind.defn) vE
  let ci := mkApp3 (mkConst ``Fragment.ConstInfo.mk) (strsE c.lparams) (← L T) kindE
  let val := mkConst (thmName "val" k)
  if isThm then addDef (thmName "val" k) (mkConst ``Fragment.Expr) (← L v)
  let body := if isThm then mkAppN (mkConst ``Fragment.ThmOk) #[.bvar 0, envE, nm, ci, val]
    else mkAppN (mkConst ``Fragment.DefOk) #[.bvar 0, envE, nm, ci]
  let type := Lean.Expr.forallE `o (mkConst ``Fragment.LevelOracle) body .default
  let t1 ← IO.monoMsNow
  let aux1 := (← get).auxMs
  let objs ← pf.numObjs
  let t2 ← IO.monoMsNow
  addThm (thmName "ok" k) type pf
  let t3 ← IO.monoMsNow
  -- the same about the subject's own declaration `dE`
  let declTy := mkConst ``Fragment.Decl
  let x := if isThm then mkApp3 (mkConst ``Fragment.Decl.thm) nm ci val else mkApp2 (mkConst ``Fragment.Decl.defn) nm ci
  let hd := reflE (mkApp (mkConst ``List [0]) declTy) (listE declTy [x])
  let okE := mkConst (thmName "ok" k)
  addThm (thmName "acc" k) (mkApp2 (mkConst ``DeclOk) envE dE)
    (if isThm then mkAppN (mkConst ``DeclOk.thm) #[envE, dE, nm, ci, val, hd, okE]
      else mkAppN (mkConst ``DeclOk.defn) #[envE, dE, nm, ci, hd, okE])
  let t4 ← IO.monoMsNow
  return some { name := c.name, isThm, produceMs := t1 - t0 - (aux1 - aux0), auxMs := aux1 - aux0, kernelMs := t3 - t2, objs, linkMs := t4 - t3 }

/-- Clear the per-declaration memos. -/
def fresh : M Unit := modify fun s => { s with
  mExt := {}, mLook := {}, mCore := {}, mDelta := {}, mWhnf := {}, mAt := {}, mJ := {}, mQ := {}, mStep := {}, mTy := {}, mPrf := {}, iotaMissed := {} }

/-! ## An inductive block -/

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

/-- `Fresh V_size name`, proved from the covering number. -/
def freshHere (name : String) : M LE := do
  let s ← get
  let n := nkey s.base s.modulus name
  let b := nat s.base; let p := nat s.modulus; let nm := str name
  let hkey := mkApp7 (mkConst ``nkey_eq) b p nm (toExpr name.toList) (nat n) (reflE (mkConst ``String) nm) (lenRefl n)
  return mkAppN (mkConst ``Cov.fresh) #[b, p, V s.size, nat s.mask, nm, nat n, mkConst (thmName "cov" s.size), hkey,
    mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``false)]

/-- `CtxTy V_size B tail l i`, for the context `l` over the context `tail`. -/
partial def ctxTy (B : LE) (tail : Nat) (l : List Nat) (i : Nat) : M LE := do
  match l with
  | [] => return mkApp4 (mkConst ``CtxTy.nil) (← E) B (← G tail) (nat i)
  | A :: l =>
    let Γ ← l.foldrM (fun A Γ => cons A Γ) tail
    let (s, v, h, h') ← sortOf Γ A
    let hs ← ctxTy B tail l (i + 1)
    return mkAppN (mkConst ``CtxTy.cons) #[← E, B, ← G tail, ← L A, listE (mkConst ``Fragment.Expr) (← l.mapM L), nat i,
      ← L s, ← lv v, h, ← toR Γ s (← mk (.sort v)) h', reflTrue, hs]

def exprList (l : List Nat) : M LE := return listE (mkConst ``Fragment.Expr) (← l.mapM L)

/-- `TelesTy V_size S ctx fs i`. -/
partial def telesTy (S : LE) (params : Nat) (ctx : List Nat) (fs : List Fragment.Field) (i : Nat) : M LE := do
  let fT := mkConst ``Fragment.Field
  match fs with
  | [] => return mkApp4 (mkConst ``TelesTy.nil) (← E) S (← exprList ctx) (nat i)
  | f :: fs =>
    let h ← telesTy S params ctx fs (i + 1)
    let rest := listE fT (fs.map toExpr)
    match f with
    | .ordinary A => return mkApp7 (mkConst ``TelesTy.ord) (← E) S (← exprList ctx) (toExpr A) rest (nat i) h
    | .reflexive tele es =>
      let tail ← (ctx.drop (i + 1)).foldrM (fun A Γ => cons A Γ) params
      let ht ← ctxTy (mkApp (mkConst ``teleB) S) tail (← tele.mapM ofFE) 0
      return mkAppN (mkConst ``TelesTy.refl) #[← E, S, ← exprList ctx, toExpr tele, toExpr es, rest, nat i, ht, h]
    | .container => throwError "a container field"

/-- Store a block and prove `acc k : DeclOk V_k d`, `k` the former's position; `DeclFaith d` is proved by `faith`. -/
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
  let names := S.name :: S.recName :: S.ctors.map (·.name)
  let mut hfr := mkApp (mkConst ``AllFr.nil) E0
  let mut tl : List String := []
  for n in names.reverse do
    hfr := mkApp5 (mkConst ``AllFr.cons) E0 (str n) (strsE tl) (← freshHere n) hfr
    tl := n :: tl
  let used := ((ProvedCore.Induct.specPieces S).flatMap Fragment.Expr.consts).eraseDups
  let mut hst := mkApp (mkConst ``AllSt.nil) E0
  let mut st : List String := []
  for n in used.reverse do
    let ci ← constOf n
    hst := mkApp6 (mkConst ``AllSt.cons) E0 (str n) ci.ci (strsE st) (← look ci) hst
    st := n :: st
  let (T, hT) ← infer 0 (← ofFE S.indType)
  store S.name S.lparams S.indType S.indInfo.kind
  let E1 ← E
  let params ← S.params.mapM ofFE
  let Γp ← params.foldrM (fun A Γ => cons A Γ) 0
  let mut parts : List (Fragment.CtorSpec × Nat × FL × LE × LE × LE × LE) := []
  for c in S.ctors do
    let (s, u, h1, h1') ← sortOf 0 (← ofFE (S.ctorType c))
    let r ← toR 0 s (← mk (.sort u)) h1'
    let ctx ← (S.fieldCtx c.fields).mapM ofFE
    let h2 ← ctxTy (mkApp2 (mkConst ``boundB) SE (toExpr c)) Γp ctx 0
    let h3 ← telesTy SE Γp ctx c.fields 0
    parts := (c, s, u, h1, r, h2, h3) :: parts
  for c in S.ctors do store c.name S.lparams (S.ctorType c) (S.ctorInfo c).kind
  let E2 ← E
  let mut hcs := mkApp3 (mkConst ``CtorsTy.nil) E1 E2 SE
  let mut done : List Fragment.CtorSpec := []
  for (c, s, u, h1, r, h2, h3) in parts do
    let (T', h4) ← infer 0 (← ofFE (S.ruleType c))
    hcs := mkAppN (mkConst ``CtorsTy.cons) #[E1, E2, SE, toExpr c, toExpr done, ← L s, ← lv u, ← L T', h1, r, h2, h3, h4, hcs]
    done := c :: done
  let (Tr, hrec) ← infer 0 (← ofFE S.recType)
  let pf ← applyRefl ``blockOk #[E0, E1, E2, SE, strsE used, ← L T, ← L Tr, none, none, some reflTrue, hst, hfr, hT, hcs, hrec]
  store S.recName S.recLparams S.recType S.recInfo.kind
  let t1 ← IO.monoMsNow
  let aux1 := (← get).auxMs
  let objs ← pf.numObjs
  let t2 ← IO.monoMsNow
  let type := Lean.Expr.forallE `o (mkConst ``Fragment.LevelOracle) (mkApp3 (mkConst ``Fragment.IndOk) (.bvar 0) E0 SE) .default
  addThm (thmName "ok" k) type pf
  let t3 ← IO.monoMsNow
  addThm (thmName "acc" k) (mkApp2 (mkConst ``DeclOk) E0 dE)
    (← applyRefl ``DeclOk.ind #[E0, dE, SE, none, mkConst (thmName "ok" k)])
  let t4 ← IO.monoMsNow
  return { name := S.name, isThm := false, produceMs := t1 - t0 - (aux1 - aux0), auxMs := aux1 - aux0,
           kernelMs := t3 - t2, objs, linkMs := t4 - t3 }

/-- `faith i : DeclFaith d`, for the declaration constant `dE`; `k` is its first constant's position. -/
def faith (i k : Nat) (d : Checker.Translate.FDecl) (dE : LE) : M Unit := do
  let some dn := dE.constName? | throwError "the subject's declarations are not constants"
  let some (.defnInfo dv) := (← getEnv).find? dn | throwError "{dn} is not a definition"
  let v := dv.value
  let pf ← match d with
    | .defn .. => pure (mkApp2 (mkConst ``DeclFaith.defn) (v.getArg! 0) (v.getArg! 1))
    | .thm .. => pure (mkApp2 (mkConst ``DeclFaith.thm) (v.getArg! 0) (v.getArg! 1))
    | .induct ts cs rs => do
      let .ok S := ProvedCore.specOfE ts cs rs | throwError "no specification"
      let SE := mkConst (thmName "spec" k)
      let tE := (v.getArg! 0).getArg! 1
      let csE := v.getArg! 1
      let rE := (v.getArg! 2).getArg! 1
      let mut elems : List (Checker.Translate.FCtor × LE) := []
      let mut l := csE
      for c in cs do
        elems := (c, l.getArg! 1) :: elems
        l := l.getArg! 2
      let mut hm := mkApp2 (mkConst ``CtorsMatch.nil) SE csE
      let mut done : List Fragment.CtorSpec := []
      for c in S.ctors.reverse do
        let some (_, crE) := elems.find? (·.1.c.name == c.name) | throwError "no record for {c.name}"
        hm ← applyRefl ``CtorsMatch.cons #[SE, csE, toExpr c, toExpr done, crE, none, none, none, hm]
        done := c :: done
      applyRefl ``DeclFaith.ind #[tE, csE, rE, SE, none, none, none, none, none, none, hm, none, none, none, none, none]
  addThm (thmName "faith" i) (mkApp (mkConst ``DeclFaith) dE) pf

/-- `listOk : ListOk V_0 [d…]` and `listFaith`, from the facts of each declaration: `pos i` is the position
of declaration `i`'s first constant (`pos n` the environment's size). -/
def assemble (dEs : Array LE) (pos : Array Nat) : M Unit := do
  let dT := mkConst ``Checker.Translate.FDecl
  let n := dEs.size
  let lT := mkApp (mkConst ``List [0]) dT
  addDef (thmName "tl" n) lT (mkApp (mkConst ``List.nil [0]) dT)
  addThm (thmName "listOk" n) (mkApp2 (mkConst ``ListOk) (V pos[n]!) (mkConst (thmName "tl" n))) (mkApp (mkConst ``ListOk.nil) (V pos[n]!))
  addThm (thmName "listFaith" n) (mkApp (mkConst ``ListFaith) (mkConst (thmName "tl" n))) (mkConst ``ListFaith.nil)
  for j in [0:n] do
    let i := n - 1 - j
    let t := mkConst (thmName "tl" (i + 1))
    let a := V pos[i]!; let b := V pos[i + 1]!
    addDef (thmName "tl" i) lT (mkApp3 (mkConst ``List.cons [0]) dT dEs[i]! t)
    let me := mkConst (thmName "tl" i)
    addThm (thmName "listOk" i) (mkApp2 (mkConst ``ListOk) a me)
      (mkApp7 (mkConst ``ListOk.cons) a b dEs[i]! t (mkConst (thmName "acc" pos[i]!)) (mkConst (thmName "env" i))
        (mkConst (thmName "listOk" (i + 1))))
    addThm (thmName "listFaith" i) (mkApp (mkConst ``ListFaith) me)
      (mkApp4 (mkConst ``ListFaith.cons) dEs[i]! t (mkConst (thmName "faith" i)) (mkConst (thmName "listFaith" (i + 1))))

end KernelAcceptance.Producer
