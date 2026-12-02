/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the small checker.
-/
import Std.Data.HashMap
import Fragment.Syntax
import Checker.Export
import Checker.Read
import Checker.Level

/-!
# Fragment-shaped declarations, with projections rewritten

The fragment's terms have no projection former, so each projection
`s.i` out of a structure-like type `I` (one constructor, no indices) is
rewritten as

  `I.rec.{l, us} params (fun _ : I us params => Fᵢ) (fun f₀ … fₙ₋₁ => fᵢ) s`

where `Fᵢ` is the type of field `i` (which must not depend on the
earlier fields) and `l` its sort's level. When `I`'s recursor eliminates
only into `Prop` it has no `l`, and the rewrite is `I.rec.{us} …`, built
only for a field that is a proposition at every level: for any other
field that term would be ill-typed even where Lean's projection rule
accepts the projection (a structure at `Sort u`, which may or may not be
a proposition), so the pass stops there instead (`ProjProblem.propData`).
Building all this needs the type of `s`, so this pass carries a small
type inference and head reduction (beta, delta, zeta, iota on the file's
own recursor rules).

**The core checks the rewritten declarations.** What the rewrite
produces is the input the checker, con-leche and nanoda then check; a
wrong `params` or `Fᵢ` that makes the result ill-typed is rejected where the core establishes the mismatch, and can be declined where a comparison is inconclusive.
Applying that verdict to the original file also relies on the rewrite
preserving each projection's meaning: a well-typed rewrite that meant
something else would not be caught by checking it. When the pass cannot
build a projection, `parse` and `translate` decline; `check` hands the
kinds of failure Lean's projection rule may reject to the trusted core
(`Check.judgeProj`), which rejects only what it finds invalid itself.
The pass has a work budget (term nodes built or visited) and, apart
from it, a depth bound on every recursion (`depthBound`): a term deeper
than that is declined, never a stack overflow. The rewrite of a node is
remembered per context (`TS.memo`), so a shared node is rewritten once.

Each rewritten node is added to the expression table (hash-consed), so
the result can be written back out as a stream (`Emit.lean`) holding
exactly the terms the checker reads.
-/

namespace Checker.Translate

open Fragment
open Checker.Export

/-! ## The fragment-shaped declarations -/

structure FConst where
  name : Name
  lparams : List Name
  type : Expr

structure FRule where
  ctor : Name
  nfields : Nat
  rhs : Expr

structure FIndType where
  c : FConst
  numParams : Nat
  numIndices : Nat
  ctors : List Name

structure FCtor where
  c : FConst
  /-- The type record that lists the constructor (`""` when none does). -/
  induct : Name
  numParams : Nat
  numFields : Nat
  /-- The record's own `cidx` and `induct` claims, where it makes them. -/
  cidx : Option Nat := none
  claimedInduct : Option Name := none

structure FRec where
  c : FConst
  numParams : Nat
  numMotives : Nat
  numMinors : Nat
  numIndices : Nat
  k : Bool
  rules : List FRule

inductive FDecl where
  | defn (c : FConst) (value : Expr)
  | thm (c : FConst) (value : Expr)
  | induct (types : List FIndType) (ctors : List FCtor) (recs : List FRec)

/-! ## The environment the inference reads -/

inductive CKind where
  | defn (value : Expr)
  | opaqueC
  | ctor (numParams numFields : Nat)
  | recr (r : FRec)
  | induct (numParams numIndices : Nat) (ctors : List Name) (recOpt : Option FRec)

structure CInfo where
  lparams : List Name
  type : Expr
  kind : CKind

abbrev Env := Std.HashMap Name CInfo

structure LocalDecl where
  type : Expr
  value : Option Expr

/-- The deepest any recursion of this pass goes: the rewrite's walk of
a term (`trans`), the building of table nodes, and the inference that
types one projection's structure, each on its own counter. -/
def depthBound : Nat := 3000

def depthMsg : String := "translation depth bound reached: a term is deeper than the rewrite's bound"

/-- The rewrite's work runs on a budget: the state is the number of
term nodes it may still build or visit. Running out is a decline. -/
abbrev E := StateT Nat (Except String)

def tick : E Unit := do
  let n ← get
  if n == 0 then throw "translation work budget exhausted"
  set (n - 1)

/-! The term operations, counted. They compute what the fragment's
`Expr.liftN`, `Expr.inst` and `Expr.instL` compute (`Syntax.lean`); a
lift by zero returns its argument without walking it. The first `Nat`
of each is the depth left. -/

def liftGo (n : Nat) : Nat → Expr → Nat → E Expr
  | 0, _, _ => throw depthMsg
  | _ + 1, .bvar i, k => do tick; pure (.bvar (if i < k then i else i + n))
  | _ + 1, .sort u, _ => do tick; pure (.sort u)
  | _ + 1, .const c ls, _ => do tick; pure (.const c ls)
  | d + 1, .app f a, k => do tick; pure (.app (← liftGo n d f k) (← liftGo n d a k))
  | d + 1, .lam A b, k => do tick; pure (.lam (← liftGo n d A k) (← liftGo n d b (k + 1)))
  | d + 1, .pi A B, k => do tick; pure (.pi (← liftGo n d A k) (← liftGo n d B (k + 1)))
  | d + 1, .letE T v b, k => do
    tick; pure (.letE (← liftGo n d T k) (← liftGo n d v k) (← liftGo n d b (k + 1)))

def liftC (d n : Nat) (e : Expr) (k : Nat := 0) : E Expr :=
  if n == 0 then pure e else liftGo n d e k

def instGo (a : Expr) : Nat → Expr → Nat → E Expr
  | 0, _, _ => throw depthMsg
  | d + 1, .bvar i, k => do
    tick
    if i < k then pure (.bvar i) else if i == k then liftC d k a else pure (.bvar (i - 1))
  | _ + 1, .sort u, _ => do tick; pure (.sort u)
  | _ + 1, .const c ls, _ => do tick; pure (.const c ls)
  | d + 1, .app f b, k => do tick; pure (.app (← instGo a d f k) (← instGo a d b k))
  | d + 1, .lam A b, k => do tick; pure (.lam (← instGo a d A k) (← instGo a d b (k + 1)))
  | d + 1, .pi A B, k => do tick; pure (.pi (← instGo a d A k) (← instGo a d B (k + 1)))
  | d + 1, .letE T v b, k => do
    tick; pure (.letE (← instGo a d T k) (← instGo a d v k) (← instGo a d b (k + 1)))

def instC (d : Nat) (e a : Expr) : E Expr := instGo a d e 0

def instLC (ps : List Name) (ls : List Level) : Nat → Expr → E Expr
  | 0, _ => throw depthMsg
  | _ + 1, .bvar i => do tick; pure (.bvar i)
  | _ + 1, .sort u => do tick; pure (.sort (u.subst ps ls))
  | _ + 1, .const c us => do tick; pure (.const c (us.map (Level.subst ps ls)))
  | d + 1, .app f a => do tick; pure (.app (← instLC ps ls d f) (← instLC ps ls d a))
  | d + 1, .lam A b => do tick; pure (.lam (← instLC ps ls d A) (← instLC ps ls d b))
  | d + 1, .pi A B => do tick; pure (.pi (← instLC ps ls d A) (← instLC ps ls d B))
  | d + 1, .letE T v b => do
    tick; pure (.letE (← instLC ps ls d T) (← instLC ps ls d v) (← instLC ps ls d b))

def spineAux : Expr → List Expr → Expr × List Expr
  | .app f a, acc => spineAux f (a :: acc)
  | e, acc => (e, acc)

def spine (e : Expr) : Expr × List Expr := spineAux e []

/-- Head reduction: beta, zeta (a `let` and a `let`-bound variable),
delta (definitions; theorems are never unfolded) and iota (a recursor
on a constructor, by the file's rule). The `Nat` bounds the depth. -/
def whnf (env : Env) : Nat → List LocalDecl → Expr → E Expr
  | 0, _, _ => throw depthMsg
  | f + 1, ctx, e => do
    tick
    let (h, args) := spine e
    match h with
    | .lam _ b =>
      match args with
      | a :: rest => whnf env f ctx (Expr.mkAppN (← instC f b a) rest)
      | [] => pure e
    | .letE _ v b => whnf env f ctx (Expr.mkAppN (← instC f b v) args)
    | .bvar i =>
      match ctx[i]? with
      | some ⟨_, some v⟩ => whnf env f ctx (Expr.mkAppN (← liftC f (i + 1) v) args)
      | _ => pure e
    | .const c ls =>
      match env[c]? with
      | some ⟨lps, _, .defn v⟩ => whnf env f ctx (Expr.mkAppN (← instLC lps ls f v) args)
      | some ⟨lps, _, .recr r⟩ =>
        let nPre := r.numParams + r.numMotives + r.numMinors
        let majorIx := nPre + r.numIndices
        match args[majorIx]? with
        | none => pure e
        | some major =>
          let m ← whnf env f ctx major
          let (mh, margs) := spine m
          match mh with
          | .const cn _ =>
            match r.rules.find? (·.ctor == cn), env[cn]? with
            | some rule, some ⟨_, _, .ctor np _⟩ =>
              let fields := margs.drop np
              if fields.length != rule.nfields then pure e
              else
                let rhs := Expr.mkAppN (← instLC lps ls f rule.rhs) (args.take nPre)
                whnf env f ctx (Expr.mkAppN (Expr.mkAppN rhs fields) (args.drop (majorIx + 1)))
            | _, _ => pure e
          | _ => pure e
      | _ => pure e
    | _ => pure e

/-- Type inference, enough to type a projection's structure. -/
def infer (env : Env) : Nat → List LocalDecl → Expr → E Expr
  | 0, _, _ => throw depthMsg
  | f + 1, ctx, e => do
    tick
    match e with
    | .bvar i =>
      match ctx[i]? with
      | some d => liftC f (i + 1) d.type
      | none => throw "loose bound variable"
    | .sort l => pure (.sort (.succ l))
    | .const c ls =>
      match env[c]? with
      | some ci => instLC ci.lparams ls f ci.type
      | none => throw s!"unknown constant {c}"
    | .app fn a =>
      match ← whnf env f ctx (← infer env f ctx fn) with
      | .pi _ B => instC f B a
      | _ => throw "an application whose function's type is not a Π"
    | .lam A b => pure (.pi A (← infer env f (⟨A, none⟩ :: ctx) b))
    | .pi A B =>
      let ta ← whnf env f ctx (← infer env f ctx A)
      let tb ← whnf env f (⟨A, none⟩ :: ctx) (← infer env f (⟨A, none⟩ :: ctx) B)
      match ta, tb with
      | .sort l1, .sort l2 => pure (.sort (.imax l1 l2))
      | _, _ => throw "a Π whose domain or codomain is not a type"
    | .letE T v b => instC f (← infer env f (⟨T, some v⟩ :: ctx) b) v

def instPis : Nat → Expr → List Expr → E (Option Expr)
  | _, e, [] => pure (some e)
  | 0, _, _ :: _ => throw depthMsg
  | d + 1, .pi _ B, a :: as => do instPis d (← instC d B a) as
  | _ + 1, _, _ :: _ => pure none

def piDoms : Nat → Expr → Option (List Expr)
  | 0, _ => some []
  | n + 1, .pi A B => (piDoms n B).map (A :: ·)
  | _ + 1, _ => none

/-- Does `e` (under `d` binders) mention one of the `k` innermost
variables outside it? The first `Nat` is the depth left. -/
def mentionsBelow : Nat → Expr → Nat → Nat → E Bool
  | 0, _, _, _ => throw depthMsg
  | _ + 1, .bvar i, k, d => do tick; pure (d ≤ i && i < d + k)
  | _ + 1, .sort _, _, _ => do tick; pure false
  | _ + 1, .const .., _, _ => do tick; pure false
  | n + 1, .app f a, k, d => do tick; pure ((← mentionsBelow n f k d) || (← mentionsBelow n a k d))
  | n + 1, .lam A b, k, d => do
    tick; pure ((← mentionsBelow n A k d) || (← mentionsBelow n b k (d + 1)))
  | n + 1, .pi A B, k, d => do
    tick; pure ((← mentionsBelow n A k d) || (← mentionsBelow n B k (d + 1)))
  | n + 1, .letE T v b, k, d => do
    tick
    pure ((← mentionsBelow n T k d) || (← mentionsBelow n v k d) || (← mentionsBelow n b k (d + 1)))

/-- Remove `n` unused innermost variables. -/
def lowerGo (n : Nat) : Nat → Expr → Nat → E Expr
  | 0, _, _ => throw depthMsg
  | _ + 1, .bvar i, d => do tick; pure (.bvar (if i < d then i else i - n))
  | _ + 1, .sort l, _ => do tick; pure (.sort l)
  | _ + 1, .const c ls, _ => do tick; pure (.const c ls)
  | m + 1, .app f a, d => do tick; pure (.app (← lowerGo n m f d) (← lowerGo n m a d))
  | m + 1, .lam A b, d => do tick; pure (.lam (← lowerGo n m A d) (← lowerGo n m b (d + 1)))
  | m + 1, .pi A B, d => do tick; pure (.pi (← lowerGo n m A d) (← lowerGo n m B (d + 1)))
  | m + 1, .letE T v b, d => do
    tick; pure (.letE (← lowerGo n m T d) (← lowerGo n m v d) (← lowerGo n m b (d + 1)))

/-- Why a projection could not be rewritten. All but `unsupported` are
kinds Lean's projection rule may reject, as this pass's (untrusted)
typing sees it; `check` hands those to the trusted core
(`Check.judgeProj`), which decides for itself. `propData` is a field
that may be data out of a structure whose recursor eliminates only into
`Prop`: the rewrite would be ill-typed whether or not Lean's rule
accepts the projection (it rejects it only when the structure is a
proof). `unsupported` is a limit of the rewrite. -/
inductive ProjProblem where
  | notInductive (what : String)
  | wrongName (named found : Name)
  | notStructure (msg : String)
  | outOfRange (idx : Nat) (I : Name)
  | propData (msg : String)
  | unsupported (msg : String)

def ProjProblem.msg : ProjProblem → String
  | .notInductive what => what
  | .wrongName tn I => s!"the projection names {tn}; the structure's type is {I}"
  | .notStructure m => m
  | .outOfRange idx I => s!"projection {idx} out of range for {I}"
  | .propData m => m
  | .unsupported m => m

def ProjProblem.judgeable : ProjProblem → Bool
  | .unsupported _ => false
  | _ => true

/-- The field the rewrite takes for projection `idx` of `nfields`: `idx`
itself, or with `swap` (a test-only mutation, `run`'s `swapField`) the
next one round, so that a two-field structure gives the other field. -/
def fieldTaken (swap : Bool) (idx nfields : Nat) : Nat :=
  if swap && nfields ≥ 2 then (if idx + 1 < nfields then idx + 1 else 0) else idx

/-- Lean's projection guard (`infer_proj`), as this pass's untrusted
typing sees it: is there a field before field `idx` that a later
field's domain mentions and whose own sort is not shown to be `Prop`?
Out of a proof, Lean's projection rule rejects such a projection, while
the recursor application this pass builds would be well-typed; so the
projection goes to the trusted core (`Check.projGuard`), which decides.
`doms` are the field domains, outermost first, each under the fields
before it. -/
def guardHit (env : Env) (d : Nat) (ctx : List LocalDecl) (doms : List Expr) (idx : Nat) : E Bool := do
  let mut fctx := ctx
  for i in [0:idx] do
    let some A := doms[i]? | return true
    let mut used := false
    for j in [i + 1:doms.length] do
      let some B := doms[j]? | return true
      if ← mentionsBelow d B 1 (j - 1 - i) then used := true
    if used then
      match ← whnf env d fctx (← infer env d fctx A) with
      | .sort l => unless Checker.Level.eq l .zero do return true
      | _ => return true
    fctx := ⟨A, none⟩ :: fctx
  return false

/-- The pieces of the recursor application that replaces `s.idx`:
the recursor constant, the parameters, the motive and the minor; or why
there are none. `d` is the depth the inference may use. -/
def projPieces (env : Env) (d : Nat) (ctx : List LocalDecl) (tn : Name) (idx : Nat)
    (s : Expr) (swap : Bool := false) : E (Except ProjProblem (Expr × List Expr × Expr × Expr)) := do
  let sty ← whnf env d ctx (← infer env d ctx s)
  let (h, args) := spine sty
  let .const I ls := h | return .error (.notInductive "the structure's type is not an inductive type")
  unless I == tn do return .error (.wrongName tn I)
  let some ⟨tlps, _, .induct np ni ctors recOpt⟩ := env[I]? |
    return .error (.notInductive s!"{I} is not an inductive type")
  unless ni == 0 && args.length == np do return .error (.notStructure s!"{I} is not structure-like")
  let [cn] := ctors | return .error (.notStructure s!"{I} does not have exactly one constructor")
  let some r := recOpt | return .error (.unsupported s!"{I} has no recursor")
  let some ⟨clps, cty, .ctor _ nfields⟩ := env[cn]? |
    return .error (.unsupported s!"{cn} is not a constructor")
  unless idx < nfields do return .error (.outOfRange idx I)
  let fidx := fieldTaken swap idx nfields
  let large := r.c.lparams.length == tlps.length + 1 && r.c.lparams.drop 1 == tlps
  unless large || r.c.lparams == tlps do
    return .error (.unsupported s!"{I}'s recursor has level parameters the rewrite does not recognise")
  let some tele ← instPis d (← instLC clps ls d cty) args |
    return .error (.unsupported s!"{cn}'s type has too few binders")
  let some doms := piDoms nfields tele | return .error (.unsupported s!"{cn}'s type has too few fields")
  let some fi := doms[fidx]? | return .error (.unsupported "field out of range")
  if fidx > 0 && (← mentionsBelow d fi fidx 0) then
    return .error (.unsupported s!"field {fidx} of {I} depends on an earlier field")
  let fi' ← if fidx == 0 then pure fi else lowerGo fidx d fi 0
  let fieldSort ← match ← whnf env d ctx (← infer env d ctx fi') with
    | .sort l => pure l
    | _ => throw "a field type that is not a type"
  unless large || Checker.Level.eq fieldSort .zero do
    return .error (.propData s!"field {fidx} of {I} may not be a proposition, and {I} eliminates only into Prop")
  let structSort ← match ← whnf env d ctx (← infer env d ctx sty) with
    | .sort l => pure l
    | _ => throw "a structure type that is not a type"
  -- three-valued: when the level procedure cannot say whether the
  -- structure is a proof (past its split cap), the guard cannot be
  -- skipped, so the projection is not rewritten (a decline)
  match Checker.Level.eqD structSort .zero with
  | some true =>
    if ← guardHit env d ctx doms idx then
      return .error (.propData s!"a field before field {idx} of {I}, which a later field depends on, may be data, and the structure is a proof (Lean's infer_proj guard)")
  | some false => pure ()
  | none =>
    return .error (.unsupported s!"levels: whether {I}'s sort is Prop needs a comparison with more split parameters than the level procedure's cap, so Lean's projection guard (infer_proj) cannot be checked")
  let recLevels := if large then fieldSort :: ls else ls
  let motive := Expr.lam sty (← liftC d 1 fi')
  let minor := doms.foldr (fun A b => Expr.lam A b) (.bvar (nfields - 1 - fidx))
  pure (.ok (.const r.c.name recLevels, args, motive, minor))


/-! ## The pass -/

structure RC where
  names : Array String
  nameId : Std.HashMap String Nat
  levelF : Array Level
  orig : Array ExprEnt
  proj : Array Bool
  exprF : Array (Option Expr)
  depth : Nat
  /-- A test-only mutation: take another field than the projection
  names (`fieldTaken`). -/
  swap : Bool := false

/-- A projection the rewrite could not build, for a kind of problem
Lean's projection rule rejects: what the trusted core needs to judge it
itself (`Check.judgeProj`). `ctx` is the context at the projection, its
types already rewritten. -/
structure ProjFault where
  ctx : List LocalDecl
  struct : Expr
  typeName : Name
  idx : Nat
  reason : String

structure TS where
  exprs : Array ExprEnt
  levels : Array LevelEnt
  exprId : Std.HashMap ExprEnt Nat
  levelId : Std.HashMap LevelEnt Nat
  rewritten : Nat := 0
  budget : Nat
  /-- The declarations rewritten so far. -/
  done : Array FDecl := #[]
  /-- Is the declaration being rewritten an inductive block? -/
  inBlock : Bool := false
  fault : Option ProjFault := none
  /-- The rewrite of a node above a projection, by the node and the id
  of the context it was rewritten under; cleared at each declaration,
  whose constants the environment then gains. A memo is safe here
  because nothing this pass computes is trusted: the core re-checks the
  result. -/
  memo : Std.HashMap (Nat × Nat) (Expr × Nat) := {}
  /-- The next context id; `0` is the empty context. -/
  nextCtx : Nat := 1

/-- The state survives a failure, so a failed run still reports the
declarations before the one that failed and the projection fault. -/
abbrev TM := ExceptT String (StateM TS)

def liftE {α : Type} (x : E α) : TM α := do
  let s ← get
  match x.run s.budget with
  | .ok (a, rest) =>
    set { s with budget := rest }
    pure a
  | .error msg => throw msg

def tickT : TM Unit := liftE tick

/-- A fresh context id, for a context one binder longer. -/
def freshCtx : TM Nat := modifyGet fun s => (s.nextCtx, { s with nextCtx := s.nextCtx + 1 })

def addLevel (e : LevelEnt) : TM Nat := do
  let s ← get
  match s.levelId[e]? with
  | some i => pure i
  | none =>
    let i := s.levels.size
    set { s with levels := s.levels.push e, levelId := s.levelId.insert e i }
    pure i

def addExpr (e : ExprEnt) : TM Nat := do
  let s ← get
  match s.exprId[e]? with
  | some i => pure i
  | none =>
    let i := s.exprs.size
    set { s with exprs := s.exprs.push e, exprId := s.exprId.insert e i }
    pure i

def nameIdOf (rc : RC) (n : Name) : TM Nat :=
  if n == "" then pure 0
  else match rc.nameId[n]? with
    | some i => pure i
    | none => throw s!"name {n} is not in the name table"

def internLevel (rc : RC) : Nat → Level → TM Nat
  | 0, _ => throw depthMsg
  | _ + 1, .zero => pure 0
  | d + 1, .succ l => do addLevel (.succ (← internLevel rc d l))
  | d + 1, .max a b => do addLevel (.max (← internLevel rc d a) (← internLevel rc d b))
  | d + 1, .imax a b => do addLevel (.imax (← internLevel rc d a) (← internLevel rc d b))
  | _ + 1, .param n => do addLevel (.param (← nameIdOf rc n))

/-- A term built by the rewrite, as table nodes (anonymous binders,
default binder kind). -/
def internExpr (rc : RC) : Nat → Expr → TM Nat
  | 0, _ => throw depthMsg
  | _ + 1, .bvar i => do tickT; addExpr (.bvar i)
  | d + 1, .sort l => do tickT; addExpr (.sort (← internLevel rc d l))
  | d + 1, .const c ls => do tickT; addExpr (.const (← nameIdOf rc c) (← ls.mapM (internLevel rc d)))
  | d + 1, .app f a => do tickT; addExpr (.app (← internExpr rc d f) (← internExpr rc d a))
  | d + 1, .lam A b => do
    tickT; addExpr (.lam 0 .default (← internExpr rc d A) (← internExpr rc d b))
  | d + 1, .pi A B => do
    tickT; addExpr (.forallE 0 .default (← internExpr rc d A) (← internExpr rc d B))
  | d + 1, .letE T v b => do
    tickT
    addExpr (.letE 0 false (← internExpr rc d T) (← internExpr rc d v) (← internExpr rc d b))

/-- The term of node `i` under `ctx` (whose id is `cid`), with every
projection below it rewritten, and the node that holds it. Nodes above
no projection are returned as they are. The first `Nat` is the depth
left. -/
def trans (rc : RC) (env : Env) : Nat → Nat → List LocalDecl → Nat → TM (Expr × Nat)
  | 0, _, _, _ => throw depthMsg
  | f + 1, cid, ctx, i => do
    tickT
    if !rc.proj.getD i false then
      match rc.exprF.getD i none with
      | some e => pure (e, i)
      | none => throw s!"expression {i} has no term"
    else
      if let some r := (← get).memo[(i, cid)]? then return r
      let r ← match rc.orig.getD i (.bvar 0) with
        | .app a b => do
          let (fa, ia) ← trans rc env f cid ctx a
          let (fb, ib) ← trans rc env f cid ctx b
          pure (.app fa fb, ← addExpr (.app ia ib))
        | .lam nm bi t b => do
          let (ft, it) ← trans rc env f cid ctx t
          let (fb, ib) ← trans rc env f (← freshCtx) (⟨ft, none⟩ :: ctx) b
          pure (.lam ft fb, ← addExpr (.lam nm bi it ib))
        | .forallE nm bi t b => do
          let (ft, it) ← trans rc env f cid ctx t
          let (fb, ib) ← trans rc env f (← freshCtx) (⟨ft, none⟩ :: ctx) b
          pure (.pi ft fb, ← addExpr (.forallE nm bi it ib))
        | .letE nm nd t v b => do
          let (ft, it) ← trans rc env f cid ctx t
          let (fv, iv) ← trans rc env f cid ctx v
          let (fb, ib) ← trans rc env f (← freshCtx) (⟨ft, some fv⟩ :: ctx) b
          pure (.letE ft fv fb, ← addExpr (.letE nm nd it iv ib))
        | .proj tn idx s => do
          let (fs, is) ← trans rc env f cid ctx s
          let tnName := rc.names.getD tn ""
          let pieces ← liftE (projPieces env rc.depth ctx tnName idx fs rc.swap)
          if let .error p := pieces then
            if p.judgeable then
              modify fun st => { st with fault := some ⟨ctx, fs, tnName, idx, p.msg⟩ }
            throw p.msg
          let .ok (rc0, params, motive, minor) := pieces | throw "internal: no projection pieces"
          let mut node ← internExpr rc rc.depth rc0
          for p in params ++ [motive, minor] do
            node ← addExpr (.app node (← internExpr rc rc.depth p))
          node ← addExpr (.app node is)
          modify fun st => { st with rewritten := st.rewritten + 1 }
          pure (Expr.mkAppN rc0 (params ++ [motive, minor, fs]), node)
        | _ => throw s!"expression {i} cannot be rewritten"
      modify fun st => { st with memo := st.memo.insert (i, cid) r }
      pure r

def transRoot (rc : RC) (env : Env) (i : Nat) : TM (Expr × Nat) :=
  trans rc env rc.depth 0 [] i

def fconst (rc : RC) (env : Env) (cv : CV) : TM (FConst × CV) := do
  let (ty, tid) ← transRoot rc env cv.type
  pure (⟨rc.names.getD cv.name "", cv.levelParams.map (rc.names.getD · ""), ty⟩,
    { cv with type := tid })

def addConst (env : Env) (c : FConst) (k : CKind) : Env :=
  env.insert c.name ⟨c.lparams, c.type, k⟩

/-- One declaration: its fragment form, the record with rewritten
node indices, and the environment with its constants added. -/
def transDecl (rc : RC) (env : Env) : DeclEnt → TM (FDecl × DeclEnt × Env)
  | .defnD cv v h sf al => do
    let (c, cv') ← fconst rc env cv
    let (val, vid) ← transRoot rc env v
    pure (.defn c val, .defnD cv' vid h sf al, addConst env c (.defn val))
  | .thmD cv v al => do
    let (c, cv') ← fconst rc env cv
    let (val, vid) ← transRoot rc env v
    pure (.thm c val, .thmD cv' vid al, addConst env c .opaqueC)
  | .indD b => do
    let mut env' := env
    let mut fts : List FIndType := []
    let mut tys : List IndType := []
    for t in b.types do
      let (c, cv') ← fconst rc env t.cv
      fts := fts ++ [⟨c, t.numParams, t.numIndices, t.ctors.map (rc.names.getD · "")⟩]
      tys := tys ++ [{ t with cv := cv' }]
    let mut fcs : List FCtor := []
    let mut cts : List IndCtor := []
    for ct in b.ctors do
      let (c, cv') ← fconst rc env ct.cv
      let owner := (fts.find? fun t => t.ctors.contains c.name).map (·.c.name)
      fcs := fcs ++ [⟨c, owner.getD "", ct.numParams, ct.numFields, ct.cidx,
        ct.induct.map (rc.names.getD · "")⟩]
      cts := cts ++ [{ ct with cv := cv' }]
    let mut frs : List FRec := []
    let mut rcs : List IndRec := []
    for r in b.recs do
      let (c, cv') ← fconst rc env r.cv
      let mut rules : List FRule := []
      let mut rules' : List RecRule := []
      for ru in r.rules do
        let (rhs, rid) ← transRoot rc env ru.rhs
        rules := rules ++ [⟨rc.names.getD ru.ctor "", ru.nfields, rhs⟩]
        rules' := rules' ++ [{ ru with rhs := rid }]
      frs := frs ++ [⟨c, r.numParams, r.numMotives, r.numMinors, r.numIndices, r.k, rules⟩]
      rcs := rcs ++ [{ r with cv := cv', rules := rules' }]
    for t in fts do
      let recOpt := if fts.length == 1 then frs.head? else none
      env' := addConst env' t.c (.induct t.numParams t.numIndices t.ctors recOpt)
    for ct in fcs do
      env' := addConst env' ct.c (.ctor ct.numParams ct.numFields)
    for r in frs do
      env' := addConst env' r.c (.recr r)
    pure (.induct fts fcs frs, .indD { b with types := tys, ctors := cts, recs := rcs }, env')
  | _ => throw "a declaration kind outside the fragment reached the rewrite"

structure Result where
  decls : Array FDecl
  records : Array DeclEnt
  exprs : Array ExprEnt
  levels : Array LevelEnt
  rewritten : Nat

/-- Each value's first index. -/
def firstIndex {α : Type} [BEq α] [Hashable α] (xs : Array α) : Std.HashMap α Nat := Id.run do
  let mut m : Std.HashMap α Nat := {}
  let mut i := 0
  for x in xs do
    unless m.contains x do m := m.insert x i
    i := i + 1
  return m

/-- A failed run: the message, the projection fault when the failure was
one the trusted core can judge (never inside an inductive block, whose
own constants are not yet stored when its terms are rewritten), and the
declarations before the one that failed. -/
structure Failure where
  msg : String
  fault : Option ProjFault
  done : Array FDecl

/-- The whole file. The front door has already passed it. `swapField`
is a test-only mutation (`fieldTaken`): every projection is rewritten to
take another field than it names, so a test can see a wrong rewrite
rejected. -/
def run (f : File) (names : Array String) (depth : Nat := depthBound) (budget : Nat := 10000000)
    (swapField : Bool := false) : Except Failure Result :=
  let nameId := firstIndex names
  let levelF := Read.levelTerms names f.levels
  let proj := Read.hasProj f.exprs
  let exprF := Read.exprTerms names levelF f.exprs proj
  let rc : RC := ⟨names, nameId, levelF, f.exprs, proj, exprF, depth, swapField⟩
  let exprId := firstIndex f.exprs
  let levelId := firstIndex f.levels
  let s0 : TS := { exprs := f.exprs, levels := f.levels, exprId, levelId, budget }
  let go : TM (Array FDecl × Array DeclEnt) := do
    let mut env : Env := {}
    let mut ds : Array FDecl := #[]
    let mut rs : Array DeclEnt := #[]
    for (d, _) in f.decls do
      let isBlock := match d with
        | .indD _ => true
        | _ => false
      modify fun st => { st with done := ds, inBlock := isBlock, memo := {} }
      let (fd, r, env') ← transDecl rc env d
      env := env'
      ds := ds.push fd
      rs := rs.push r
    pure (ds, rs)
  match Id.run (go.run.run s0) with
  | (.ok (ds, rs), s) => .ok ⟨ds, rs, s.exprs, s.levels, s.rewritten⟩
  | (.error msg, s) => .error ⟨msg, if s.inBlock then none else s.fault, s.done⟩

end Checker.Translate
