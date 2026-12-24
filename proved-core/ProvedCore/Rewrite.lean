/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.9.1 (2026-12-23): the rewrite of projections, in place of the small checker 0.3.2's
(vendor/small-checker-65a990d, `Checker/Translate.lean`) and of 0.9.0's `DepProj.lean`. Adapted from the first, which stays there
unchanged; the types of a translated declaration are still that file's.
-/
import Std.Data.HashMap
import Fragment.Syntax
import Checker.Export
import Checker.Translate

/-!
# The rewrite of a projection, on a budget

The fragment's terms have no projection, so the reader writes `s.i`, out of a type `I` with one constructor and no indices, as

  `I.rec.{l, us} params (fun x => Fᵢ) (fun f₀ … fₙ₋₁ h₀ … => fᵢ) s`

where `Fᵢ` is the type of field `i`, every earlier field `fⱼ` in it replaced by the projection `x.j`, itself written so (which is
what Lean's own rule says the type of `s.i` is), and `l` the level of its sort. When `I`'s recursor eliminates only into `Prop` it has no `l`, and
the rewrite is built only for a field that is a proposition at every level. `h₀ …` are the induction hypotheses: `I` may be recursive
(`mk : B → W → W`), and then its recursor's minor premise takes, after the fields, one more argument for each recursive field. (Until 0.9.0 these were left out,
here and in the vendored rewrite, and a valid file was rejected.) They are read off the recursor's own type.

Building this needs the type of `s`, so the pass has a small type inference and head reduction (β, δ, ζ, and ι by the file's
rules).

**Trusted by `check`, and outside every theorem.** (Not trusted by `verifyBytes`, which `verify` calls: it looks at what comes out, asks the shape that `ExportFile.lean` states, the number of binders included, and that such a term is the field is proved.) The core checks the
term that comes out. That a well-typed one means what the projection means is, for `check`, a reading obligation, which nothing checks; and Lean's kernel can tell the two apart, so it may refuse a file accepted here: `s.0` out of a recursive structure and the recursor
written for it are two terms to that kernel, equal only where `s` is a constructor term, and one term here (tools/verify-bytes/structure_files.py, rs-rec-is-proj: a true statement that is accepted here and by none of Lean, nanoda and con-leche). (con-leche and nanoda read the file
themselves: that they accept it says nothing of this rewrite.) When the pass cannot build a projection the file is
declined, but for the kinds of failure Lean's projection rule may reject, which `check` hands to the proved core
(`ProvedCore.Proj.judgeProj`).

**Its cost.** One budget for a file: `rewriteBudget` at the usual work budget, and in proportion to it (`rewriteBudgetFor`, 0.14.3; until then `rewriteBudget`, whatever `--budget` said). A node of a term built or visited is
one unit, so is a node of a level, a level being walked as a tree, and lists gone through (a spine, a context, level parameters, a recursor's rules)
and names hashed are charged by their length. (Until 0.9.0 levels were not charged.) Every
recursion has a depth bound. The rewrite of a node is remembered for the context it stands
in.
-/

namespace ProvedCore.Reader.Rewrite

open Fragment
open Checker.Export
open Checker.Translate (FConst FRule FIndType FCtor FRec FDecl CKind CInfo Env LocalDecl ProjProblem ProjFault Failure)

/-- The deepest any recursion of this pass goes. -/
def depthBound : Nat := 3000

def depthMsg : String := "translation depth bound reached: a term is deeper than the rewrite's bound"

/-- The units of work a file's rewrite may spend at the usual work budget, 20,000,000. -/
def rewriteBudget : Nat := 10000000

/-- (0.14.3) The units of work a file's rewrite may spend when each declaration's check may spend `budget`: half as many. -/
def rewriteBudgetFor (budget : Nat) : Nat := budget / 2

example : rewriteBudgetFor 20000000 = rewriteBudget := rfl

/-- The state is the budget left. Running out is a decline. -/
abbrev E := StateT Nat (Except String)

def charge (n : Nat) : E Unit := do
  let b ← get
  if b < n then throw "translation work budget exhausted (a higher --budget raises it)"
  set (b - n)

def tick : E Unit := charge 1

/-- For a list gone through: a unit for eight items. -/
def chargeList {α : Type} (xs : List α) : E Unit := charge (xs.length / 8)

/-- For a name looked up in a table: a unit for 64 bytes. -/
def chargeName (n : Name) : E Unit := charge (n.utf8ByteSize / 64)

/-! ## Levels -/

/-- `Level.subst ps ls`. -/
def substL (ps : List Name) (ls : List Level) : Nat → Level → E Level
  | 0, _ => throw depthMsg
  | _ + 1, .zero => do tick; pure .zero
  | d + 1, .succ l => do tick; pure (.succ (← substL ps ls d l))
  | d + 1, .max a b => do tick; pure (.max (← substL ps ls d a) (← substL ps ls d b))
  | d + 1, .imax a b => do tick; pure (.imax (← substL ps ls d a) (← substL ps ls d b))
  | _ + 1, .param n => do tick; chargeList ps; pure (Level.subst ps ls (.param n))

/-- Is the level 0 whatever its parameters are? A successor and a parameter are not, a maximum is when both are, and `imax a b`
when `b` is (if some values make `b` positive, they make `imax a b` positive). -/
def isZero : Nat → Level → E Bool
  | 0, _ => throw depthMsg
  | _ + 1, .zero => do tick; pure true
  | _ + 1, .succ _ => do tick; pure false
  | _ + 1, .param _ => do tick; pure false
  | d + 1, .max a b => do tick; if ← isZero d a then isZero d b else pure false
  | d + 1, .imax _ b => do tick; isZero d b

/-! ## Terms

What the fragment's `Expr.liftN`, `Expr.inst` and `Expr.instL` compute, charged. The first `Nat` of each is the depth left. -/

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

def lift (d n : Nat) (e : Expr) (k : Nat := 0) : E Expr :=
  if n == 0 then pure e else liftGo n d e k

def instGo (a : Expr) : Nat → Expr → Nat → E Expr
  | 0, _, _ => throw depthMsg
  | d + 1, .bvar i, k => do
    tick
    if i < k then pure (.bvar i) else if i == k then lift d k a else pure (.bvar (i - 1))
  | _ + 1, .sort u, _ => do tick; pure (.sort u)
  | _ + 1, .const c ls, _ => do tick; pure (.const c ls)
  | d + 1, .app f b, k => do tick; pure (.app (← instGo a d f k) (← instGo a d b k))
  | d + 1, .lam A b, k => do tick; pure (.lam (← instGo a d A k) (← instGo a d b (k + 1)))
  | d + 1, .pi A B, k => do tick; pure (.pi (← instGo a d A k) (← instGo a d B (k + 1)))
  | d + 1, .letE T v b, k => do
    tick; pure (.letE (← instGo a d T k) (← instGo a d v k) (← instGo a d b (k + 1)))

def inst (d : Nat) (e a : Expr) : E Expr := instGo a d e 0

def instLGo (ps : List Name) (ls : List Level) : Nat → Expr → E Expr
  | 0, _ => throw depthMsg
  | _ + 1, .bvar i => do tick; pure (.bvar i)
  | _ + 1, .sort u => do tick; pure (.sort (← substL ps ls depthBound u))
  | _ + 1, .const c us => do tick; pure (.const c (← us.mapM (substL ps ls depthBound)))
  | d + 1, .app f a => do tick; pure (.app (← instLGo ps ls d f) (← instLGo ps ls d a))
  | d + 1, .lam A b => do tick; pure (.lam (← instLGo ps ls d A) (← instLGo ps ls d b))
  | d + 1, .pi A B => do tick; pure (.pi (← instLGo ps ls d A) (← instLGo ps ls d B))
  | d + 1, .letE T v b => do
    tick; pure (.letE (← instLGo ps ls d T) (← instLGo ps ls d v) (← instLGo ps ls d b))

/-- A stored term at the level arguments `ls`; with no parameter it is the term. -/
def instL (ps : List Name) (ls : List Level) (d : Nat) (e : Expr) : E Expr :=
  if ps.isEmpty then pure e else instLGo ps ls d e

def spineAux : Expr → List Expr → Expr × List Expr
  | .app f a, acc => spineAux f (a :: acc)
  | e, acc => (e, acc)

/-- The head of a term and its arguments, charged by their number. -/
def spine (e : Expr) : E (Expr × List Expr) := do
  let r := spineAux e []
  chargeList r.2
  pure r

/-- Head reduction: β, ζ (a `let` and a variable bound by one), δ (definitions, never theorems) and ι (a recursor on a
constructor, by the file's rule). The `Nat` bounds the depth. -/
def whnf (env : Env) : Nat → List LocalDecl → Expr → E Expr
  | 0, _, _ => throw depthMsg
  | f + 1, ctx, e => do
    tick
    let (h, args) ← spine e
    match h with
    | .lam _ b =>
      match args with
      | a :: rest => whnf env f ctx (Expr.mkAppN (← inst f b a) rest)
      | [] => pure e
    | .letE _ v b => whnf env f ctx (Expr.mkAppN (← inst f b v) args)
    | .bvar i =>
      charge (min i ctx.length / 64)
      match ctx[i]? with
      | some ⟨_, some v⟩ => whnf env f ctx (Expr.mkAppN (← lift f (i + 1) v) args)
      | _ => pure e
    | .const c ls =>
      chargeName c
      match env[c]? with
      | some ⟨lps, _, .defn v⟩ => whnf env f ctx (Expr.mkAppN (← instL lps ls f v) args)
      | some ⟨lps, _, .recr r⟩ =>
        let nPre := r.numParams + r.numMotives + r.numMinors
        let majorIx := nPre + r.numIndices
        match args[majorIx]? with
        | none => pure e
        | some major =>
          let m ← whnf env f ctx major
          let (mh, margs) ← spine m
          match mh with
          | .const cn _ =>
            chargeList r.rules
            chargeName cn
            match r.rules.find? (·.ctor == cn), env[cn]? with
            | some rule, some ⟨_, _, .ctor np _⟩ =>
              let fields := margs.drop np
              if fields.length != rule.nfields then pure e
              else
                let rhs := Expr.mkAppN (← instL lps ls f rule.rhs) (args.take nPre)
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
      charge (min i ctx.length / 64)
      match ctx[i]? with
      | some d => lift f (i + 1) d.type
      | none => throw "loose bound variable"
    | .sort l => pure (.sort (.succ l))
    | .const c ls =>
      chargeName c
      match env[c]? with
      | some ci => instL ci.lparams ls f ci.type
      | none => throw s!"unknown constant {c}"
    | .app fn a =>
      match ← whnf env f ctx (← infer env f ctx fn) with
      | .pi _ B => inst f B a
      | _ => throw "an application whose function's type is not a Π"
    | .lam A b => pure (.pi A (← infer env f (⟨A, none⟩ :: ctx) b))
    | .pi A B =>
      let ta ← whnf env f ctx (← infer env f ctx A)
      let tb ← whnf env f (⟨A, none⟩ :: ctx) (← infer env f (⟨A, none⟩ :: ctx) B)
      match ta, tb with
      | .sort l1, .sort l2 => pure (.sort (.imax l1 l2))
      | _, _ => throw "a Π whose domain or codomain is not a type"
    | .letE T v b => inst f (← infer env f (⟨T, some v⟩ :: ctx) b) v

/-- The level of the sort that a type's type reduces to. -/
def sortOf (env : Env) (d : Nat) (ctx : List LocalDecl) (ty : Expr) (what : String) : E Level := do
  match ← whnf env d ctx (← infer env d ctx ty) with
  | .sort l => pure l
  | _ => throw s!"a {what} type that is not a type"

def instPis : Nat → Expr → List Expr → E (Option Expr)
  | _, e, [] => pure (some e)
  | 0, _, _ :: _ => throw depthMsg
  | d + 1, .pi _ B, a :: as => do instPis d (← inst d B a) as
  | _ + 1, _, _ :: _ => pure none

/-- The domains of a term's first `n` Πs, put in front of `acc` in the end. -/
def piDoms : Nat → Expr → (acc : List Expr := []) → E (Option (List Expr))
  | 0, _, acc => pure (some acc.reverse)
  | n + 1, .pi A B, acc => do tick; piDoms n B (A :: acc)
  | _ + 1, _, _ => pure none

/-- How many Πs a term begins with. -/
def countPis : Expr → Nat → E Nat
  | .pi _ B, n => do tick; countPis B (n + 1)
  | _, n => pure n

/-- Does `e` (under `d` binders) mention one of the `k` innermost
variables outside it? The first `Nat` is the depth left. -/
def mentionsBelow : Nat → Expr → Nat → Nat → E Bool
  | 0, _, _, _ => throw depthMsg
  | _ + 1, .bvar i, k, d => do tick; pure (d ≤ i && i < d + k)
  | _ + 1, .sort _, _, _ => do tick; pure false
  | _ + 1, .const .., _, _ => do tick; pure false
  | n + 1, .app f a, k, d => do tick; if ← mentionsBelow n f k d then pure true else mentionsBelow n a k d
  | n + 1, .lam A b, k, d => do tick; if ← mentionsBelow n A k d then pure true else mentionsBelow n b k (d + 1)
  | n + 1, .pi A B, k, d => do tick; if ← mentionsBelow n A k d then pure true else mentionsBelow n B k (d + 1)
  | n + 1, .letE T v b, k, d => do
    tick
    if ← mentionsBelow n T k d then pure true
    else if ← mentionsBelow n v k d then pure true
    else mentionsBelow n b k (d + 1)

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

/-! ## One projection -/

/-- Lean's projection guard (`infer_proj`), as this pass's untrusted typing sees it: is there a field before field `idx` that
a later field's domain mentions and whose own sort is not shown to be `Prop`? Out of a proof, Lean's projection rule
rejects such a projection, while the recursor application this pass builds would be well-typed; so the projection goes to the proved
core (`Proj.projGuard`), which decides. `doms` are the field domains, outermost first, each under the fields before it. -/
def guardHit (env : Env) (d : Nat) (ctx : List LocalDecl) (doms : Array Expr) (idx : Nat) : E Bool := do
  let mut fctx := ctx
  for i in [0:idx] do
    let some A := doms[i]? | return true
    let mut used := false
    for j in [i + 1:doms.size] do
      let some B := doms[j]? | return true
      if ← mentionsBelow d B 1 (j - 1 - i) then
        used := true
        break
    if used then
      match ← whnf env d fctx (← infer env d fctx A) with
      | .sort l => unless ← isZero depthBound l do return true
      | _ => return true
    fctx := ⟨A, none⟩ :: fctx
  return false

/-- What stands for the projection: the recursor, the parameters, the motive, the minor. -/
abbrev Pieces := Expr × List Expr × Expr × Expr

/-- The minor premise `fun f₀ … h₀ … => fᵢ`. The binders of a recursive type's are the domains of the recursor's own minor
premise, at the parameters and the motive: the fields, then the hypotheses. `none` when that premise is not a syntactic Π
telescope with the fields' number of binders at least. -/
def minorOf (d : Nat) (r : FRec) (ls : List Level) (params : List Expr) (motive : Expr) (doms : List Expr) (idx : Nat) :
    E (Option Expr) := do
  let n := doms.length
  let mut t := r.c.type
  for _ in [0:params.length + 1] do
    tick
    match t with
    | .pi _ B => t := B
    | _ => return none
  let .pi premise _ := t | return none
  let k ← countPis premise 0
  if k < n then return none
  let binders ←
    if k == n then pure doms
    else
      let some (.pi m _) ← instPis d (← instL r.c.lparams ls d r.c.type) (params ++ [motive]) | return none
      let some bs ← piDoms k m | return none
      pure bs
  return some (binders.foldr (fun A b => Expr.lam A b) (.bvar (k - 1 - idx)))

/-- The pieces of the recursor application that replaces `s.idx`, or why there are none. `d` is the depth the inference may
use; the first `Nat` bounds how many projections stand in one another's motives. -/
def piecesGo (env : Env) (d : Nat) : Nat → (ctx : List LocalDecl) → (tn : Name) → (idx : Nat) → (s : Expr) →
    E (Except ProjProblem Pieces)
  | 0, _, _, _, _ => throw depthMsg
  | n + 1, ctx, tn, idx, s => do
    let sty ← whnf env d ctx (← infer env d ctx s)
    let (h, args) ← spine sty
    let .const I ls := h | return .error (.notInductive "the structure's type is not an inductive type")
    unless I == tn do return .error (.wrongName tn I)
    chargeName I
    let some ⟨tlps, _, .induct np ni ctors recOpt⟩ := env[I]? |
      return .error (.notInductive s!"{I} is not an inductive type")
    unless ni == 0 && args.length == np do return .error (.notStructure s!"{I} is not structure-like")
    let [cn] := ctors | return .error (.notStructure s!"{I} does not have exactly one constructor")
    let some r := recOpt | return .error (.unsupported s!"{I} has no recursor")
    let some ⟨clps, cty, .ctor _ nfields⟩ := env[cn]? |
      return .error (.unsupported s!"{cn} is not a constructor")
    unless idx < nfields do return .error (.outOfRange idx I)
    chargeList tlps
    chargeList r.c.lparams
    let large := r.c.lparams.length == tlps.length + 1 && r.c.lparams.drop 1 == tlps
    unless large || r.c.lparams == tlps do
      return .error (.unsupported s!"{I}'s recursor has level parameters the rewrite does not recognise")
    let some tele ← instPis d (← instL clps ls d cty) args |
      return .error (.unsupported s!"{cn}'s type has too few binders")
    let some doms ← piDoms nfields tele | return .error (.unsupported s!"{cn}'s type has too few fields")
    let some fi := doms[idx]? | return .error (.unsupported "field out of range")
    -- the motive's body, under the motive's variable: field j is that variable's projection j
    let mctx : List LocalDecl := ⟨sty, none⟩ :: ctx
    let mut body := fi
    if ← (if idx > 0 then mentionsBelow d fi idx 0 else pure false) then
      body ← lift d 1 fi idx
      for k in [0:idx] do
        let j := idx - 1 - k
        match ← piecesGo env d n mctx tn j (.bvar 0) with
        | .error e => return .error e
        | .ok (rc, ps, mo, mi) =>
          body ← inst d body (← lift d j (.app (.app (.app (ps.foldl Expr.app rc) mo) mi) (.bvar 0)))
    else
      body ← lift d 1 (← if idx == 0 then pure fi else lowerGo idx d fi 0)
    let fieldSort ← sortOf env d mctx body "field"
    unless large do
      unless ← isZero depthBound fieldSort do
        return .error (.propData s!"field {idx} of {I} may not be a proposition, and {I} eliminates only into Prop")
    if ← isZero depthBound (← sortOf env d ctx sty "structure") then
      if ← guardHit env d ctx doms.toArray idx then
        return .error (.propData s!"a field before field {idx} of {I}, which a later field depends on, may be data, and the structure is a proof (Lean's infer_proj guard)")
    let recLevels := if large then fieldSort :: ls else ls
    let motive := Expr.lam sty body
    let some minor ← minorOf d r recLevels args motive doms idx |
      return .error (.unsupported s!"{I}'s recursor does not have the minor premise the rewrite expects")
    pure (.ok (.const r.c.name recLevels, args, motive, minor))

def pieces (env : Env) (d : Nat) (ctx : List LocalDecl) (tn : Name) (idx : Nat) (s : Expr) :
    E (Except ProjProblem Pieces) := piecesGo env d 16 ctx tn idx s

/-! ## The pass -/

/-- What the pass reads: the names, the file's terms, which of them lie above a projection, and the fragment's term of
each that does not. -/
structure RC where
  names : Array String
  orig : Array ExprEnt
  proj : Array Bool
  exprF : Array (Option Expr)
  depth : Nat

structure TS where
  budget : Nat
  rewritten : Nat := 0
  fault : Option ProjFault := none
  /-- The rewrite of a node above a projection, by the node and the id of the context it was rewritten under; emptied
  at each declaration, whose constants the environment then gains. -/
  memo : Std.HashMap (Nat × Nat) Expr := {}
  /-- The next context id; `0` is the empty context. -/
  nextCtx : Nat := 1

/-- The state survives a failure, so a failed run still reports the projection's fault. -/
abbrev TM := ExceptT String (StateM TS)

def liftE {α : Type} (x : E α) : TM α := do
  let s ← get
  match x.run s.budget with
  | .ok (a, rest) =>
    set { s with budget := rest }
    pure a
  | .error msg => throw msg

/-- A fresh context id, for a context one binder longer. -/
def freshCtx : TM Nat := modifyGet fun s => (s.nextCtx, { s with nextCtx := s.nextCtx + 1 })

/-- The term of node `i` under `ctx` (whose id is `cid`), with every projection below it rewritten. A node above no projection
is the term it has. The first `Nat` is the depth left. -/
def trans (rc : RC) (env : Env) : Nat → Nat → List LocalDecl → Nat → TM Expr
  | 0, _, _, _ => throw depthMsg
  | f + 1, cid, ctx, i => do
    liftE tick
    if !rc.proj.getD i false then
      match rc.exprF.getD i none with
      | some e => pure e
      | none => throw s!"expression {i} has no term"
    else
      if let some r := (← get).memo[(i, cid)]? then return r
      let r ← match rc.orig.getD i (.bvar 0) with
        | .app a b => do pure (.app (← trans rc env f cid ctx a) (← trans rc env f cid ctx b))
        | .lam _ _ t b => do
          let ft ← trans rc env f cid ctx t
          pure (.lam ft (← trans rc env f (← freshCtx) (⟨ft, none⟩ :: ctx) b))
        | .forallE _ _ t b => do
          let ft ← trans rc env f cid ctx t
          pure (.pi ft (← trans rc env f (← freshCtx) (⟨ft, none⟩ :: ctx) b))
        | .letE _ _ t v b => do
          let ft ← trans rc env f cid ctx t
          let fv ← trans rc env f cid ctx v
          pure (.letE ft fv (← trans rc env f (← freshCtx) (⟨ft, some fv⟩ :: ctx) b))
        | .proj tn idx s => do
          let fs ← trans rc env f cid ctx s
          let tnName := rc.names.getD tn ""
          match ← liftE (pieces env rc.depth ctx tnName idx fs) with
          | .error p =>
            if p.judgeable then
              modify fun st => { st with fault := some ⟨ctx, fs, tnName, idx, p.msg⟩ }
            throw p.msg
          | .ok (rc0, params, motive, minor) =>
            modify fun st => { st with rewritten := st.rewritten + 1 }
            pure (Expr.mkAppN rc0 (params ++ [motive, minor, fs]))
        | _ => throw s!"expression {i} cannot be rewritten"
      modify fun st => { st with memo := st.memo.insert (i, cid) r }
      pure r

def transRoot (rc : RC) (env : Env) (i : Nat) : TM Expr := trans rc env rc.depth 0 [] i

def fconst (rc : RC) (env : Env) (cv : CV) : TM FConst := do
  pure ⟨rc.names.getD cv.name "", cv.levelParams.map (rc.names.getD · ""), ← transRoot rc env cv.type⟩

/-- What a declaration adds to the environment. -/
abbrev Adds := Array (Name × CInfo)

/-- One declaration: its fragment form, and what it adds to the environment. -/
def transDecl (rc : RC) (env : Env) : DeclEnt → TM (FDecl × Adds)
  | .defnD cv v .. => do
    let c ← fconst rc env cv
    let val ← transRoot rc env v
    pure (.defn c val, #[(c.name, ⟨c.lparams, c.type, .defn val⟩)])
  | .thmD cv v _ => do
    let c ← fconst rc env cv
    let val ← transRoot rc env v
    pure (.thm c val, #[(c.name, ⟨c.lparams, c.type, .opaqueC⟩)])
  | .indD b => do
    let mut fts : Array FIndType := #[]
    -- a constructor's owner: the first type that lists it
    let mut owner : Std.HashMap Name Name := {}
    for t in b.types do
      let c ← fconst rc env t.cv
      let ctors := t.ctors.map (rc.names.getD · "")
      for cn in ctors do owner := owner.insertIfNew cn c.name
      fts := fts.push ⟨c, t.numParams, t.numIndices, ctors⟩
    let mut fcs : Array FCtor := #[]
    for ct in b.ctors do
      let c ← fconst rc env ct.cv
      fcs := fcs.push ⟨c, owner.getD c.name "", ct.numParams, ct.numFields, ct.cidx, ct.induct.map (rc.names.getD · "")⟩
    let mut frs : Array FRec := #[]
    for r in b.recs do
      let c ← fconst rc env r.cv
      let rules : List FRule ← r.rules.mapM fun ru => do
        pure ⟨rc.names.getD ru.ctor "", ru.nfields, ← transRoot rc env ru.rhs⟩
      frs := frs.push ⟨c, r.numParams, r.numMotives, r.numMinors, r.numIndices, r.k, rules⟩
    let recOpt := if fts.size == 1 then frs[0]? else none
    let adds : Adds := fts.map (fun t => (t.c.name, ⟨t.c.lparams, t.c.type, .induct t.numParams t.numIndices t.ctors recOpt⟩)) ++
      fcs.map (fun ct => (ct.c.name, ⟨ct.c.lparams, ct.c.type, .ctor ct.numParams ct.numFields⟩)) ++
      frs.map (fun r => (r.c.name, ⟨r.c.lparams, r.c.type, .recr r⟩))
    pure (.induct fts.toList fcs.toList frs.toList, adds)
  | _ => throw "a declaration kind outside the fragment reached the rewrite"

/-- A file's declarations, and how many projections were rewritten. -/
structure Result where
  decls : Array FDecl
  rewritten : Nat

/-- The declarations in file order. A failed run gives the message, the projection's fault when the failure is one the
proved core can judge (never inside an inductive block, whose own constants are not yet stored when its terms are
rewritten), and the declarations before the one that failed. -/
def go (rc : RC) : List (DeclEnt × Nat) → Env → TS → Array FDecl → Except Failure Result
  | [], _, s, ds => .ok ⟨ds, s.rewritten⟩
  | (d, _) :: rest, env, s, ds =>
    match Id.run ((transDecl rc env d).run.run { s with memo := {} }) with
    | (.ok (fd, adds), s) => go rc rest (adds.foldl (fun env (n, c) => env.insert n c) env) s (ds.push fd)
    | (.error msg, s) => .error ⟨msg, match d with | .indD _ => none | _ => s.fault, ds⟩

end ProvedCore.Reader.Rewrite
