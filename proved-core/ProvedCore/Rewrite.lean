/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.9.1 (2026-12-23; 0.17.0, 2026-12-25: the search for a projection's type goes over the core's terms and remembers what it found, ProjWork.lean): the rewrite of projections, in place of the small checker 0.3.2's
(vendor/small-checker-65a990d, `Checker/Translate.lean`) and of 0.9.0's `DepProj.lean`. Adapted from the first, which stays there
unchanged; the types of a translated declaration are still that file's.
-/
import Std.Data.HashMap
import Fragment.Syntax
import Checker.Export
import ProvedCore.ProjWork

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

**Its cost.** One budget for a file: `rewriteBudget` at the usual work budget, and in proportion to it (`rewriteBudgetFor`, 0.14.3; until then `rewriteBudget`, whatever `--budget` said). A step to a part of a term is
one unit, so is a node of a level, and lists gone through (a spine, a context, level parameters, a recursor's rules)
and names hashed are charged by their length. (Until 0.9.0 levels were not charged. Until 0.16.0 terms were gone through as trees; now a part met again is looked up, and a part without the variables or the
parameters that an operation is about is not entered: ProjWork.lean, which also says why the memory is bounded.) Every
recursion has a depth bound. The rewrite of a node is remembered for the context it stands
in.
-/

namespace ProvedCore.Reader.Rewrite

open Fragment
open Checker.Export
open Checker.Translate (FConst FRule FIndType FCtor FRec FDecl CKind CInfo Env LocalDecl ProjProblem ProjFault Failure)

/-- The units of work a file's rewrite may spend at the usual work budget, 20,000,000. -/
def rewriteBudget : Nat := 10000000

/-- (0.14.3) The units of work a file's rewrite may spend when each declaration's check may spend `budget`: half as many. -/
def rewriteBudgetFor (budget : Nat) : Nat := budget / 2

example : rewriteBudgetFor 20000000 = rewriteBudget := rfl

/-! ## Levels -/

/-- Is the level 0 whatever its parameters are? A successor and a parameter are not, a maximum is when both are, and `imax a b`
when `b` is (if some values make `b` positive, they make `imax a b` positive). -/
def isZero : Nat → Level → E Bool
  | 0, _ => throw depthMsg
  | _ + 1, .zero => do tick; pure true
  | _ + 1, .succ _ => do tick; pure false
  | _ + 1, .param _ => do tick; pure false
  | d + 1, .max a b => do tick; if ← isZero d a then isZero d b else pure false
  | d + 1, .imax _ b => do tick; isZero d b

/-! ## Types

The search goes over the core's terms (`ProjWork.lean`, which has the term operations, the budget and the memory); the environment and the contexts hold con-leche's, which are converted where they are met. -/

/-- A variable of a context: one of the declaration's own binders, or the motive's variable or a field, whose type is worked out here. -/
inductive Bound where
  | file (d : LocalDecl)
  | made (A : Tm)

/-- A context: what the search went under, innermost first, and the declaration's own binders outside it. -/
structure Under where
  added : List Bound
  own : List LocalDecl

def Under.push (Γ : Under) (b : Bound) : Under := { Γ with added := b :: Γ.added }

def Under.get? (Γ : Under) (i : Nat) : Option Bound :=
  match Γ.added[i]? with
  | some b => some b
  | none => (Γ.own[i - Γ.added.length]?).map .file

def spineAux : Tm → List Tm → Tm × List Tm
  | .app f a, acc => spineAux f (a :: acc)
  | e, acc => (e, acc)

/-- The head of a term and its arguments, charged by their number. -/
def spine (e : Tm) : E (Tm × List Tm) := do
  let r := spineAux e []
  chargeList r.2
  pure r

/-- `f a₁ … aₙ`, one object for equal terms. -/
def apps (f : Tm) (as : List Tm) : E Tm := as.foldlM (fun f a => share (.app f a)) f

/-- Head reduction: β, ζ (a `let` and a variable bound by one), δ (definitions, never theorems) and ι (a recursor on a
constructor, by the file's rule), of `h` applied to `args`. The arguments stay a list until the end: put together after each step, a function of
many arguments cost their number squared. The first `Nat` bounds the depth. -/
def whnfGo (env : Env) : Nat → Under → (h : Tm) → (args : List Tm) → E Tm
  | 0, _, _, _ => throw depthMsg
  | f + 1, ctx, h, args => do
    tick
    -- when no argument waits, a term that does not reduce is given back as it is
    let whole := if args.isEmpty then some h else none
    let (h, more) := spineAux h []
    chargeList more
    let args := if more.isEmpty then args else more ++ args
    -- the arguments that were there before; a list of them is gone through once in a step
    let rest := args.length / 8 - more.length / 8
    let stuck : E Tm := match whole with
      | some e => pure e
      | none => do charge rest; apps h args
    match h with
    | .lam _ b =>
      match args with
      | a :: rest => whnfGo env f ctx (← inst f b a) rest
      | [] => stuck
    | .letE _ v b => whnfGo env f ctx (← inst f b v) args
    | .bvar i =>
      charge (i / 64)
      match ctx.get? i with
      | some (.file ⟨_, some v⟩) => whnfGo env f ctx (← lift f (i + 1) (← toCore v)) args
      | _ => stuck
    | .const c ls =>
      chargeName c
      match env[c]? with
      | some ⟨lps, _, .defn v⟩ => whnfGo env f ctx (← instL lps ls f (← toCore v)) args
      | some ⟨lps, _, .recr r⟩ =>
        let nPre := r.numParams + r.numMotives + r.numMinors
        let majorIx := nPre + r.numIndices
        charge rest
        let stuck : E Tm := match whole with
          | some e => pure e
          | none => apps h args
        match args[majorIx]? with
        | none => stuck
        | some major =>
          let m ← whnfGo env f ctx major []
          let (mh, margs) ← spine m
          match mh with
          | .const cn _ =>
            chargeList r.rules
            chargeName cn
            match r.rules.find? (·.ctor == cn), env[cn]? with
            | some rule, some ⟨_, _, .ctor np _⟩ =>
              let fields := margs.drop np
              if fields.length != rule.nfields then stuck
              else whnfGo env f ctx (← instL lps ls f (← toCore rule.rhs)) (args.take nPre ++ (fields ++ args.drop (majorIx + 1)))
            | _, _ => stuck
          | _ => stuck
      | _ => stuck
    | _ => stuck

/-- The head normal form of `e`. -/
def whnf (env : Env) (d : Nat) (ctx : Under) (e : Tm) : E Tm := whnfGo env d ctx e []

/-- Type inference, enough to type a projection's structure. -/
def infer (env : Env) : Nat → Under → Tm → E Tm
  | 0, _, _ => throw depthMsg
  | f + 1, ctx, e => do
    tick
    match e with
    | .bvar i =>
      charge (i / 64)
      match ctx.get? i with
      | some (.file d) => lift f (i + 1) (← toCore d.type)
      | some (.made A) => lift f (i + 1) A
      | none => throw "loose bound variable"
    | .sort l => share (.sort l.succ)
    | .const c ls =>
      chargeName c
      match env[c]? with
      | some ci => instL ci.lparams ls f (← toCore ci.type)
      | none => throw s!"unknown constant {c}"
    | .app fn a =>
      match ← whnf env f ctx (← infer env f ctx fn) with
      | .pi _ B => inst f B a
      | _ => throw "an application whose function's type is not a Π"
    | .lam A b => share (.pi A (← infer env f (ctx.push (.made A)) b))
    | .pi A B =>
      let ta ← whnf env f ctx (← infer env f ctx A)
      let tb ← whnf env f (ctx.push (.made A)) (← infer env f (ctx.push (.made A)) B)
      match ta, tb with
      | .sort l1, .sort l2 => share (.sort (l1.imax l2))
      | _, _ => throw "a Π whose domain or codomain is not a type"
    | .letE T v b => inst f (← infer env f (ctx.push (.file ⟨← ofCore T, some (← ofCore v)⟩)) b) v

/-- The level of the sort that a type's type reduces to. -/
def sortOf (env : Env) (d : Nat) (ctx : Under) (ty : Tm) (what : String) : E Lev := do
  match ← whnf env d ctx (← infer env d ctx ty) with
  | .sort l => pure l
  | _ => throw s!"a {what} type that is not a type"

def instPis : Nat → Tm → List Tm → E (Option Tm)
  | _, e, [] => pure (some e)
  | 0, _, _ :: _ => throw depthMsg
  | d + 1, .pi _ B, a :: as => do instPis d (← inst d B a) as
  | _ + 1, _, _ :: _ => pure none

/-- The domains of a term's first `n` Πs, put in front of `acc` in the end. -/
def piDoms : Nat → Tm → (acc : List Tm := []) → E (Option (List Tm))
  | 0, _, acc => pure (some acc.reverse)
  | n + 1, .pi A B, acc => do tick; piDoms n B (A :: acc)
  | _ + 1, _, _ => pure none

/-- How many Πs a term begins with. -/
def countPis : Expr → Nat → E Nat
  | .pi _ B, n => do tick; countPis B (n + 1)
  | _, n => pure n

/-! ## One projection -/

/-- Lean's projection guard (`infer_proj`), as this pass's untrusted typing sees it: is there a field before field `idx` that
a later field's domain mentions and whose own sort is not shown to be `Prop`? Out of a proof, Lean's projection rule
rejects such a projection, while the recursor application this pass builds would be well-typed; so the projection goes to the proved
core (`Proj.projGuard`), which decides. `doms` are the field domains, outermost first, each under the fields before it. -/
def guardHit (env : Env) (d : Nat) (ctx : Under) (doms : Array Tm) (idx : Nat) : E Bool := do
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
      | .sort l => unless ← isZero depthBound l.l do return true
      | _ => return true
    fctx := fctx.push (.made A)
  return false

/-- The minor premise `fun f₀ … h₀ … => fᵢ`. The binders of a recursive type's are the domains of the recursor's own minor
premise, at the parameters and the motive: the fields, then the hypotheses. `none` when that premise is not a syntactic Π
telescope with the fields' number of binders at least. -/
def minorOf (d : Nat) (r : FRec) (ls : List Lev) (params : List Tm) (motive : Tm) (doms : List Tm) (idx : Nat) :
    E (Option Tm) := do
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
      let some (.pi m _) ← instPis d (← instL r.c.lparams ls d (← toCore r.c.type)) (params ++ [motive]) | return none
      let some bs ← piDoms k m | return none
      pure bs
  return some (← binders.foldrM (fun A b => share (.lam A b)) (.bvar (k - 1 - idx)))

/-- The pieces of the recursor application that replaces `s.idx`, or why there are none. `d` is the depth the inference may
use; the first `Nat` bounds how many projections stand in one another's motives.

A field's type can speak of the fields before it, so the motive holds projections of its own variable, and each of these a motive with projections of its variable. For one projection the variable's type at a
depth of motives is always the same, so an inner projection is worked out once for its depth and its field (`Mem.inner`), and not once for each way to come to it. -/
def piecesGo (env : Env) (d : Nat) : Nat → (inner : Bool) → (ctx : Under) → (tn : Name) → (idx : Nat) → (s : Tm) →
    E (Except ProjProblem Found)
  | 0, _, _, _, _, _ => throw depthMsg
  | n + 1, inner, ctx, tn, idx, s => do
    if inner then
      if let some r := (← get).mem.inner[(n, idx)]? then
        tick
        return .ok r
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
    let some tele ← instPis d (← instL clps ls d (← toCore cty)) args |
      return .error (.unsupported s!"{cn}'s type has too few binders")
    let some doms ← piDoms nfields tele | return .error (.unsupported s!"{cn}'s type has too few fields")
    let some fi := doms[idx]? | return .error (.unsupported "field out of range")
    -- the motive's body, under the motive's variable: field j is that variable's projection j
    let mctx := ctx.push (.made sty)
    let mut body := fi
    if ← (if idx > 0 then mentionsBelow d fi idx 0 else pure false) then
      body ← lift d 1 fi idx
      for k in [0:idx] do
        let j := idx - 1 - k
        match ← piecesGo env d n true mctx tn j (.bvar 0) with
        | .error e => return .error e
        | .ok p =>
          body ← inst d body (← lift d j (← apps (.const p.rc.1 p.rc.2) (p.params ++ [p.motive, p.minor, .bvar 0])))
    else
      body ← lift d 1 (← if idx == 0 then pure fi else lowerGo idx d fi 0)
    let fieldSort ← sortOf env d mctx body "field"
    unless large do
      unless ← isZero depthBound fieldSort.l do
        return .error (.propData s!"field {idx} of {I} may not be a proposition, and {I} eliminates only into Prop")
    if ← isZero depthBound (← sortOf env d ctx sty "structure").l then
      if ← guardHit env d ctx doms.toArray idx then
        return .error (.propData s!"a field before field {idx} of {I}, which a later field depends on, may be data, and the structure is a proof (Lean's infer_proj guard)")
    let recLevels := if large then fieldSort :: ls else ls
    let motive ← share (.lam sty body)
    let some minor ← minorOf d r recLevels args motive doms idx |
      return .error (.unsupported s!"{I}'s recursor does not have the minor premise the rewrite expects")
    let p : Found := ⟨(r.c.name, recLevels), args, motive, minor⟩
    if inner then modify fun w => { w with mem.inner := w.mem.inner.insert (n, idx) p }
    pure (.ok p)

/-- What stands for the projection: the recursor, the parameters, the motive, the minor. -/
abbrev Pieces := Expr × List Expr × Expr × Expr

/-- The pieces for `s.idx` in the declaration's context `ctx`, in con-leche's terms. -/
def pieces (env : Env) (d : Nat) (ctx : List LocalDecl) (tn : Name) (idx : Nat) (s : Expr) :
    E (Except ProjProblem Pieces) := oneProjection do
  match ← piecesGo env d 16 false ⟨[], ctx⟩ tn idx (← toCore s) with
  | .error e => pure (.error e)
  | .ok p => do
    let params ← p.params.mapM ofCore
    pure (.ok (.const p.rc.1 (lvs p.rc.2), params, ← ofCore p.motive, ← ofCore p.minor))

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
  /-- What the search for a projection's type remembers (`ProjWork.lean`). -/
  mem : Mem := {}

/-- The state at the beginning of a file with `parts` terms. -/
def TS.new (budget parts : Nat) : TS := { budget, mem := .new budget parts }

/-- The state survives a failure, so a failed run still reports the projection's fault. -/
abbrev TM := ExceptT String (StateM TS)

def liftE {α : Type} (x : E α) : TM α := do
  let (b, m) ← modifyGet fun (s : TS) => ((s.budget, s.mem), { s with mem := {} })
  match x.run { budget := b, mem := m } with
  | .ok (a, w) =>
    modify fun s => { s with budget := w.budget, mem := w.mem }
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
