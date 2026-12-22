/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the small checker: the trusted core.
-/
import Std.Data.HashMap
import Fragment.Env

/-!
# The trusted core: its monad, its environment, its term operations

Everything from here to `Check.lean` is the trusted core. Each step it
takes is a step of a rule of con-leche's proof fragment
(`whitepaper/Fragment/` at commit 4d39834): the rules are in
`Rules.lean` (`Red`, `DefEq`, `DefEqLams`, `Infer`), the declaration
checks in `Decl.lean` (`DefOk`, `ThmOk`), the environment in `Env.lean`.
Every function names the rule or definition it computes.

**The monad.** A run has a work budget (the ticked term walks spend one
tick per node, those along a telescope in `Induct.lean` one per Π binder;
each call of `infer`, `whnfCore` and `defEq` and each δ step, `unfold?`,
spends one; the pure walks, such as `sizeLe` and the annotation
consumption, spend none) and every recursion carries
a depth bound, so a run always ends: running out of either is a decline,
never a crash or a loop. A run fails in one of three ways: `reject` (a
definite violation of a rule), `decline` (no claim: a rule this step
leaves out might apply, or the input uses something unsupported) and
`limit` (the budget or a depth bound ran out, also a decline).

**The term operations** compute exactly the fragment's `Expr.liftN`,
`Expr.inst`, `Expr.instL` (`Syntax.lean`) and `Expr.lparamsIn`
(`Scope.lean`), and `synEq` computes `decide (a = b)`; each is budgeted.
The input's terms share subterms (they are built from the stream's
table, `Read.lean`), and a walk over a shared term visits a shared node
once per occurrence: on heavily shared inputs the budget runs out and the
declaration is declined.
-/

namespace Checker.Core

open Fragment

inductive Fail where
  | reject (msg : String)
  | decline (msg : String)
  | limit (msg : String)
  deriving Inhabited

def Fail.msg : Fail → String
  | .reject m => m
  | .decline m => m
  | .limit m => m

/-- The core's monad: failures, and the remaining work budget, which a
caught failure does not give back. -/
abbrev CM := ExceptT Fail (StateM Nat)

def reject {α : Type} (msg : String) : CM α := throw (.reject msg)
def decline {α : Type} (msg : String) : CM α := throw (.decline msg)
def outOfDepth {α : Type} : CM α := throw (.limit "depth: a term or a derivation is deeper than the checker's bound")

def tick : CM Unit := do
  let n ← get
  if n == 0 then throw (.limit "budget: the work budget for this declaration ran out")
  set (n - 1)

/-- Run `x`, returning its failure instead of raising it. -/
def attempt {α : Type} (x : CM α) : CM (Except Fail α) :=
  tryCatch (Except.ok <$> x) (fun e => pure (.error e))

/-- The bound on the depth of every walk over a term. -/
def termDepth : Nat := 3000

/-- The bound on the depth of a derivation (and on the steps of one head
reduction). -/
def fuel : Nat := 4000

/-! ## The environment

The fragment's `Env` (`Env.lean`) is a list of named `ConstInfo`s; this
one is a hash map holding the same `ConstInfo` for each name, with two
pieces of bookkeeping the rules do not read: what the entry is for
(`Role`) and its position in the file (`order`, the height lazy δ
compares). -/

inductive Role where
  /-- An accepted definition, stored as `ConstKind.defn v`: δ unfolds it. -/
  | defn
  /-- A theorem, stored as its statement, `ConstKind.assumed` (`ThmOk`). -/
  | thm
  /-- A member of an accepted inductive block, stored as the fragment
  stores it (`IndSpec.install`, `Decl.lean`): the type former as
  `ConstKind.induct`, a constructor as `.ctor`, the recursor as
  `.recursor` with its generated rules, which ι fires. -/
  | block
  /-- A type former of a block whose check was declined, taken as an
  assumption (`ConstKind.assumed`, a hole of `Modular.lean`). The
  record's own claims (`oneCtor`, the counts, the constructor list) are
  read only to decline more often. -/
  | assumedType (oneCtor : Bool) (numParams numIndices : Nat) (ctors : List Name)
  /-- A constructor of such a block, assumed (a hole). -/
  | assumedCtor (induct : Name) (numParams : Nat)
  /-- A recursor of such a block, assumed (a hole): it never fires, and
  a comparison that meets it applied to `arity` arguments declines. -/
  | assumedRec (arity : Nat)
  /-- A definition whose check was declined: its type assumed
  (`ConstKind.assumed`), its value never unfolded. -/
  | declined
  deriving Inhabited

structure Entry where
  info : ConstInfo
  role : Role
  order : Nat

structure CEnv where
  consts : Std.HashMap Name Entry := {}
  size : Nat := 0

instance : Inhabited CEnv := ⟨{}⟩

def CEnv.find? (env : CEnv) (c : Name) : Option Entry := env.consts[c]?

/-- `Env.add` (`Env.lean`). -/
def CEnv.add (env : CEnv) (c : Name) (ci : ConstInfo) (role : Role) : CEnv :=
  { consts := env.consts.insert c ⟨ci, role, env.size⟩, size := env.size + 1 }

/-! ## Spines -/

def spineAux : Expr → List Expr → Expr × List Expr
  | .app f a, acc => spineAux f (a :: acc)
  | e, acc => (e, acc)

/-- `e` as its head and its arguments, outermost first: `e = Expr.mkAppN h args`. -/
def spine (e : Expr) : Expr × List Expr := spineAux e []

def headOf (e : Expr) : Expr := (spine e).1

/-! ## Term operations, budgeted -/

/-- `Expr.liftN n e k` (`Syntax.lean`). -/
def liftGo (n : Nat) : Nat → Expr → Nat → CM Expr
  | 0, _, _ => outOfDepth
  | d + 1, e, k => do
    tick
    match e with
    | .bvar i => pure (.bvar (if i < k then i else i + n))
    | .sort _ => pure e
    | .const .. => pure e
    | .app f a => pure (.app (← liftGo n d f k) (← liftGo n d a k))
    | .lam A b => pure (.lam (← liftGo n d A k) (← liftGo n d b (k + 1)))
    | .pi A B => pure (.pi (← liftGo n d A k) (← liftGo n d B (k + 1)))
    | .letE T v b => pure (.letE (← liftGo n d T k) (← liftGo n d v k) (← liftGo n d b (k + 1)))

/-- `Expr.liftN n e k`; a lift by zero is the term itself (`liftN 0 e k = e`). -/
def liftN (n : Nat) (e : Expr) (k : Nat := 0) : CM Expr :=
  if n == 0 then pure e else liftGo n termDepth e k

/-- `Expr.inst e a k` (`Syntax.lean`). -/
def instGo (a : Expr) : Nat → Expr → Nat → CM Expr
  | 0, _, _ => outOfDepth
  | d + 1, e, k => do
    tick
    match e with
    | .bvar i => if i < k then pure e else if i == k then liftN k a else pure (.bvar (i - 1))
    | .sort _ => pure e
    | .const .. => pure e
    | .app f b => pure (.app (← instGo a d f k) (← instGo a d b k))
    | .lam A b => pure (.lam (← instGo a d A k) (← instGo a d b (k + 1)))
    | .pi A B => pure (.pi (← instGo a d A k) (← instGo a d B (k + 1)))
    | .letE T v b => pure (.letE (← instGo a d T k) (← instGo a d v k) (← instGo a d b (k + 1)))

/-- `Expr.inst e a` (`Syntax.lean`): `e[x := a]` for the innermost binder. -/
def inst (e a : Expr) : CM Expr := instGo a termDepth e 0

/-- `Expr.instL ps ls e` (`Syntax.lean`). -/
def instLGo (ps : List Name) (ls : List Level) : Nat → Expr → CM Expr
  | 0, _ => outOfDepth
  | d + 1, e => do
    tick
    match e with
    | .bvar _ => pure e
    | .sort u => pure (.sort (u.subst ps ls))
    | .const c us => pure (.const c (us.map (Level.subst ps ls)))
    | .app f a => pure (.app (← instLGo ps ls d f) (← instLGo ps ls d a))
    | .lam A b => pure (.lam (← instLGo ps ls d A) (← instLGo ps ls d b))
    | .pi A B => pure (.pi (← instLGo ps ls d A) (← instLGo ps ls d B))
    | .letE T v b => pure (.letE (← instLGo ps ls d T) (← instLGo ps ls d v) (← instLGo ps ls d b))

/-- `Expr.instL ps ls e`; with no parameters it is the term itself
(`Level.subst [] ls l = l`, so `instL [] ls e = e`). -/
def instL (ps : List Name) (ls : List Level) (e : Expr) : CM Expr :=
  if ps.isEmpty then pure e else instLGo ps ls termDepth e

/-- `decide (a = b)`: syntactic equality, levels compared as trees. -/
def synEqGo : Nat → Expr → Expr → CM Bool
  | 0, _, _ => outOfDepth
  | d + 1, a, b => do
    tick
    match a, b with
    | .bvar i, .bvar j => pure (i == j)
    | .sort u, .sort v => pure (u == v)
    | .const c ls, .const c' ls' => pure (c == c' && ls == ls')
    | .app f x, .app g y => if ← synEqGo d f g then synEqGo d x y else pure false
    | .lam A x, .lam B y => if ← synEqGo d A B then synEqGo d x y else pure false
    | .pi A x, .pi B y => if ← synEqGo d A B then synEqGo d x y else pure false
    | .letE T v x, .letE T' v' y =>
      if ← synEqGo d T T' then (if ← synEqGo d v v' then synEqGo d x y else pure false)
      else pure false
    | _, _ => pure false

def synEq (a b : Expr) : CM Bool := synEqGo termDepth a b

/-- `Expr.lparamsIn ps e` (`Scope.lean`). -/
def lparamsInGo (ps : List Name) : Nat → Expr → CM Bool
  | 0, _ => outOfDepth
  | d + 1, e => do
    tick
    match e with
    | .bvar _ => pure true
    | .sort u => pure (u.paramsIn ps)
    | .const _ ls => pure (ls.all (·.paramsIn ps))
    | .app f a => if ← lparamsInGo ps d f then lparamsInGo ps d a else pure false
    | .lam A b => if ← lparamsInGo ps d A then lparamsInGo ps d b else pure false
    | .pi A B => if ← lparamsInGo ps d A then lparamsInGo ps d B else pure false
    | .letE T v b =>
      if ← lparamsInGo ps d T then (if ← lparamsInGo ps d v then lparamsInGo ps d b else pure false)
      else pure false

def lparamsIn (ps : List Name) (e : Expr) : CM Bool := lparamsInGo ps termDepth e

/-- `Expr.usesVar i e` (`Scope.lean`). -/
def usesVarGo : Nat → Nat → Expr → CM Bool
  | 0, _, _ => outOfDepth
  | d + 1, i, e => do
    tick
    match e with
    | .bvar j => pure (j == i)
    | .sort _ => pure false
    | .const .. => pure false
    | .app f a => if ← usesVarGo d i f then pure true else usesVarGo d i a
    | .lam A b => if ← usesVarGo d i A then pure true else usesVarGo d (i + 1) b
    | .pi A B => if ← usesVarGo d i A then pure true else usesVarGo d (i + 1) B
    | .letE T v b =>
      if ← usesVarGo d i T then pure true
      else if ← usesVarGo d i v then pure true
      else usesVarGo d (i + 1) b

def usesVar (i : Nat) (e : Expr) : CM Bool := usesVarGo termDepth i e

def distinct : List Name → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinct xs

/-- A level comparison whose `false` would reject: `none` (more split
parameters than the level procedure's cap) is a decline. -/
def decided : Option Bool → CM Bool
  | some b => pure b
  | none => decline "levels: a comparison with more split parameters than the level procedure's cap"

/-! ## Scope walks and telescope walks, budgeted

Each computes the fragment function it names, line for line, with a
tick per node and the depth bound; the ones the fragment states as a
property (`constsStored`, `mentions`) say which. -/

/-- `Expr.closedAt k e` (`Scope.lean`), line for line. -/
def closedAtGo : Nat → Nat → Expr → CM Bool
  | 0, _, _ => outOfDepth
  | _ + 1, k, .bvar i => do tick; pure (decide (i < k))
  | _ + 1, _, .sort _ => do tick; pure true
  | _ + 1, _, .const _ _ => do tick; pure true
  | d + 1, k, .app f a => do tick; pure ((← closedAtGo d k f) && (← closedAtGo d k a))
  | d + 1, k, .lam A b => do tick; pure ((← closedAtGo d k A) && (← closedAtGo d (k + 1) b))
  | d + 1, k, .pi A B => do tick; pure ((← closedAtGo d k A) && (← closedAtGo d (k + 1) B))
  | d + 1, k, .letE T v b => do
    tick
    pure ((← closedAtGo d k T) && (← closedAtGo d k v) && (← closedAtGo d (k + 1) b))

def closedAt (k : Nat) (e : Expr) : CM Bool := closedAtGo termDepth k e

/-- `∀ c ∈ Expr.consts e, (env.find? c).isSome` (`Scope.lean`, the
second conjunct of `Expr.Scoped`, `Decl.lean`): every constant the term
mentions is stored. -/
def constsStoredGo (env : CEnv) : Nat → Expr → CM Bool
  | 0, _ => outOfDepth
  | _ + 1, .bvar _ => do tick; pure true
  | _ + 1, .sort _ => do tick; pure true
  | _ + 1, .const c _ => do tick; pure (env.find? c).isSome
  | d + 1, .app f a => do tick; pure ((← constsStoredGo env d f) && (← constsStoredGo env d a))
  | d + 1, .lam A b => do tick; pure ((← constsStoredGo env d A) && (← constsStoredGo env d b))
  | d + 1, .pi A B => do tick; pure ((← constsStoredGo env d A) && (← constsStoredGo env d B))
  | d + 1, .letE T v b => do
    tick
    pure ((← constsStoredGo env d T) && (← constsStoredGo env d v) && (← constsStoredGo env d b))

def constsStored (env : CEnv) (e : Expr) : CM Bool := constsStoredGo env termDepth e

/-- `c ∈ Expr.consts e`: does the term mention the constant `c`? -/
def mentionsGo (c : Name) : Nat → Expr → CM Bool
  | 0, _ => outOfDepth
  | _ + 1, .bvar _ => do tick; pure false
  | _ + 1, .sort _ => do tick; pure false
  | _ + 1, .const c' _ => do tick; pure (c' == c)
  | d + 1, .app f a => do tick; pure ((← mentionsGo c d f) || (← mentionsGo c d a))
  | d + 1, .lam A b => do tick; pure ((← mentionsGo c d A) || (← mentionsGo c d b))
  | d + 1, .pi A B => do tick; pure ((← mentionsGo c d A) || (← mentionsGo c d B))
  | d + 1, .letE T v b => do
    tick
    pure ((← mentionsGo c d T) || (← mentionsGo c d v) || (← mentionsGo c d b))

def mentions (c : Name) (e : Expr) : CM Bool := mentionsGo c termDepth e

/-- Pairwise `decide (a = b)` of two lists, `false` at unequal lengths. -/
def synEqList : List Expr → List Expr → CM Bool
  | [], [] => pure true
  | a :: as, b :: bs => do if ← synEq a b then synEqList as bs else pure false
  | _, _ => pure false

/-- `Expr.piResidual T args` (`Syntax.lean`), line for line, with the
budgeted `inst`. -/
def piResidual : Expr → List Expr → CM (Option Expr)
  | T, [] => pure (some T)
  | .pi _ B, a :: as => do piResidual (← inst B a) as
  | _, _ :: _ => pure none

/-- `Expr.piDomains T args` (`Syntax.lean`), line for line, with the
budgeted `inst`. -/
def piDomains : Expr → List Expr → CM (Option (List Expr))
  | _, [] => pure (some [])
  | .pi A B, a :: as => do pure ((← piDomains (← inst B a) as).map (A :: ·))
  | _, _ :: _ => pure none

end Checker.Core
