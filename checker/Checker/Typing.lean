/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the small checker: the trusted core.
-/
import Checker.Level
import Checker.Reduce

/-!
# Type inference and definitional equality

`infer` computes the fragment's `Infer`, `defEq` its `DefEq`
(`Rules.lean`); they call each other, so they are one mutual block. All
of them carry `n`, a bound on the depth of the derivation: running out
is a decline.

**What a comparison answers.** `defEq` gives `yes` only when it has a
derivation of `DefEq` from the fragment's rules: `refl`, `symm`,
`redL`, `sort`, `const`, `pi`, `app`, `lams` (with `DefEqLams.refl`,
`.outer`, `.inner`) and `proofIrrel`. It gives `no` only on a decisive
failure: both sides fully reduced by every rule this step has, their
heads rigid, and no rule this step leaves out able to apply (ι at a
stuck recursor, δ of a declined definition, η, structure η, proof
irrelevance at a sort that depends on a parameter). Where one might, it
gives `unk`, and the declaration is declined. `no` is what makes a
reject, so a reject never rests on a rule we left out.

Rules of `Rules.lean` not used here: `Red.iota` and its variants and
`Red.iotaK` (ι, not yet implemented), `DefEq.eta`, `DefEq.etaProp`, `DefEq.lamProp`,
`DefEq.lamConst`, `DefEq.appIn` and `DefEqIn`. Leaving out a rule only
makes the checker accept less.

**No transitivity.** The fragment's `DefEq` has no `trans` rule, and
none is used: the only chaining is reduce-then-continue (`DefEq.redL`,
on either side through `DefEq.symm`), as the rules allow.

**Level comparisons** go through `Checker.Level.le`/`eq`/`eqList`, our
procedures for the fragment's `LevelOracle.le`/`eq` and `Level.eqList`.
-/

namespace Checker.Typing

open Fragment
open Checker.Core
open Checker.Reduce

/-- The answer of a comparison. -/
inductive R where
  | yes
  | no
  | unk (why : String)
  deriving Inhabited

/-- The failure for a term that should reduce to `what` and does not:
a decline at a stuck head (a rule this step leaves out might still
reduce it), a reject at a rigid one. -/
def notA {α : Type} (env : CEnv) (e : Expr) (what : String) : CM α :=
  match stuck? env e with
  | some why => decline why
  | none => reject s!"expected {what}"

def isTypeForm : Expr → Bool
  | .sort _ => true
  | .pi .. => true
  | _ => false

/-- Is `e` headed by an inductive type former whose block lists one
constructor (the types where Lean's structure η and unit η apply)? -/
def headIsOneCtorType (env : CEnv) (e : Expr) : Bool :=
  match headOf e with
  | .const c _ =>
    match env.find? c with
    | some ⟨_, .blockType oneCtor .., _⟩ => oneCtor
    | _ => false
  | _ => false

/-- Is `e` headed by a constructor of such a type? -/
def headIsOneCtorCtor (env : CEnv) (e : Expr) : Bool :=
  match headOf e with
  | .const c _ =>
    match env.find? c with
    | some ⟨_, .blockCtor I _, _⟩ =>
      match env.find? I with
      | some ⟨_, .blockType oneCtor .., _⟩ => oneCtor
      | _ => false
    | _ => false
  | _ => false

/-- A type with every Π binder at its head removed, reducing at each
step: what a function of that type finally returns. -/
def codomainGo (env : CEnv) : Nat → Expr → CM Expr
  | 0, _ => outOfDepth
  | n + 1, e => do
    match ← whnf env e with
    | .pi _ B => codomainGo env n B
    | e' => pure e'

def codomain (env : CEnv) (e : Expr) : CM Expr := codomainGo env stepBound e

/-- One δ step at the head (`Red.delta` under `Red.appFn`); called only
where `deltaHead?` found a definition there. -/
def unfoldHead (env : CEnv) (e : Expr) : CM Expr := do
  match ← unfold? env e with
  | some e' => pure e'
  | none => decline "internal: no δ step at a definition's head"

mutual

/-- **`Infer env Γ e T`** (`Rules.lean`), case by case. -/
def infer (env : CEnv) : Nat → List Expr → Expr → CM Expr
  | 0, _, _ => outOfDepth
  | n + 1, Γ, e => do
    tick
    match e with
    | .bvar i =>
      -- `Infer.bvar`: the context entry, lifted over the `i + 1` binders in between
      match Γ[i]? with
      | some A => liftN (i + 1) A
      | none => reject s!"a bound variable (index {i}) with no binder"
    | .sort u =>
      -- `Infer.sort`
      pure (.sort (.succ u))
    | .const c ls =>
      -- `Infer.const`: a stored constant at as many levels as it has parameters
      match env.find? c with
      | none => reject s!"unknown constant {c}"
      | some en =>
        if ls.length == en.info.lparams.length then instL en.info.lparams ls en.info.type
        else reject s!"{c} has {en.info.lparams.length} universe parameters but is used at {ls.length} levels"
    | .app f a =>
      -- `Infer.app`: the head's type reduces to a Π (`Red`), the argument's
      -- type is definitionally its domain (`DefEq`), the result `B.inst a`
      let tf ← whnf env (← infer env n Γ f)
      match tf with
      | .pi A B =>
        let ta ← infer env n Γ a
        match ← defEq env n Γ ta A false with
        | .yes => inst B a
        | .no => reject "an argument's type is not the function's domain"
        | .unk why => decline why
      | _ => notA env tf "a function type"
    | .lam A b =>
      -- `Infer.lam`: the domain is a type; the body is inferred under it
      let _ ← sortOf env n Γ A
      pure (.pi A (← infer env n (A :: Γ) b))
    | .pi A B =>
      -- `Infer.pi`: `Sort (imax u v)`
      let u ← sortOf env n Γ A
      let v ← sortOf env n (A :: Γ) B
      pure (.sort (.imax u v))
    | .letE T v b =>
      -- `Infer.letE`: the annotation is a type, the value's type is
      -- definitionally the annotation, the result is the type of `b.inst v`
      let _ ← sortOf env n Γ T
      let tv ← infer env n Γ v
      match ← defEq env n Γ tv T false with
      | .yes => infer env n Γ (← inst b v)
      | .no => reject "a let value's type is not its annotation"
      | .unk why => decline why

/-- `Infer env Γ A s` and `Red env Γ s (sort u)`: the premise every rule
uses to say "`A` is a type", returning `u`. -/
def sortOf (env : CEnv) : Nat → List Expr → Expr → CM Level
  | 0, _, _ => outOfDepth
  | n + 1, Γ, A => do
    let s ← whnf env (← infer env n Γ A)
    match s with
    | .sort u => pure u
    | _ => notA env s "a type (a term whose type reduces to a sort)"

/-- **`DefEq env Γ a b`** (`Rules.lean`). With `spec` set the call is a
speculative one (lazy δ trying the arguments first): only `yes` is used,
so the decisive-failure checks are skipped. -/
def defEq (env : CEnv) : Nat → List Expr → Expr → Expr → Bool → CM R
  | 0, _, _, _, _ => outOfDepth
  | n + 1, Γ, a, b, spec => do
    tick
    -- `DefEq.refl`
    if ← synEq a b then return .yes
    -- `DefEq.redL` with β and ζ on the left, and through `DefEq.symm` on the right
    let a ← whnfCore a
    let b ← whnfCore b
    if ← synEq a b then return .yes
    match a, b with
    | .sort u, .sort v =>
      -- `DefEq.sort`; two sorts at unequal levels are never equal
      pure (if Checker.Level.eq u v then .yes else .no)
    | .pi A₁ B₁, .pi A₂ B₂ =>
      -- `DefEq.pi`: domains, then bodies under the right domain. A Π is a
      -- type, never a proof or a structure's value, so a `no` is decisive
      match ← defEq env n Γ A₁ A₂ spec with
      | .yes => defEq env n (A₂ :: Γ) B₁ B₂ spec
      | r => pure r
    | .lam .., .lam .. => lamCongr env n Γ a b spec
    | _, _ => lazyDelta env n Γ a b spec

/-- Lazy δ: unfold a definition at the head (`Red.delta` under
`Red.appFn`, by `DefEq.redL`, through `DefEq.symm` on the right), the
later-declared one first; when both sides have the same definition at
its head, first try its arguments (`DefEq.app` down the spine, with
`DefEq.const` at the head). With no definition at either head, the
comparison is structural. -/
def lazyDelta (env : CEnv) : Nat → List Expr → Expr → Expr → Bool → CM R
  | 0, _, _, _, _ => outOfDepth
  | n + 1, Γ, a, b, spec => do
    match deltaHead? env a, deltaHead? env b with
    | none, none => structural env n Γ a b spec
    | some _, none => defEq env n Γ (← unfoldHead env a) b spec
    | none, some _ => defEq env n Γ a (← unfoldHead env b) spec
    | some (c, ls, o), some (c', ls', o') =>
      if c == c' then
        if Checker.Level.eqList ls ls' then
          match ← argsEq env n Γ (spine a).2 (spine b).2 true with
          | .yes => return .yes
          | _ => pure ()
        defEq env n Γ (← unfoldHead env a) (← unfoldHead env b) spec
      else if o > o' then defEq env n Γ (← unfoldHead env a) b spec
      else defEq env n Γ a (← unfoldHead env b) spec

/-- Both sides head-normal with no definition at the head: congruence
(`DefEq.app` down the spines, `DefEq.const` or `refl` at the heads), or
a failure, decisive or not. -/
def structural (env : CEnv) : Nat → List Expr → Expr → Expr → Bool → CM R
  | 0, _, _, _, _ => outOfDepth
  | n + 1, Γ, a, b, spec => do
    match a, b with
    | .lam .., _ | _, .lam .. =>
      return .unk "η: a function compared with a term that is not a λ; η (DefEq.eta) is not in this step"
    | _, _ => pure ()
    let stuckWhy := stuck? env a <|> stuck? env b
    let (ha, as) := spine a
    let (hb, bs) := spine b
    let headsAgree := match ha, hb with
      | .bvar i, .bvar j => i == j
      | .const c ls, .const c' ls' => c == c' && Checker.Level.eqList ls ls'
      | _, _ => false
    if headsAgree && as.length == bs.length then
      match ← argsEq env n Γ as bs spec with
      | .yes => return .yes
      | .no =>
        match stuckWhy with
        | some w => return .unk w
        | none => if spec then return .no else leafCheck env n Γ a b
      | .unk w => return .unk (stuckWhy.getD w)
    else
      match stuckWhy with
      | some w => return .unk w
      | none => if spec then return .no else leafCheck env n Γ a b

/-- The arguments of two spines, pairwise (`DefEq.app`, once per
argument). One decisive `no` decides: the heads are rigid. -/
def argsEq (env : CEnv) : Nat → List Expr → List Expr → List Expr → Bool → CM R
  | 0, _, _, _, _ => outOfDepth
  | _ + 1, _, [], [], _ => pure .yes
  | n + 1, Γ, x :: xs, y :: ys, spec => do
    match ← defEq env n Γ x y spec with
    | .yes => argsEq env n Γ xs ys spec
    | .no => pure .no
    | .unk w =>
      if spec then pure (.unk w)
      else
        match ← argsEq env n Γ xs ys spec with
        | .no => pure .no
        | _ => pure (.unk w)
  | _ + 1, _, _, _, _ => pure .no

/-- **λ congruence** (`DefEq.lams` over `DefEqLams`): the domains at
every level (`DefEqLams.outer` while both bodies are syntactic λs,
`DefEqLams.refl` for syntactically equal ones), and at the innermost
level the bodies and their inferred types (`DefEqLams.inner`). -/
def lamCongr (env : CEnv) : Nat → List Expr → Expr → Expr → Bool → CM R
  | 0, _, _, _, _ => outOfDepth
  | n + 1, Γ, a, b, spec => do
    match a, b with
    | .lam A₁ b₁, .lam A₂ b₂ =>
      let rd ← defEq env n Γ A₁ A₂ spec
      let r ← match rd with
        | .yes => lamBodies env n (A₂ :: Γ) b₁ b₂ spec
        | r => pure r
      match r with
      | .no => if spec then pure .no else leafCheck env n Γ a b
      | r => pure r
    | _, _ => defEq env n Γ a b spec

/-- The bodies of two λs, under the right domain: `DefEqLams.outer`
(or `.refl`) while both are syntactic λs, else `DefEqLams.inner`. -/
def lamBodies (env : CEnv) : Nat → List Expr → Expr → Expr → Bool → CM R
  | 0, _, _, _, _ => outOfDepth
  | n + 1, Γ, b₁, b₂, spec => do
    match b₁, b₂ with
    | .lam .., .lam .. =>
      if ← synEq b₁ b₂ then return .yes
      lamCongr env n Γ b₁ b₂ spec
    | _, _ =>
      match ← defEq env n Γ b₁ b₂ spec with
      | .yes => bodiesTyped env n Γ b₁ b₂ spec
      | r => pure r

/-- `DefEqLams.inner`'s typed premise: the two bodies' inferred types,
definitionally equal. Lean's kernel does not compare them, so a failure
here is never decisive. -/
def bodiesTyped (env : CEnv) : Nat → List Expr → Expr → Expr → Bool → CM R
  | 0, _, _, _, _ => outOfDepth
  | n + 1, Γ, b₁, b₂, spec => do
    let r ← attempt do
      let t₁ ← infer env n Γ b₁
      let t₂ ← infer env n Γ b₂
      defEq env n Γ t₁ t₂ spec
    match r with
    | .ok .yes => pure .yes
    | .ok _ => pure (.unk "λ congruence: the bodies' types (a premise of DefEqLams.inner) were not shown equal")
    | .error (.limit m) => throw (.limit m)
    | .error e => pure (.unk s!"λ congruence: a body could not be typed: {e.msg}")

/-- A decisive failure, unless proof irrelevance (`DefEq.proofIrrel`)
makes the two sides equal, or structure η (not a rule of the fragment)
might. A sort or a Π is a type: never a proof, never a structure's value. -/
def leafCheck (env : CEnv) : Nat → List Expr → Expr → Expr → CM R
  | 0, _, _, _ => outOfDepth
  | n + 1, Γ, a, b => do
    if isTypeForm a || isTypeForm b then return .no
    match ← attempt (proofOrData env n Γ a b) with
    | .ok r => pure r
    | .error (.limit m) => throw (.limit m)
    | .error e => pure (.unk s!"a compared term could not be typed: {e.msg}")

/-- Are the two sides proofs (`DefEq.proofIrrel`: each one's type has
type `Prop`)? Both proofs: equal when their types are, the comparison
Lean's kernel makes, kept here as a guard on the rule. Data: not equal,
unless their type has one constructor (structure η or unit η, not rules
of the fragment) or is stuck. Undetermined: `unk`. -/
def proofOrData (env : CEnv) : Nat → List Expr → Expr → Expr → CM R
  | 0, _, _, _ => outOfDepth
  | n + 1, Γ, a, b => do
    let ta ← infer env n Γ a
    let ua ← sortOf env n Γ ta
    if Checker.Level.le (.succ .zero) ua then
      -- under a function type's Π binders the codomain decides: η with
      -- unit η equates two functions into a type with one constructor
      let tw ← codomain env ta
      if let some w := stuck? env tw then return .unk w
      if headIsOneCtorType env tw || headIsOneCtorCtor env a || headIsOneCtorCtor env b then
        return .unk "structure η: the compared terms' type (or its codomain) has one constructor; structure η is not a rule of the fragment"
      return .no
    unless Checker.Level.eq ua .zero do
      return .unk "proof irrelevance: whether the compared terms are proofs depends on a universe parameter"
    let tb ← infer env n Γ b
    let ub ← sortOf env n Γ tb
    if Checker.Level.le (.succ .zero) ub then return .no
    unless Checker.Level.eq ub .zero do
      return .unk "proof irrelevance: whether the compared terms are proofs depends on a universe parameter"
    defEq env n Γ ta tb false

end

end Checker.Typing
