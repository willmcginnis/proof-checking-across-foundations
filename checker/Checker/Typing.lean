/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the small checker: the trusted core.
-/
import Checker.Level
import Checker.Reduce

/-!
# Type inference, head reduction and definitional equality

`infer` computes the fragment's `Infer`, `whnf` its `Red`, `defEq` its
`DefEq` (`Rules.lean`); they call each other (ι's certificates infer
types and compare terms), so they are one mutual block. All of them
carry `n`, a bound on the depth of the derivation and on the number of
reduction steps of one head reduction: running out is a decline.

**What a comparison answers.** `defEq` gives `yes` only when it has a
derivation of `DefEq` from the fragment's rules: `refl`, `symm`,
`redL`, `sort`, `const`, `pi`, `app`, `lams` (with `DefEqLams.refl`,
`.outer`, `.inner`) and `proofIrrel`. It gives `no` only on a decisive
failure: both sides fully reduced by every rule this checker has, their
heads rigid, and no rule it leaves out able to apply (ι at a stuck
recursor, δ of a declined definition, η, structure η, proof irrelevance
at a sort that depends on a parameter). Where one might, it gives `unk`,
and the declaration is declined. `no` is what makes a reject, so a
reject never rests on a rule we left out.

**Reduction.** `whnfCore` repeats `Red.beta`, `Red.zeta` and ι at the
head (each under `Red.appFn` for the arguments around it, chained by
`Red.trans`); `whnf` adds `Red.delta`. ι is `Red.iotaStrict` where the
major's domain is a family whose sort is never `Prop` at the use, and
`Red.iotaSlot` otherwise (`Red.iotaProp`, for a family in `Prop` at every
valuation, has `Red.iotaSlot`'s premises and more, that the constructor's
family is stored and its sort is zero, so it is never
needed). From 0.4.0, when the major reduces to no constructor application
ι can use (`ctorPre`) and the
recursor has a K-flagged rule, **`Red.iotaK`** is tried (`iotaCtor`): a
failure inside it (a reject or a decline of the inner inference or
comparison) is no step; the budget or the depth running out still ends
the run. An ι whose certificate fails does not fire; the recursor is
then stuck (`Reduce.stuck?`) and a comparison that meets it declines.

Rules of `Rules.lean` not used here: `Red.iota` and `Red.iotaProp`
(subsumed, above), `Red.iotaNested` and its variants (nested blocks are
declined), `DefEq.lam` (`DefEq.lams` with `DefEqLams.inner` has its
premises), `DefEq.eta`, `DefEq.etaProp`, `DefEq.lamProp`,
`DefEq.lamConst`, `DefEq.appIn` and `DefEqIn`. Leaving out a rule only
makes the checker accept less.

**No transitivity.** The fragment's `DefEq` has no `trans` rule, and
none is used: the only chaining is reduce-then-continue (`DefEq.redL`,
on either side through `DefEq.symm`), as the rules allow. Nothing is
cached.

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
a decline at a stuck head (a rule this checker leaves out might still
reduce it), a reject at a rigid one. -/
def notA {α : Type} (env : CEnv) (e : Expr) (what : String) : CM α :=
  match stuck? env e with
  | some why => decline why
  | none => reject s!"expected {what}"

def isTypeForm : Expr → Bool
  | .sort _ => true
  | .pi .. => true
  | _ => false

/-- Is the constant an inductive type former whose block has one
constructor (the types where Lean's structure η and unit η apply)? An
accepted block's constructors are the specification's, derived from the
constructors' types; a declined block's are its record's. -/
def isOneCtorType (env : CEnv) (c : Name) : Bool :=
  match env.find? c with
  | some ⟨⟨_, _, .induct _ _ ctors _⟩, _, _⟩ => ctors.length == 1
  | some ⟨_, .assumedType oneCtor .., _⟩ => oneCtor
  | _ => false

/-- Is `e` headed by such a type former? -/
def headIsOneCtorType (env : CEnv) (e : Expr) : Bool :=
  match headOf e with
  | .const c _ => isOneCtorType env c
  | _ => false

/-- Is `e` headed by a constructor of such a type? -/
def headIsOneCtorCtor (env : CEnv) (e : Expr) : Bool :=
  match headOf e with
  | .const c _ =>
    match env.find? c with
    | some ⟨⟨_, _, .ctor I _ _⟩, _, _⟩ => isOneCtorType env I
    | some ⟨_, .assumedCtor I _, _⟩ => isOneCtorType env I
    | _ => false
  | _ => false

/-- One δ step at the head (`Red.delta` under `Red.appFn`); called only
where `deltaHead?` found a definition there. -/
def unfoldHead (env : CEnv) (e : Expr) : CM Expr := do
  match ← unfold? env e with
  | some e' => pure e'
  | none => decline "internal: no δ step at a definition's head"

/-- A stored recursor met at the head of a spine: the use's levels, the
stored constant, its telescope's shape and rules, and the arguments of
its whole telescope (`numParams + numMotives + numMinors + numIndices + 1`
of them, the major last). -/
structure RecUse where
  us : List Level
  ci : ConstInfo
  nP : Nat
  nMot : Nat
  nMin : Nat
  nI : Nat
  rules : List RecRule
  args : List Expr

/-- `Red.iotaStrict`'s case test, at the head and arguments of the
major's domain `dM`: a stored inductive family (`ConstKind.induct`) at as
many levels as it has parameters, applied to its parameters and indices,
whose type has that many syntactic Π binders, and whose specification's
sort is never `Prop` at the use (`1 ≤ sort`, by our level procedure). -/
def strictCaseAt (env : CEnv) : Expr → List Expr → Bool
  | .const I₀ ls₀, dargs =>
    match env.find? I₀ with
    | some ⟨ci₀@⟨_, _, .induct nP₀ nI₀ _ S₀⟩, _, _⟩ =>
      ls₀.length == ci₀.lparams.length && dargs.length == nP₀ + nI₀ &&
        ci₀.type.hasPis (nP₀ + nI₀) &&
        Checker.Level.le (.succ .zero) (S₀.sort.subst ci₀.lparams ls₀)
    | _ => false
  | _, _ => false

/-- `iotaCtor`'s tests on the major's reduct `mh margs`, before its slot
is computed, in their order: a constant head `cj.{usj}`, a rule of the
recursor for `cj` with no stored instantiation (`rl.inst = none`), `cj`
stored, at as many levels as it has parameters, applied to the
recursor's parameter count plus the rule's field count, its stored type
that long a syntactic Π telescope. `none`: the major is no constructor
application ι can use (proved-core's `CtorPre.find? = none`). -/
def ctorPre (env : CEnv) (u : RecUse) : Expr → List Expr → Option (RecRule × ConstInfo × List Level)
  | .const cj usj, margs => do
    let rl ← u.rules.find? (·.ctor == cj)
    guard rl.inst.isNone
    let en ← env.find? cj
    guard (usj.length == en.info.lparams.length)
    guard (margs.length == u.nP + rl.nfields)
    guard (en.info.type.hasPis (u.nP + rl.nfields))
    pure (rl, en.info, usj)
  | _, _ => none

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
      let tf ← whnf env n Γ (← infer env n Γ f)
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
    let s ← whnf env n Γ (← infer env n Γ A)
    match s with
    | .sort u => pure u
    | _ => notA env s "a type (a term whose type reduces to a sort)"

/-- The inferred types of a list of terms, in order (`Infer`, once
each). -/
def inferAll (env : CEnv) : Nat → List Expr → List Expr → CM (List Expr)
  | 0, _, _ => outOfDepth
  | _ + 1, _, [] => pure []
  | n + 1, Γ, a :: as => do pure ((← infer env n Γ a) :: (← inferAll env n Γ as))

/-- β, ζ and ι at the head, repeated (`Red.trans` of the steps
`headStep` takes, `Red.refl` when none applies). -/
def whnfCore (env : CEnv) : Nat → List Expr → Expr → CM Expr
  | 0, _, _ => outOfDepth
  | n + 1, Γ, e => do
    tick
    let (h, args) := spine e
    match ← headStep env n Γ h args with
    | some e' => whnfCore env n Γ e'
    | none => pure e

/-- One head step of the spine with head `h` and arguments `args`:
`Red.beta` at a λ head, `Red.zeta` at a `let` head, ι at a stored
recursor's head, each under `Red.appFn` for the arguments it does not
consume. `none` when no step applies. -/
def headStep (env : CEnv) : Nat → List Expr → Expr → List Expr → CM (Option Expr)
  | 0, _, _, _ => outOfDepth
  | _ + 1, _, .lam _ b, a :: rest => do
    -- `Red.beta`: `(fun A => b) a ↦ b.inst a`
    pure (some (Expr.mkAppN (← inst b a) rest))
  | _ + 1, _, .letE _ v b, args => do
    -- `Red.zeta`: `letE T v b ↦ b.inst v`
    pure (some (Expr.mkAppN (← inst b v) args))
  | n + 1, Γ, .const c us, args => iota env n Γ c us args
  | _ + 1, _, _, _ => pure none

/-- Full head reduction: `whnfCore`, then `Red.delta` at the head,
repeated. -/
def whnf (env : CEnv) : Nat → List Expr → Expr → CM Expr
  | 0, _, _ => outOfDepth
  | n + 1, Γ, e => do
    let e ← whnfCore env n Γ e
    match ← unfold? env e with
    | some e' => whnf env n Γ e'
    | none => pure e

/-- ι at the head `c.{us}` of a spine with arguments `allArgs`: when `c`
is a stored recursor (`ConstKind.recursor`) applied to at least its
whole telescope. -/
def iota (env : CEnv) : Nat → List Expr → Name → List Level → List Expr → CM (Option Expr)
  | 0, _, _, _, _ => outOfDepth
  | n + 1, Γ, c, us, allArgs =>
    match env.find? c with
    | some en => iotaRec env n Γ us en.info en.info.kind allArgs
    | none => pure none

/-- The recursor's telescope is the first
`numParams + numMotives + numMinors + numIndices + 1` arguments; the
step is taken on it, under `Red.appFn` for the arguments after it. -/
def iotaRec (env : CEnv) : Nat → List Expr → List Level → ConstInfo → ConstKind → List Expr →
    CM (Option Expr)
  | 0, _, _, _, _, _ => outOfDepth
  | n + 1, Γ, us, ci, .recursor nP nMot nMin nI rules, allArgs => do
    let total := nP + nMot + nMin + nI + 1
    if allArgs.length < total then return none
    let r ← iotaUse env n Γ ⟨us, ci, nP, nMot, nMin, nI, rules, allArgs.take total⟩
    pure (r.map (Expr.mkAppN · (allArgs.drop total)))
  | _ + 1, _, _, _, _, _ => pure none

/-- The premises `Red.iotaStrict` and `Red.iotaSlot` share up to the
major, in their order: the use's levels match the recursor's level
parameters, its stored type has the telescope's syntactic Π binders, and
the major reduces (`Red`, here `whnf`) to a spine. -/
def iotaUse (env : CEnv) : Nat → List Expr → RecUse → CM (Option Expr)
  | 0, _, _ => outOfDepth
  | n + 1, Γ, u => do
    unless u.us.length == u.ci.lparams.length do return none
    unless u.ci.type.hasPis (u.nP + u.nMot + u.nMin + u.nI + 1) do return none
    let major ← whnf env n Γ (u.args.getD (u.nP + u.nMot + u.nMin + u.nI) (.bvar 0))
    let (mh, margs) := spine major
    iotaCtor env n Γ u mh margs

/-- The major's reduct `mh margs`. When it is a constructor application
ι can use (`ctorPre`: `cj.{usj} margs`, a rule for `cj` with no stored
instantiation, `cj` stored at as many levels as it has parameters,
applied to the recursor's parameter count plus the rule's field count,
its stored type that long a syntactic Π telescope): the major's slot
located in the recursor's telescope (`Expr.piResidual` along the
arguments before the major is a Π), then `iotaSlot`.

Otherwise (0.4.0), when the recursor has a K-flagged rule (the first,
`rl`), **`Red.iotaK`**: the unreduced major's inferred type reduces
(`whnf`) to a constant applied to arguments, `I.{lsI} targs`; the
constructor `rl.ctor.{lsI}` at `targs`'s first `nP` arguments has an
inferred type definitionally `I.{lsI} targs` (`yes`); the reduct is the
rule's right-hand side at the use's levels, applied to the parameters,
motives and minors. A reject or a decline from that inference or
comparison is no step (`none`); the budget or the depth running out
still ends the run. -/
def iotaCtor (env : CEnv) : Nat → List Expr → RecUse → Expr → List Expr → CM (Option Expr)
  | 0, _, _, _, _ => outOfDepth
  | n + 1, Γ, u, mh, margs => do
    match ctorPre env u mh margs with
    | some (rl, cij, usj) =>
      let slot ← piResidual (← instL u.ci.lparams u.us u.ci.type) (u.args.take (u.nP + u.nMot + u.nMin + u.nI))
      iotaSlot env n Γ u cij usj margs rl slot
    | none =>
      let some rl := u.rules.find? (·.k) | return none
      let r ← attempt do
        let tM ← infer env n Γ (u.args.getD (u.nP + u.nMot + u.nMin + u.nI) (.bvar 0))
        let tM' ← whnf env n Γ tM
        match spine tM' with
        | (.const I lsI, targs) =>
          let tF ← infer env n Γ (Expr.mkAppN (.const rl.ctor lsI) (targs.take u.nP))
          match ← defEq env n Γ tF (Expr.mkAppN (.const I lsI) targs) false with
          | .yes => pure true
          | _ => pure false
        | _ => pure false
      match r with
      | .ok true =>
        -- the reduct with the fragment's own `Expr.instL` (unbudgeted), as proved-core 0.5.0 builds it
        pure (some (Expr.mkAppN (rl.rhs.instL u.ci.lparams u.us) (u.args.take (u.nP + u.nMot + u.nMin))))
      | .ok false => pure none
      | .error (.limit m) => throw (.limit m)
      | .error _ => pure none

/-- With the major's slot a Π with domain `dM`: **`Red.iotaStrict`**
when its case test holds of `dM` (`strictCaseAt`), else **`Red.iotaSlot`**
with its certificate on the constructor's telescope (`ctorCert`); then
the three comparisons both rules share, and the reduct both give: the
rule's right-hand side at the use's levels, applied to the parameters,
motives and minors, then to the constructor's fields. -/
def iotaSlot (env : CEnv) : Nat → List Expr → RecUse → ConstInfo → List Level → List Expr →
    RecRule → Option Expr → CM (Option Expr)
  | 0, _, _, _, _, _, _, _ => outOfDepth
  | n + 1, Γ, u, cij, usj, margs, rl, some (.pi dM _) => do
    unless strictCaseAt env (spine dM).1 (spine dM).2 do
      unless ← ctorCert env n Γ cij usj margs do return none
    unless ← threeComparisons env n Γ u cij usj margs do return none
    pure (some (Expr.mkAppN (← instL u.ci.lparams u.us rl.rhs)
      (u.args.take (u.nP + u.nMot + u.nMin) ++ margs.drop u.nP)))
  | _ + 1, _, _, _, _, _, _, _ => pure none

/-- `Red.iotaSlot`'s certificate on the constructor's telescope, in its
premise order: the domains the constructor's stored type gives its
arguments (`Expr.piDomains`), the arguments' inferred types (`Infer`),
each definitionally its domain (`DefEq`). A failure to infer is no
certificate (the budget running out still ends the run). -/
def ctorCert (env : CEnv) : Nat → List Expr → ConstInfo → List Level → List Expr → CM Bool
  | 0, _, _, _, _ => outOfDepth
  | n + 1, Γ, cij, usj, margs => do
    let some doms ← piDomains (← instL cij.lparams usj cij.type) margs | return false
    match ← attempt (inferAll env n Γ margs) with
    | .ok tys => defEqPairs env n Γ (tys.zip doms)
    | .error (.limit m) => throw (.limit m)
    | .error _ => pure false

/-- The three comparisons `Red.iotaStrict` and `Red.iotaSlot` share, in
their order: the
constructor's levels are the recursor's last ones (`Level.eqList`), its
parameters are definitionally the recursor's, and its residual type's
index expressions are definitionally the recursor's index arguments. -/
def threeComparisons (env : CEnv) : Nat → List Expr → RecUse → ConstInfo → List Level →
    List Expr → CM Bool
  | 0, _, _, _, _, _ => outOfDepth
  | n + 1, Γ, u, cij, usj, margs => do
    unless Checker.Level.eqList usj (u.us.drop (u.us.length - usj.length)) do return false
    unless ← defEqPairs env n Γ ((margs.take u.nP).zip (u.args.take u.nP)) do return false
    residualIdx env n Γ u (← piResidual (← instL cij.lparams usj cij.type) margs)

/-- The third comparison: the constructor's residual type
(`Expr.piResidual` along its arguments) is a constant applied to the
recursor's parameter count of arguments and then index expressions,
each definitionally the recursor's index argument. -/
def residualIdx (env : CEnv) : Nat → List Expr → RecUse → Option Expr → CM Bool
  | 0, _, _, _ => outOfDepth
  | n + 1, Γ, u, some residual => residualAt env n Γ u (spine residual).1 (spine residual).2
  | _ + 1, _, _, none => pure false

def residualAt (env : CEnv) : Nat → List Expr → RecUse → Expr → List Expr → CM Bool
  | 0, _, _, _, _ => outOfDepth
  | n + 1, Γ, u, .const _ _, rargs =>
    if rargs.length < u.nP then pure false
    else defEqPairs env n Γ ((rargs.drop u.nP).zip
      ((u.args.take (u.nP + u.nMot + u.nMin + u.nI)).drop (u.nP + u.nMot + u.nMin)))
  | _ + 1, _, _, _, _ => pure false

/-- Each pair definitionally equal (`DefEq`, once per pair), asked
speculatively: only `yes` counts. -/
def defEqPairs (env : CEnv) : Nat → List Expr → List (Expr × Expr) → CM Bool
  | 0, _, _ => outOfDepth
  | _ + 1, _, [] => pure true
  | n + 1, Γ, (a, b) :: ps => do
    match ← defEq env n Γ a b true with
    | .yes => defEqPairs env n Γ ps
    | _ => pure false

/-- A type with every Π binder at its head removed, reducing at each
step: what a function of that type finally returns. -/
def codomain (env : CEnv) : Nat → List Expr → Expr → CM Expr
  | 0, _, _ => outOfDepth
  | n + 1, Γ, e => do codomainOf env n Γ (← whnf env n Γ e)

def codomainOf (env : CEnv) : Nat → List Expr → Expr → CM Expr
  | 0, _, _ => outOfDepth
  | n + 1, Γ, .pi A B => codomain env n (A :: Γ) B
  | _ + 1, _, e => pure e

/-- **`DefEq env Γ a b`** (`Rules.lean`). With `spec` set the call is a
speculative one (lazy δ trying the arguments first, or an ι
certificate): only `yes` is used, so the decisive-failure checks are
skipped. -/
def defEq (env : CEnv) : Nat → List Expr → Expr → Expr → Bool → CM R
  | 0, _, _, _, _ => outOfDepth
  | n + 1, Γ, a, b, spec => do
    tick
    -- `DefEq.refl`
    if ← synEq a b then return .yes
    -- `DefEq.redL` with β, ζ and ι on the left, and through `DefEq.symm` on the right
    let a ← whnfCore env n Γ a
    let b ← whnfCore env n Γ b
    if ← synEq a b then return .yes
    match a, b with
    | .sort u, .sort v =>
      -- `DefEq.sort`; two sorts at unequal levels are never equal
      match Checker.Level.eqD u v with
      | some true => pure .yes
      | some false => pure .no
      | none => pure (.unk "levels: a comparison with more split parameters than the level procedure's cap")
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
      return .unk "η: a function compared with a term that is not a λ; η (DefEq.eta) is not used"
    | _, _ => pure ()
    let stuckWhy := stuck? env a <|> stuck? env b
    let (ha, as) := spine a
    let (hb, bs) := spine b
    let headsAgree := match ha, hb with
      | .bvar i, .bvar j => some (i == j)
      | .const c ls, .const c' ls' => if c == c' then Checker.Level.eqListD ls ls' else some false
      | _, _ => some false
    let some headsAgree := headsAgree |
      return .unk "levels: a comparison with more split parameters than the level procedure's cap"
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
(or `.refl`) while both are syntactic λs, else `DefEqLams.inner`. When
the nested comparison succeeds only by `leafCheck` (proof irrelevance at
the inner λs), that is a `DefEq`, not a `DefEqLams`, and this level is
then justified by `DefEqLams.inner`, whose typed premise `proofOrData`
has already established (see there). -/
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
type `Prop`)? Both proofs: equal only when their inferred types are
definitionally equal. **That comparison is a soundness premise, not a
guard: do not remove it to match the fragment's untyped
`DefEq.proofIrrel`.** When `lamBodies` compares two λ telescopes and an
inner level succeeds here, the `yes` is a `DefEq` (`proofIrrel`), and
nothing turns a `DefEq` into a `DefEqLams`; the outer level is then
justified only by `DefEqLams.inner`, whose premises are the bodies'
inferred types and their definitional equality, which is exactly what
this comparison computes. Data: not equal, unless their type has one
constructor (structure η or unit η, not rules of the fragment) or is
stuck. Undetermined: `unk`. -/
def proofOrData (env : CEnv) : Nat → List Expr → Expr → Expr → CM R
  | 0, _, _, _ => outOfDepth
  | n + 1, Γ, a, b => do
    let ta ← infer env n Γ a
    let ua ← sortOf env n Γ ta
    if Checker.Level.le (.succ .zero) ua then
      -- under a function type's Π binders the codomain decides: η with
      -- unit η equates two functions into a type with one constructor
      let tw ← codomain env n Γ ta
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
