/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core (2026-11-30): ι, the parts that need no
inference or comparison. Adapted from the small checker's
`checker/Checker/Typing.lean` at 0.3.2 (65a990d): `RecUse` (115-123),
`strictCaseAt` (130-138), and the order of the checks of `iotaRec`,
`iotaUse`, `iotaCtor`, `iotaSlot`, `ctorCert`, `threeComparisons`,
`residualAt` (260-361).
-/
import Fragment.Rules
import ProvedCore.Basics
import ProvedCore.Term
import ProvedCore.Lists
import ProvedCore.Env
import ProvedCore.LevelFacts

/-!
# ι: the bundles of the two rules, and the rules applied

The proved core fires ι by one of three rules of the fragment
(`Rules.lean`): **`Red.iotaStrict`** when the major's domain is a stored
family that is never `Prop` at the use, else **`Red.iotaSlot`**, which
certifies the constructor's telescope instead; and, since proved-core
0.5.0, **`Red.iotaK`** (ι by K, Lean's `to_cnstr_when_K`), which
`Typing.lean`'s `iotaCtor` takes only when the major's reduct is no
constructor application the first two rules can use (`CtorPre.find?`
gives `none`) and the recursor has a K-flagged rule. This file's bundles
serve the first two; `Red.iotaK` is
applied in `iotaCtor` itself. The first two take the major
*unreduced* in the recursor's spine and its reduction to a constructor
application as a premise (`Red env Γ (args.getD k (bvar 0)) major`), so
no congruence step on an argument is needed: the major's `whnf` is the
premise itself.

The premises are grouped into bundles, in the order 0.3.2 checks them:

* `RecUse` — the recursor at the head (`iotaRec`, `iotaUse` up to the
  major); built by `iotaUse` itself.
* `CtorUse` — the major's reduct, a constructor application, with its
  rule and the major's slot in the recursor's telescope (`iotaCtor`);
  built by `CtorPre.find?` from the major's reduction, which the caller
  (in the mutual block: `whnf`) supplies, then by `CtorPre.toUse` once
  `iotaSlot` has found the slot a Π.
* `StrictCase` — `Red.iotaStrict`'s case test on the slot's domain
  (`strictCaseAt`, by our capped `le`, as 0.3.2's Boolean `le`).
* `CtorCert` — `Red.iotaSlot`'s certificate on the constructor's
  telescope (`ctorCert`): needs `Infer` and `DefEq`, so built in the
  mutual block; `CtorCert.of_inferAll` takes their results.
* `ThreeCmp` — the three comparisons both rules share
  (`threeComparisons`, `residualAt`): needs `DefEq`, so built in the
  mutual block by `threeComparisons`, its third part by
  `ResidualOk.of_spine` in `residualAt`.

The run does not use `RecUse.mk?`, `CtorUse.find?` or `ThreeCmp.of_spine`.

`derRed_iotaSlot` and `derRed_iotaStrict` apply the rules to the
bundles; the `_all` forms add the arguments after the recursor's
telescope (`Red.appFn`, through `red_mkAppN`).
-/

namespace ProvedCore

open Fragment

/-! ## Lists -/

theorem getD_take {α : Type} (l : List α) {i n : Nat} (d : α) (h : i < n) :
    (l.take n).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, h]

theorem length_take_of_le' {α : Type} {l : List α} {n : Nat} (h : n ≤ l.length) :
    (l.take n).length = n := by
  rw [List.length_take]
  exact Nat.min_eq_left h

/-! ## The recursor at the head -/

/-- A stored recursor at the head of a spine (0.3.2's `RecUse`), with the
premises `Red.iotaSlot` and `Red.iotaStrict` state of it before the
major: the constant stored as a recursor with this telescope shape and
these rules, the use at as many levels as it has level parameters, the
arguments of its whole telescope (the major last), and its stored type
that many syntactic Π binders long. -/
structure RecUse (env : Env) (c : Name) (us : List Level) where
  ci : ConstInfo
  nP : Nat
  nMot : Nat
  nMin : Nat
  nI : Nat
  rules : List RecRule
  args : List Expr
  hfind : env.find? c = some ci
  hkind : ci.kind = .recursor nP nMot nMin nI rules
  hus : us.length = ci.lparams.length
  hlen : args.length = nP + nMot + nMin + nI + 1
  hpis : ci.type.hasPis (nP + nMot + nMin + nI + 1) = true

/-- The length of the recursor's telescope. -/
abbrev RecUse.total {env : Env} {c : Name} {us : List Level} (u : RecUse env c us) : Nat :=
  u.nP + u.nMot + u.nMin + u.nI + 1

/-- The major's position in the telescope. -/
abbrev RecUse.kMaj {env : Env} {c : Name} {us : List Level} (u : RecUse env c us) : Nat :=
  u.nP + u.nMot + u.nMin + u.nI

/-- The major premise, as the rules read it. -/
abbrev RecUse.major {env : Env} {c : Name} {us : List Level} (u : RecUse env c us) : Expr :=
  u.args.getD (u.nP + u.nMot + u.nMin + u.nI) (.bvar 0)

/-- 0.3.2's `iotaRec` and the first two tests of `iotaUse`, in their
order: the constant stored as a recursor, applied to at least its whole
telescope (the first `total` arguments are the telescope); the use's
level count; the stored type's Π binders. `none`: ι does not fire. -/
def RecUse.mk? {env : Env} {c : Name} (us : List Level) (ci : ConstInfo)
    (hfind : env.find? c = some ci) (allArgs : List Expr) :
    Option {u : RecUse env c us // u.args = allArgs.take u.total} :=
  match hk : ci.kind with
  | .recursor nP nMot nMin nI rules =>
    if hl : nP + nMot + nMin + nI + 1 ≤ allArgs.length then
      if hus : us.length = ci.lparams.length then
        if hp : ci.type.hasPis (nP + nMot + nMin + nI + 1) = true then
          some ⟨⟨ci, nP, nMot, nMin, nI, rules, allArgs.take (nP + nMot + nMin + nI + 1), hfind, hk,
            hus, length_take_of_le' hl, hp⟩, rfl⟩
        else none
      else none
    else none
  | .defn _ => none
  | .induct _ _ _ _ => none
  | .ctor _ _ _ => none
  | .assumed => none

/-! ## The major's reduct, a constructor application -/

/-- The premises on the major's reduct, in 0.3.2's order (`iotaCtor`):
the major reduces (`Red`, at every oracle) to `cj.{usj} margs`; a rule
of the recursor for `cj` with no stored instantiation; `cj` stored, at
as many levels as it has level parameters, applied to the recursor's
parameter count plus the rule's field count, its stored type that long a
syntactic Π telescope; and the major's slot in the recursor's telescope
(`Expr.piResidual` along the arguments before the major) a Π with domain
`dM`. -/
structure CtorUse (env : Env) (Γ : List Expr) {c : Name} {us : List Level}
    (u : RecUse env c us) where
  major : Expr
  cj : Name
  usj : List Level
  margs : List Expr
  rl : RecRule
  cij : ConstInfo
  dM : Expr
  bM : Expr
  hred : DerRed env Γ (u.args.getD (u.nP + u.nMot + u.nMin + u.nI) (.bvar 0)) major
  hmaj : major = Expr.mkAppN (.const cj usj) margs
  hrl : rl ∈ u.rules
  hctor : rl.ctor = cj
  hinst : rl.inst = none
  hfind : env.find? cj = some cij
  husj : usj.length = cij.lparams.length
  hmlen : margs.length = u.nP + rl.nfields
  hpis : cij.type.hasPis (u.nP + rl.nfields) = true
  hslot : Expr.piResidual (u.ci.type.instL u.ci.lparams us)
    (u.args.take (u.nP + u.nMot + u.nMin + u.nI)) = some (.pi dM bM)

/-- The rule for a constructor: `List.find?` with the facts. -/
def findRule (rules : List RecRule) (cj : Name) : Option {rl : RecRule // rl ∈ rules ∧ rl.ctor = cj} :=
  match hf : rules.find? (fun r => decide (r.ctor = cj)) with
  | some rl => some ⟨rl, List.mem_of_find?_eq_some hf, by
      have hp := List.find?_some hf
      exact of_decide_eq_true hp⟩
  | none => none

/-- 0.3.2's `iotaCtor` (and the slot test that opens its `iotaSlot`), in
their order, given the major's reduct `major` with its reduction (the
caller's `whnf` of `u.major`). `none`: ι does not fire. Ticks: the
level instantiation of the recursor's type and the walk along its
telescope (`Term.instL`, `Term.piResidual`). -/
def CtorUse.find? (E : PEnv) (Γ : List Expr) {c : Name} {us : List Level} (u : RecUse E.env c us)
    (major : Expr) (hred : DerRed E.env Γ (u.args.getD (u.nP + u.nMot + u.nMin + u.nI) (.bvar 0)) major) :
    CM (Option (CtorUse E.env Γ u)) :=
  match hs : spine major with
  | (.const cj usj, margs) =>
    match findRule u.rules cj with
    | none => pure none
    | some ⟨rl, hrl, hctor⟩ =>
      match hi : rl.inst with
      | some _ => pure none
      | none =>
        match E.find? cj with
        | none => pure none
        | some ⟨en, hen⟩ =>
          if h1 : usj.length = en.info.lparams.length then
            if h2 : margs.length = u.nP + rl.nfields then
              if h3 : en.info.type.hasPis (u.nP + rl.nfields) = true then do
                let ⟨T, hT⟩ ← instL u.ci.lparams us u.ci.type
                let r ← piResidual T (u.args.take (u.nP + u.nMot + u.nMin + u.nI))
                match hp : r.1 with
                | some (.pi dM bM) =>
                  pure (some ⟨major, cj, usj, margs, rl, en.info, dM, bM, hred, eq_of_spine hs, hrl,
                    hctor, hi, hen, h1, h2, h3, by rw [← hT, ← r.2]; exact hp⟩)
                | _ => pure none
              else pure none
            else pure none
          else pure none
  | _ => pure none

/-- What `iotaCtor`'s checks give before its slot is looked at: the
premises of `CtorUse` except the slot's shape, and the slot itself
(`Expr.piResidual` along the arguments before the major), computed. The
caller (`iotaSlot` in the mutual block) tests its shape after its own
depth test, as 0.3.2's `iotaSlot` does. -/
structure CtorPre (env : Env) (Γ : List Expr) {c : Name} {us : List Level}
    (u : RecUse env c us) where
  major : Expr
  cj : Name
  usj : List Level
  margs : List Expr
  rl : RecRule
  cij : ConstInfo
  slot : Option Expr
  hred : DerRed env Γ (u.args.getD (u.nP + u.nMot + u.nMin + u.nI) (.bvar 0)) major
  hmaj : major = Expr.mkAppN (.const cj usj) margs
  hrl : rl ∈ u.rules
  hctor : rl.ctor = cj
  hinst : rl.inst = none
  hfind : env.find? cj = some cij
  husj : usj.length = cij.lparams.length
  hmlen : margs.length = u.nP + rl.nfields
  hpis : cij.type.hasPis (u.nP + rl.nfields) = true
  hslot : slot = Expr.piResidual (u.ci.type.instL u.ci.lparams us)
    (u.args.take (u.nP + u.nMot + u.nMin + u.nI))

/-- 0.3.2's `iotaCtor` up to its call of `iotaSlot`, in its order: the
same tests as `CtorUse.find?`, and the slot computed but its shape not
tested. `none`: ι does not fire. -/
def CtorPre.find? (E : PEnv) (Γ : List Expr) {c : Name} {us : List Level} (u : RecUse E.env c us)
    (major : Expr) (hred : DerRed E.env Γ (u.args.getD (u.nP + u.nMot + u.nMin + u.nI) (.bvar 0)) major) :
    CM (Option (CtorPre E.env Γ u)) :=
  match hs : spine major with
  | (.const cj usj, margs) =>
    match findRule u.rules cj with
    | none => pure none
    | some ⟨rl, hrl, hctor⟩ =>
      match hi : rl.inst with
      | some _ => pure none
      | none =>
        match E.find? cj with
        | none => pure none
        | some ⟨en, hen⟩ =>
          if h1 : usj.length = en.info.lparams.length then
            if h2 : margs.length = u.nP + rl.nfields then
              if h3 : en.info.type.hasPis (u.nP + rl.nfields) = true then do
                let ⟨T, hT⟩ ← instL u.ci.lparams us u.ci.type
                let r ← piResidual T (u.args.take (u.nP + u.nMot + u.nMin + u.nI))
                pure (some ⟨major, cj, usj, margs, rl, en.info, r.1, hred, eq_of_spine hs, hrl,
                  hctor, hi, hen, h1, h2, h3, by rw [← hT]; exact r.2⟩)
              else pure none
            else pure none
          else pure none
  | _ => pure none

/-- The slot a Π: the `CtorUse` of both rules. -/
def CtorPre.toUse {env : Env} {Γ : List Expr} {c : Name} {us : List Level} {u : RecUse env c us}
    (p : CtorPre env Γ u) (dM bM : Expr) (h : p.slot = some (.pi dM bM)) : CtorUse env Γ u :=
  ⟨p.major, p.cj, p.usj, p.margs, p.rl, p.cij, dM, bM, p.hred, p.hmaj, p.hrl, p.hctor, p.hinst,
    p.hfind, p.husj, p.hmlen, p.hpis, by rw [← p.hslot]; exact h⟩

/-! ## `Red.iotaStrict`'s case test -/

/-- The major's domain `dM` is a stored inductive family at as many
levels as it has level parameters, applied to its parameters and
indices, its stored type that many syntactic Π binders long, and its
specification's sort never `Prop` at the use (our `le`, a `true` of
which is the oracle's at every oracle). -/
def StrictCase (env : Env) (dM : Expr) : Prop :=
  ∃ (I₀ : Name) (ls₀ : List Level) (dargs : List Expr) (ci₀ : ConstInfo) (nP₀ nI₀ : Nat)
    (cs₀ : List Name) (S₀ : IndSpec),
    dM = Expr.mkAppN (.const I₀ ls₀) dargs ∧ env.find? I₀ = some ci₀ ∧
    ci₀.kind = .induct nP₀ nI₀ cs₀ S₀ ∧ ls₀.length = ci₀.lparams.length ∧
    dargs.length = nP₀ + nI₀ ∧ ci₀.type.hasPis (nP₀ + nI₀) = true ∧
    ProvedCore.Level.le (.succ .zero) (S₀.sort.subst ci₀.lparams ls₀) = true

/-- 0.3.2's `strictCaseAt` on `spine dM`, its tests in its order, the
level test by the capped `leC` (0.3.2's Boolean `le`: false above the
cap, so the slot route is taken there, as in 0.3.2). -/
def strictCaseAt (E : PEnv) (dM : Expr) : Option (PLift (StrictCase E.env dM)) :=
  match hs : spine dM with
  | (.const I₀ ls₀, dargs) =>
    match E.find? I₀ with
    | none => none
    | some ⟨en, hen⟩ =>
      match hk : en.info.kind with
      | .induct nP₀ nI₀ cs₀ S₀ =>
        if h : ls₀.length = en.info.lparams.length ∧ dargs.length = nP₀ + nI₀ ∧
            en.info.type.hasPis (nP₀ + nI₀) = true ∧
            ProvedCore.Level.leC (.succ .zero) (S₀.sort.subst en.info.lparams ls₀) = true then
          some ⟨⟨I₀, ls₀, dargs, en.info, nP₀, nI₀, cs₀, S₀, eq_of_spine hs, hen, hk, h.1, h.2.1,
            h.2.2.1, LevelFacts.leC_sound h.2.2.2⟩⟩
        else none
      | .defn _ => none
      | .ctor _ _ _ => none
      | .recursor _ _ _ _ _ => none
      | .assumed => none
  | _ => none

/-! ## `Red.iotaSlot`'s certificate on the constructor's telescope -/

/-- The constructor's telescope certificate of `Red.iotaSlot`: the
domains its stored type gives the arguments, the arguments' inferred
types, each definitionally its domain (the oracle outermost). -/
def CtorCert (env : Env) (Γ : List Expr) (cij : ConstInfo) (usj : List Level) (margs : List Expr) :
    Prop :=
  ∃ doms' tys' : List Expr,
    Expr.piDomains (cij.type.instL cij.lparams usj) margs = some doms' ∧
    tys'.length = doms'.length ∧
    (∀ o : LevelOracle, ∀ p ∈ margs.zip tys', @Infer o env Γ p.1 p.2) ∧
    (∀ o : LevelOracle, ∀ p ∈ tys'.zip doms', @DefEq o env Γ p.1 p.2)

/-- The certificate from what 0.3.2's `ctorCert` computes: the domains
(`Term.piDomains` of `Term.instL`), `inferAll`'s types (as long as the
arguments, inferred along the zip) and `defEqPairs` on `tys.zip doms`. -/
theorem CtorCert.of_inferAll {env : Env} {Γ : List Expr} {cij : ConstInfo} {usj : List Level}
    {margs doms tys : List Expr}
    (hd : Expr.piDomains (cij.type.instL cij.lparams usj) margs = some doms)
    (htl : tys.length = margs.length)
    (hi : ∀ o : LevelOracle, ∀ p ∈ margs.zip tys, @Infer o env Γ p.1 p.2)
    (he : ∀ o : LevelOracle, ∀ p ∈ tys.zip doms, @DefEq o env Γ p.1 p.2) :
    CtorCert env Γ cij usj margs :=
  ⟨doms, tys, hd, by rw [htl, Expr.length_of_piDomains hd], hi, he⟩

/-- The constructor's domains, as `ctorCert` computes them: its stored
type at the constructor's levels, walked along its arguments. -/
def ctorDomains (cij : ConstInfo) (usj : List Level) (margs : List Expr) :
    CM {r : Option (List Expr) // r = Expr.piDomains (cij.type.instL cij.lparams usj) margs} := do
  let ⟨T, hT⟩ ← instL cij.lparams usj cij.type
  let ⟨r, hr⟩ ← piDomains T margs
  pure ⟨r, by rw [hr, hT]⟩

/-! ## The three comparisons -/

/-- The three comparisons `Red.iotaSlot` and `Red.iotaStrict` share,
in their order: the constructor's levels are the recursor's last ones
(our `eqList`, a `true` of which is the oracle's), its parameters are
definitionally the recursor's, and its residual type, a constant applied
to the parameter count of arguments and then index expressions, has
those definitionally the recursor's index arguments. -/
structure ThreeCmp (env : Env) (Γ : List Expr) {c : Name} {us : List Level} (u : RecUse env c us)
    (cij : ConstInfo) (usj : List Level) (margs : List Expr) : Prop where
  hlev : ProvedCore.Level.eqList usj (us.drop (us.length - usj.length)) = true
  hpar : ∀ o : LevelOracle, ∀ p ∈ (margs.take u.nP).zip (u.args.take u.nP), @DefEq o env Γ p.1 p.2
  hres : ∃ (residual : Expr) (I : Name) (lsI : List Level) (rps ridx : List Expr),
    Expr.piResidual (cij.type.instL cij.lparams usj) margs = some residual ∧
    residual = Expr.mkAppN (.const I lsI) (rps ++ ridx) ∧ rps.length = u.nP ∧
    ∀ o : LevelOracle, ∀ p ∈ ridx.zip ((u.args.take (u.nP + u.nMot + u.nMin + u.nI)).drop
      (u.nP + u.nMot + u.nMin)), @DefEq o env Γ p.1 p.2

/-- The third comparison (`ThreeCmp.hres`): the constructor's residual
type, a constant applied to the recursor's parameter count of arguments
and then index expressions, each definitionally the recursor's index
argument. -/
abbrev ResidualOk (env : Env) (Γ : List Expr) {c : Name} {us : List Level} (u : RecUse env c us)
    (cij : ConstInfo) (usj : List Level) (margs : List Expr) : Prop :=
  ∃ (residual : Expr) (I : Name) (lsI : List Level) (rps ridx : List Expr),
    Expr.piResidual (cij.type.instL cij.lparams usj) margs = some residual ∧
    residual = Expr.mkAppN (.const I lsI) (rps ++ ridx) ∧ rps.length = u.nP ∧
    ∀ o : LevelOracle, ∀ p ∈ ridx.zip ((u.args.take (u.nP + u.nMot + u.nMin + u.nI)).drop
      (u.nP + u.nMot + u.nMin)), @DefEq o env Γ p.1 p.2

/-- The third comparison from what 0.3.2's `residualAt` computes: the
residual's spine a constant applied to at least the parameter count of
arguments, and `defEqPairs` on those after the parameters. -/
theorem ResidualOk.of_spine {env : Env} {Γ : List Expr} {c : Name} {us : List Level}
    {u : RecUse env c us} {cij : ConstInfo} {usj : List Level} {margs : List Expr}
    {residual : Expr} {I : Name} {lsI : List Level} {rargs : List Expr}
    (hres : Expr.piResidual (cij.type.instL cij.lparams usj) margs = some residual)
    (hs : spine residual = (.const I lsI, rargs)) (hn : u.nP ≤ rargs.length)
    (hidx : ∀ o : LevelOracle, ∀ p ∈ (rargs.drop u.nP).zip ((u.args.take (u.nP + u.nMot + u.nMin + u.nI)).drop
      (u.nP + u.nMot + u.nMin)), @DefEq o env Γ p.1 p.2) :
    ResidualOk env Γ u cij usj margs :=
  ⟨residual, I, lsI, rargs.take u.nP, rargs.drop u.nP, hres,
    by rw [List.take_append_drop]; exact eq_of_spine hs, length_take_of_le' hn, hidx⟩

/-- The constructor's residual type, as `threeComparisons` computes it. -/
def ctorResidual (cij : ConstInfo) (usj : List Level) (margs : List Expr) :
    CM {r : Option Expr // r = Expr.piResidual (cij.type.instL cij.lparams usj) margs} := do
  let ⟨T, hT⟩ ← instL cij.lparams usj cij.type
  let ⟨r, hr⟩ ← piResidual T margs
  pure ⟨r, by rw [hr, hT]⟩

/-- The three comparisons from what 0.3.2's `threeComparisons` and
`residualAt` compute: the capped `eqListC` (0.3.2's Boolean `eqList`),
`defEqPairs` on the parameters, the residual (`ctorResidual`) whose
spine is a constant applied to at least the parameter count of
arguments, and `defEqPairs` on the arguments after the parameters
against the recursor's index arguments. -/
theorem ThreeCmp.of_spine {env : Env} {Γ : List Expr} {c : Name} {us : List Level}
    {u : RecUse env c us} {cij : ConstInfo} {usj : List Level} {margs : List Expr}
    {residual : Expr} {I : Name} {lsI : List Level} {rargs : List Expr}
    (hlev : ProvedCore.Level.eqListC usj (us.drop (us.length - usj.length)) = true)
    (hpar : ∀ o : LevelOracle, ∀ p ∈ (margs.take u.nP).zip (u.args.take u.nP), @DefEq o env Γ p.1 p.2)
    (hres : Expr.piResidual (cij.type.instL cij.lparams usj) margs = some residual)
    (hs : spine residual = (.const I lsI, rargs)) (hn : u.nP ≤ rargs.length)
    (hidx : ∀ o : LevelOracle, ∀ p ∈ (rargs.drop u.nP).zip ((u.args.take (u.nP + u.nMot + u.nMin + u.nI)).drop
      (u.nP + u.nMot + u.nMin)), @DefEq o env Γ p.1 p.2) :
    ThreeCmp env Γ u cij usj margs :=
  ⟨LevelFacts.eqListC_sound hlev, hpar,
    ⟨residual, I, lsI, rargs.take u.nP, rargs.drop u.nP, hres,
      by rw [List.take_append_drop]; exact eq_of_spine hs, length_take_of_le' hn, hidx⟩⟩

/-! ## The rules applied -/

/-- The reduct both rules give: the rule's right-hand side at the use's
levels, applied to the parameters, motives and minors, then to the
constructor's fields. -/
abbrev iotaReductOf {env : Env} {Γ : List Expr} {c : Name} {us : List Level} (u : RecUse env c us)
    (m : CtorUse env Γ u) : Expr :=
  Expr.mkAppN (m.rl.rhs.instL u.ci.lparams us)
    (u.args.take (u.nP + u.nMot + u.nMin) ++ m.margs.drop u.nP)

/-- The reduct, computed (`Term.instL`, ticking). -/
def iotaReduct {env : Env} {Γ : List Expr} {c : Name} {us : List Level} (u : RecUse env c us)
    (m : CtorUse env Γ u) : CM {r : Expr // r = iotaReductOf u m} := do
  let ⟨rhs, h⟩ ← instL u.ci.lparams us m.rl.rhs
  pure ⟨Expr.mkAppN rhs (u.args.take (u.nP + u.nMot + u.nMin) ++ m.margs.drop u.nP), by rw [h]⟩

/-- **`Red.iotaSlot`**, at every oracle, from the bundles. -/
theorem derRed_iotaSlot {env : Env} {Γ : List Expr} {c : Name} {us : List Level}
    (u : RecUse env c us) (m : CtorUse env Γ u) (hcert : CtorCert env Γ m.cij m.usj m.margs)
    (h3 : ThreeCmp env Γ u m.cij m.usj m.margs) :
    DerRed env Γ (Expr.mkAppN (.const c us) u.args)
      (Expr.mkAppN (m.rl.rhs.instL u.ci.lparams us)
        (u.args.take (u.nP + u.nMot + u.nMin) ++ m.margs.drop u.nP)) := by
  intro o
  letI := o
  obtain ⟨doms', tys', hd, htl, hi, he⟩ := hcert
  obtain ⟨residual, I, lsI, rps, ridx, hr, hre, hrl, hidx⟩ := h3.hres
  exact Red.iotaSlot u.hfind u.hkind u.hus u.hlen u.hpis (m.hred o) m.hmaj m.hrl m.hctor m.hinst
    m.hfind m.husj m.hmlen m.hpis m.hslot hd htl (hi o) (he o)
    (LevelFacts.eqList_oracle h3.hlev) (h3.hpar o) hr hre hrl (hidx o)

/-- **`Red.iotaStrict`**, at every oracle, from the bundles. -/
theorem derRed_iotaStrict {env : Env} {Γ : List Expr} {c : Name} {us : List Level}
    (u : RecUse env c us) (m : CtorUse env Γ u) (hsc : StrictCase env m.dM)
    (h3 : ThreeCmp env Γ u m.cij m.usj m.margs) :
    DerRed env Γ (Expr.mkAppN (.const c us) u.args)
      (Expr.mkAppN (m.rl.rhs.instL u.ci.lparams us)
        (u.args.take (u.nP + u.nMot + u.nMin) ++ m.margs.drop u.nP)) := by
  intro o
  letI := o
  obtain ⟨I₀, ls₀, dargs, ci₀, nP₀, nI₀, cs₀, S₀, hdM, hf₀, hk₀, hl₀, hd₀, hp₀, hle⟩ := hsc
  obtain ⟨residual, I, lsI, rps, ridx, hr, hre, hrl, hidx⟩ := h3.hres
  exact Red.iotaStrict u.hfind u.hkind u.hus u.hlen u.hpis (m.hred o) m.hmaj m.hrl m.hctor m.hinst
    m.hfind m.husj m.hmlen m.hpis m.hslot hdM hf₀ hk₀ hl₀ hd₀ hp₀ (LevelFacts.oracle_le hle)
    (LevelFacts.eqList_oracle h3.hlev) (h3.hpar o) hr hre hrl (hidx o)

/-- Arguments after a reduced spine (`Red.appFn`, through `red_mkAppN`). -/
theorem derRed_extra {env : Env} {Γ : List Expr} {f r : Expr} {args : List Expr}
    (h : DerRed env Γ (Expr.mkAppN f args) r) (extra : List Expr) :
    DerRed env Γ (Expr.mkAppN f (args ++ extra)) (Expr.mkAppN r extra) := by
  intro o
  letI := o
  rw [Expr.mkAppN_append]
  exact red_mkAppN extra (h o)

/-- A spine at least as long as the telescope: the telescope's
arguments, then the rest. -/
theorem RecUse.append_drop {env : Env} {c : Name} {us : List Level} {u : RecUse env c us}
    {allArgs : List Expr} (hargs : u.args = allArgs.take u.total) :
    u.args ++ allArgs.drop u.total = allArgs := by
  rw [hargs]
  exact List.take_append_drop _ _

/-- `Red.iotaSlot` on the whole spine (0.3.2's `iotaRec`): the
telescope reduced, the arguments after it carried. -/
theorem derRed_iotaSlot_all {env : Env} {Γ : List Expr} {c : Name} {us : List Level}
    (u : RecUse env c us) (allArgs : List Expr) (hargs : u.args = allArgs.take u.total)
    (m : CtorUse env Γ u) (hcert : CtorCert env Γ m.cij m.usj m.margs)
    (h3 : ThreeCmp env Γ u m.cij m.usj m.margs) :
    DerRed env Γ (Expr.mkAppN (.const c us) allArgs)
      (Expr.mkAppN
        (Expr.mkAppN (m.rl.rhs.instL u.ci.lparams us)
          (u.args.take (u.nP + u.nMot + u.nMin) ++ m.margs.drop u.nP))
        (allArgs.drop (u.nP + u.nMot + u.nMin + u.nI + 1))) := by
  have h := derRed_extra (derRed_iotaSlot u m hcert h3) (allArgs.drop u.total)
  rw [RecUse.append_drop hargs] at h
  exact h

/-- `Red.iotaStrict` on the whole spine (0.3.2's `iotaRec`). -/
theorem derRed_iotaStrict_all {env : Env} {Γ : List Expr} {c : Name} {us : List Level}
    (u : RecUse env c us) (allArgs : List Expr) (hargs : u.args = allArgs.take u.total)
    (m : CtorUse env Γ u) (hsc : StrictCase env m.dM)
    (h3 : ThreeCmp env Γ u m.cij m.usj m.margs) :
    DerRed env Γ (Expr.mkAppN (.const c us) allArgs)
      (Expr.mkAppN
        (Expr.mkAppN (m.rl.rhs.instL u.ci.lparams us)
          (u.args.take (u.nP + u.nMot + u.nMin) ++ m.margs.drop u.nP))
        (allArgs.drop (u.nP + u.nMot + u.nMin + u.nI + 1))) := by
  have h := derRed_extra (derRed_iotaStrict u m hsc h3) (allArgs.drop u.total)
  rw [RecUse.append_drop hargs] at h
  exact h

end ProvedCore
