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

The run does not use `ThreeCmp.of_spine`.

(0.8.0) The arguments, the recursor's type and its rules' right-hand sides
are held as the core's terms (`Tm`); every premise is about con-leche's
terms of them.

`derRed_iotaSlot` and `derRed_iotaStrict` apply the rules to the
bundles; the `_all` forms add the arguments after the recursor's
telescope (`Red.appFn`, through `red_mkAppN`).
-/

namespace ProvedCore

open Fragment hiding Infer Red DefEq DefEqLams DefEqIn
open Sw

variable [Switch]

variable {E : Env}

/-! ## Lists -/

omit [Switch] in
theorem getD_take {α : Type} (l : List α) {i n : Nat} (d : α) (h : i < n) :
    (l.take n).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, h]

omit [Switch] in
theorem length_take_of_le' {α : Type} {l : List α} {n : Nat} (h : n ≤ l.length) :
    (l.take n).length = n := by
  rw [List.length_take]
  exact Nat.min_eq_left h

omit [Switch] in
theorem getD_map_toExpr (l : List Tm) (i : Nat) (d : Tm) :
    (l.map Tm.toExpr).getD i d.toExpr = (l.getD i d).toExpr := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

/-! ## The recursor at the head -/

/-- A stored recursor at the head of a spine (0.3.2's `RecUse`), with the
premises `Red.iotaSlot` and `Red.iotaStrict` state of it before the
major: the constant stored as a recursor with this telescope shape and
these rules, the use at as many levels as it has level parameters, the
arguments of its whole telescope (the major last), and its stored type
that many syntactic Π binders long. -/
structure RecUse (env : Env) (c : Name) (us : List Lev) where
  ci : ConstInfo
  nP : Nat
  nMot : Nat
  nMin : Nat
  nI : Nat
  rules : List TRule
  args : List Tm
  ety : Tm
  hety : ety.toExpr = ci.type
  hfind : env.find? c = some ci
  hkind : ci.kind = .recursor nP nMot nMin nI (rules.map TRule.rule)
  hus : us.length = ci.lparams.length
  hlen : args.length = nP + nMot + nMin + nI + 1
  hpis : ci.type.hasPis (nP + nMot + nMin + nI + 1) = true

/-- The length of the recursor's telescope. -/
abbrev RecUse.total {env : Env} {c : Name} {us : List Lev} (u : RecUse env c us) : Nat :=
  u.nP + u.nMot + u.nMin + u.nI + 1

/-- The major's position in the telescope. -/
abbrev RecUse.kMaj {env : Env} {c : Name} {us : List Lev} (u : RecUse env c us) : Nat :=
  u.nP + u.nMot + u.nMin + u.nI

/-- The major premise, as the rules read it. -/
abbrev RecUse.major {env : Env} {c : Name} {us : List Lev} (u : RecUse env c us) : Tm :=
  u.args.getD (u.nP + u.nMot + u.nMin + u.nI) (.bvar 0)

/-! ## The major's reduct, a constructor application -/

/-- The premises on the major's reduct, in 0.3.2's order (`iotaCtor`):
the major reduces (`Red`, at every oracle) to `cj.{usj} margs`; a rule
of the recursor for `cj` with no stored instantiation; `cj` stored, at
as many levels as it has level parameters, applied to the recursor's
parameter count plus the rule's field count, its stored type that long a
syntactic Π telescope; and the major's slot in the recursor's telescope
(`Expr.piResidual` along the arguments before the major) a Π with domain
`dM`. -/
structure CtorUse (env : Env) (Γ : Ctx) {c : Name} {us : List Lev}
    (u : RecUse env c us) where
  major : Tm
  cj : Name
  usj : List Lev
  margs : List Tm
  rl : TRule
  cij : ConstInfo
  cty : Tm
  hcty : cty.toExpr = cij.type
  dM : Tm
  bM : Tm
  hred : TRed env Γ (u.args.getD (u.nP + u.nMot + u.nMin + u.nI) (.bvar 0)) major
  hmaj : major = Tm.mkAppN (.const cj usj) margs
  hrl : rl ∈ u.rules
  hctor : rl.rule.ctor = cj
  hinst : rl.rule.inst = none
  hfind : env.find? cj = some cij
  husj : usj.length = cij.lparams.length
  hmlen : margs.length = u.nP + rl.rule.nfields
  hpis : cij.type.hasPis (u.nP + rl.rule.nfields) = true
  hslot : Expr.piResidual (u.ci.type.instL u.ci.lparams (lvs us))
    ((u.args.take (u.nP + u.nMot + u.nMin + u.nI)).map Tm.toExpr) = some (.pi dM.toExpr bM.toExpr)

/-- The rule for a constructor: `List.find?` with the facts. -/
def findRule (rules : List TRule) (cj : Name) : Option {rl : TRule // rl ∈ rules ∧ rl.rule.ctor = cj} :=
  match hf : rules.find? (fun r => decide (r.rule.ctor = cj)) with
  | some rl => some ⟨rl, List.mem_of_find?_eq_some hf, by
      have hp := List.find?_some hf
      exact of_decide_eq_true hp⟩
  | none => none

/-- What `iotaCtor`'s checks give before its slot is looked at: the
premises of `CtorUse` except the slot's shape, and the slot itself
(`Expr.piResidual` along the arguments before the major), computed. The
caller (`iotaSlot` in the mutual block) tests its shape after its own
depth test, as 0.3.2's `iotaSlot` does. -/
structure CtorPre (env : Env) (Γ : Ctx) {c : Name} {us : List Lev}
    (u : RecUse env c us) where
  major : Tm
  cj : Name
  usj : List Lev
  margs : List Tm
  rl : TRule
  cij : ConstInfo
  cty : Tm
  hcty : cty.toExpr = cij.type
  slot : Option Tm
  hred : TRed env Γ (u.args.getD (u.nP + u.nMot + u.nMin + u.nI) (.bvar 0)) major
  hmaj : major = Tm.mkAppN (.const cj usj) margs
  hrl : rl ∈ u.rules
  hctor : rl.rule.ctor = cj
  hinst : rl.rule.inst = none
  hfind : env.find? cj = some cij
  husj : usj.length = cij.lparams.length
  hmlen : margs.length = u.nP + rl.rule.nfields
  hpis : cij.type.hasPis (u.nP + rl.rule.nfields) = true
  hslot : slot.map Tm.toExpr = Expr.piResidual (u.ci.type.instL u.ci.lparams (lvs us))
    ((u.args.take (u.nP + u.nMot + u.nMin + u.nI)).map Tm.toExpr)

/-- 0.3.2's `iotaCtor` up to its call of `iotaSlot`, in its order: the
same tests as `CtorUse.find?`, and the slot computed but its shape not
tested. `none`: ι does not fire. -/
def CtorPre.find? (E : PEnv) (Γ : Ctx) {c : Name} {us : List Lev} (u : RecUse E.env c us)
    (major : Tm) (hred : TRed E.env Γ (u.args.getD (u.nP + u.nMot + u.nMin + u.nI) (.bvar 0)) major) :
    CM E.env (Option (CtorPre E.env Γ u)) :=
  match hs : Tm.spine major with
  | (.const cj usj, margs) =>
    match findRule u.rules cj with
    | none => pure none
    | some ⟨rl, hrl, hctor⟩ =>
      match hi : rl.rule.inst with
      | some _ => pure none
      | none =>
        match E.find? cj with
        | none => pure none
        | some ⟨en, hen⟩ =>
          if h1 : usj.length = en.info.lparams.length then
            if h2 : margs.length = u.nP + rl.rule.nfields then
              if h3 : en.info.type.hasPis (u.nP + rl.rule.nfields) = true then do
                let ⟨T, hT⟩ ← instL u.ci.lparams us u.ety
                let r ← piResidual T (u.args.take (u.nP + u.nMot + u.nMin + u.nI))
                pure (some ⟨major, cj, usj, margs, rl, en.info, en.ty, en.hty, r.1, hred, Tm.eq_of_spine hs, hrl,
                  hctor, hi, hen, h1, h2, h3, by rw [r.2, hT, u.hety]⟩)
              else pure none
            else pure none
          else pure none
  | _ => pure none

/-- The slot a Π: the `CtorUse` of both rules. -/
def CtorPre.toUse {env : Env} {Γ : Ctx} {c : Name} {us : List Lev} {u : RecUse env c us}
    (p : CtorPre env Γ u) (dM bM : Tm) (h : p.slot = some (.pi dM bM)) : CtorUse env Γ u :=
  ⟨p.major, p.cj, p.usj, p.margs, p.rl, p.cij, p.cty, p.hcty, dM, bM, p.hred, p.hmaj, p.hrl, p.hctor, p.hinst,
    p.hfind, p.husj, p.hmlen, p.hpis, by rw [← p.hslot, h]; rfl⟩

/-! ## `Red.iotaStrict`'s case test -/

/-- The major's domain `dM` is a stored inductive family at as many
levels as it has level parameters, applied to its parameters and
indices, its stored type that many syntactic Π binders long, and its
specification's sort never `Prop` at the use (our `le`, a `true` of
which is the oracle's at every oracle). -/
def StrictCase (env : Env) (dM : Tm) : Prop :=
  ∃ (I₀ : Name) (ls₀ : List Lev) (dargs : List Tm) (ci₀ : ConstInfo) (nP₀ nI₀ : Nat)
    (cs₀ : List Name) (S₀ : IndSpec),
    dM = Tm.mkAppN (.const I₀ ls₀) dargs ∧ env.find? I₀ = some ci₀ ∧
    ci₀.kind = .induct nP₀ nI₀ cs₀ S₀ ∧ ls₀.length = ci₀.lparams.length ∧
    dargs.length = nP₀ + nI₀ ∧ ci₀.type.hasPis (nP₀ + nI₀) = true ∧
    ProvedCore.Level.le (.succ .zero) (S₀.sort.subst ci₀.lparams (lvs ls₀)) = true

/-- A stored family's sort at the levels of a use, its larger stored parts remembered. -/
def sortAt (l : Level) (ps : List Name) (ls : List Lev) : {v : Lev // v.l = l.subst ps (lvs ls)} :=
  let u := Lev.ofLevel l
  let v := (Lev.instGo (ParamMap.make ps ls) u.1 (LMem.none _)).1
  ⟨v.1, by rw [v.2, u.2]⟩

/-- 0.3.2's `strictCaseAt` on `spine dM`, its tests in its order, the
level test by the capped `leC` (0.3.2's Boolean `le`: false above the
cap, so the slot route is taken there, as in 0.3.2). -/
def strictCaseAt (E : PEnv) (dM : Tm) : Option (PLift (StrictCase E.env dM)) :=
  match hs : Tm.spine dM with
  | (.const I₀ ls₀, dargs) =>
    match E.find? I₀ with
    | none => none
    | some ⟨en, hen⟩ =>
      match hk : en.info.kind with
      | .induct nP₀ nI₀ cs₀ S₀ =>
        if h : ls₀.length = en.info.lparams.length ∧ dargs.length = nP₀ + nI₀ ∧
            en.info.type.hasPis (nP₀ + nI₀) = true ∧
            ProvedCore.Level.leC (.succ .zero) (sortAt S₀.sort en.info.lparams ls₀).1.l = true then
          some ⟨⟨I₀, ls₀, dargs, en.info, nP₀, nI₀, cs₀, S₀, Tm.eq_of_spine hs, hen, hk, h.1, h.2.1,
            h.2.2.1, by have h4 := LevelFacts.leC_sound h.2.2.2; rwa [(sortAt S₀.sort en.info.lparams ls₀).2] at h4⟩⟩
        else none
      | .defn _ => none
      | .ctor _ _ _ => none
      | .recursor _ _ _ _ _ => none
      | .assumed => none
  | _ => none

/-- `strictCaseAt`'s cost: the family's sort at the use's levels (`sortAt`, twice: here to know what the comparison costs),
and the level comparison (`chargeLevels`). -/
def chargeStrict (env : PEnv) (dM : Tm) : CM E Unit := do
  chargeSpine dM
  match Tm.headOf dM with
  | .const I₀ ls₀ => match env.role? I₀ with
    | some en => match en.info.kind with
      | .induct _ _ _ S₀ => do
        chargeWalk (Lev.ofLevel S₀.sort).1
        chargeLevels (sortAt S₀.sort en.info.lparams ls₀).1.l (.succ .zero)
      | _ => pure ()
    | none => pure ()
  | _ => pure ()

/-! ## `Red.iotaSlot`'s certificate on the constructor's telescope -/

/-- The constructor's telescope certificate of `Red.iotaSlot`: the
domains its stored type gives the arguments, the arguments' inferred
types, each definitionally its domain (the oracle outermost). -/
def CtorCert (env : Env) (Γ : Ctx) (cij : ConstInfo) (usj : List Lev) (margs : List Tm) :
    Prop :=
  ∃ doms' tys' : List Tm,
    Expr.piDomains (cij.type.instL cij.lparams (lvs usj)) (margs.map Tm.toExpr) = some (doms'.map Tm.toExpr) ∧
    tys'.length = doms'.length ∧
    (∀ o : LevelOracle, ∀ p ∈ margs.zip tys', @Infer _ o env Γ.toExprs p.1.toExpr p.2.toExpr) ∧
    (∀ o : LevelOracle, ∀ p ∈ tys'.zip doms', @DefEq _ o env Γ.toExprs p.1.toExpr p.2.toExpr)

/-- The certificate from what 0.3.2's `ctorCert` computes: the domains
(`Term.piDomains` of `Term.instL`), `inferAll`'s types (as long as the
arguments, inferred along the zip) and `defEqPairs` on `tys.zip doms`. -/
theorem CtorCert.of_inferAll {env : Env} {Γ : Ctx} {cij : ConstInfo} {usj : List Lev}
    {margs doms tys : List Tm}
    (hd : Expr.piDomains (cij.type.instL cij.lparams (lvs usj)) (margs.map Tm.toExpr) = some (doms.map Tm.toExpr))
    (htl : tys.length = margs.length)
    (hi : ∀ o : LevelOracle, ∀ p ∈ margs.zip tys, @Infer _ o env Γ.toExprs p.1.toExpr p.2.toExpr)
    (he : ∀ o : LevelOracle, ∀ p ∈ tys.zip doms, @DefEq _ o env Γ.toExprs p.1.toExpr p.2.toExpr) :
    CtorCert env Γ cij usj margs :=
  ⟨doms, tys, hd, by have := Expr.length_of_piDomains hd; simp only [List.length_map] at this; rw [htl, this], hi, he⟩

/-- The constructor's domains, as `ctorCert` computes them: its stored
type at the constructor's levels, walked along its arguments. -/
def ctorDomains (cij : ConstInfo) (cty : Tm) (hcty : cty.toExpr = cij.type) (usj : List Lev) (margs : List Tm) :
    CM E {r : Option (List Tm) // r.map (·.map Tm.toExpr) =
      Expr.piDomains (cij.type.instL cij.lparams (lvs usj)) (margs.map Tm.toExpr)} := do
  let ⟨T, hT⟩ ← instL cij.lparams usj cty
  let ⟨r, hr⟩ ← piDomains T margs
  pure ⟨r, by rw [hr, hT, hcty]⟩

/-! ## The three comparisons -/

/-- The three comparisons `Red.iotaSlot` and `Red.iotaStrict` share,
in their order: the constructor's levels are the recursor's last ones
(our `eqList`, a `true` of which is the oracle's), its parameters are
definitionally the recursor's, and its residual type, a constant applied
to the parameter count of arguments and then index expressions, has
those definitionally the recursor's index arguments. -/
structure ThreeCmp (env : Env) (Γ : Ctx) {c : Name} {us : List Lev} (u : RecUse env c us)
    (cij : ConstInfo) (usj : List Lev) (margs : List Tm) : Prop where
  hlev : ProvedCore.Level.eqList (lvs usj) (lvs (us.drop (us.length - usj.length))) = true
  hpar : ∀ o : LevelOracle, ∀ p ∈ (margs.take u.nP).zip (u.args.take u.nP), @DefEq _ o env Γ.toExprs p.1.toExpr p.2.toExpr
  hres : ∃ (residual : Tm) (I : Name) (lsI : List Lev) (rps ridx : List Tm),
    Expr.piResidual (cij.type.instL cij.lparams (lvs usj)) (margs.map Tm.toExpr) = some residual.toExpr ∧
    residual = Tm.mkAppN (.const I lsI) (rps ++ ridx) ∧ rps.length = u.nP ∧
    ∀ o : LevelOracle, ∀ p ∈ ridx.zip ((u.args.take (u.nP + u.nMot + u.nMin + u.nI)).drop
      (u.nP + u.nMot + u.nMin)), @DefEq _ o env Γ.toExprs p.1.toExpr p.2.toExpr

/-- The third comparison (`ThreeCmp.hres`): the constructor's residual
type, a constant applied to the recursor's parameter count of arguments
and then index expressions, each definitionally the recursor's index
argument. -/
abbrev ResidualOk (env : Env) (Γ : Ctx) {c : Name} {us : List Lev} (u : RecUse env c us)
    (cij : ConstInfo) (usj : List Lev) (margs : List Tm) : Prop :=
  ∃ (residual : Tm) (I : Name) (lsI : List Lev) (rps ridx : List Tm),
    Expr.piResidual (cij.type.instL cij.lparams (lvs usj)) (margs.map Tm.toExpr) = some residual.toExpr ∧
    residual = Tm.mkAppN (.const I lsI) (rps ++ ridx) ∧ rps.length = u.nP ∧
    ∀ o : LevelOracle, ∀ p ∈ ridx.zip ((u.args.take (u.nP + u.nMot + u.nMin + u.nI)).drop
      (u.nP + u.nMot + u.nMin)), @DefEq _ o env Γ.toExprs p.1.toExpr p.2.toExpr

/-- The third comparison from what 0.3.2's `residualAt` computes: the
residual's spine a constant applied to at least the parameter count of
arguments, and `defEqPairs` on those after the parameters. -/
theorem ResidualOk.of_spine {env : Env} {Γ : Ctx} {c : Name} {us : List Lev}
    {u : RecUse env c us} {cij : ConstInfo} {usj : List Lev} {margs : List Tm}
    {residual : Tm} {I : Name} {lsI : List Lev} {rargs : List Tm}
    (hres : Expr.piResidual (cij.type.instL cij.lparams (lvs usj)) (margs.map Tm.toExpr) = some residual.toExpr)
    (hs : Tm.spine residual = (.const I lsI, rargs)) (hn : u.nP ≤ rargs.length)
    (hidx : ∀ o : LevelOracle, ∀ p ∈ (rargs.drop u.nP).zip ((u.args.take (u.nP + u.nMot + u.nMin + u.nI)).drop
      (u.nP + u.nMot + u.nMin)), @DefEq _ o env Γ.toExprs p.1.toExpr p.2.toExpr) :
    ResidualOk env Γ u cij usj margs :=
  ⟨residual, I, lsI, rargs.take u.nP, rargs.drop u.nP, hres,
    by rw [List.take_append_drop]; exact Tm.eq_of_spine hs, length_take_of_le' hn, hidx⟩

/-- The constructor's residual type, as `threeComparisons` computes it. -/
def ctorResidual (cij : ConstInfo) (cty : Tm) (hcty : cty.toExpr = cij.type) (usj : List Lev) (margs : List Tm) :
    CM E {r : Option Tm // r.map Tm.toExpr =
      Expr.piResidual (cij.type.instL cij.lparams (lvs usj)) (margs.map Tm.toExpr)} := do
  let ⟨T, hT⟩ ← instL cij.lparams usj cty
  let ⟨r, hr⟩ ← piResidual T margs
  pure ⟨r, by rw [hr, hT, hcty]⟩

/-- The three comparisons from what 0.3.2's `threeComparisons` and
`residualAt` compute: the capped `eqListC` (0.3.2's Boolean `eqList`),
`defEqPairs` on the parameters, the residual (`ctorResidual`) whose
spine is a constant applied to at least the parameter count of
arguments, and `defEqPairs` on the arguments after the parameters
against the recursor's index arguments. -/
theorem ThreeCmp.of_spine {env : Env} {Γ : Ctx} {c : Name} {us : List Lev}
    {u : RecUse env c us} {cij : ConstInfo} {usj : List Lev} {margs : List Tm}
    {residual : Tm} {I : Name} {lsI : List Lev} {rargs : List Tm}
    (hlev : ProvedCore.Level.eqListC (lvs usj) (lvs (us.drop (us.length - usj.length))) = true)
    (hpar : ∀ o : LevelOracle, ∀ p ∈ (margs.take u.nP).zip (u.args.take u.nP), @DefEq _ o env Γ.toExprs p.1.toExpr p.2.toExpr)
    (hres : Expr.piResidual (cij.type.instL cij.lparams (lvs usj)) (margs.map Tm.toExpr) = some residual.toExpr)
    (hs : Tm.spine residual = (.const I lsI, rargs)) (hn : u.nP ≤ rargs.length)
    (hidx : ∀ o : LevelOracle, ∀ p ∈ (rargs.drop u.nP).zip ((u.args.take (u.nP + u.nMot + u.nMin + u.nI)).drop
      (u.nP + u.nMot + u.nMin)), @DefEq _ o env Γ.toExprs p.1.toExpr p.2.toExpr) :
    ThreeCmp env Γ u cij usj margs :=
  ⟨LevelFacts.eqListC_sound hlev, hpar,
    ⟨residual, I, lsI, rargs.take u.nP, rargs.drop u.nP, hres,
      by rw [List.take_append_drop]; exact Tm.eq_of_spine hs, length_take_of_le' hn, hidx⟩⟩

/-! ## The rules applied -/

/-- The reduct both rules give, in con-leche's terms: the rule's right-hand side at the use's
levels, applied to the parameters, motives and minors, then to the
constructor's fields. -/
abbrev iotaReductOf {env : Env} {Γ : Ctx} {c : Name} {us : List Lev} (u : RecUse env c us)
    (m : CtorUse env Γ u) : Expr :=
  Expr.mkAppN (m.rl.rule.rhs.instL u.ci.lparams (lvs us))
    ((u.args.take (u.nP + u.nMot + u.nMin) ++ m.margs.drop u.nP).map Tm.toExpr)

/-- The reduct, computed (`Term.instL`, ticking). -/
def iotaReduct {env : Env} {Γ : Ctx} {c : Name} {us : List Lev} (u : RecUse env c us)
    (m : CtorUse env Γ u) : CM E {r : Tm // r.toExpr = iotaReductOf u m} := do
  let ⟨rhs, h⟩ ← instL u.ci.lparams us m.rl.rhs
  chargeArgs m.margs
  let ⟨r, hr⟩ ← shareApps rhs (u.args.take (u.nP + u.nMot + u.nMin) ++ m.margs.drop u.nP)
  pure ⟨r, by
    rw [hr, Tm.toExpr_mkAppN, h, m.rl.h]⟩

omit [Switch] in
theorem lvs_lastOf (us usj : List Lev) :
    lvs (us.drop (us.length - usj.length)) = (lvs us).drop ((lvs us).length - (lvs usj).length) := by
  simp [lvs, List.map_drop]

omit [Switch] in
theorem zip_map_toExpr {P : Expr → Expr → Prop} : ∀ {as bs : List Tm},
    (∀ p ∈ as.zip bs, P p.1.toExpr p.2.toExpr) → ∀ p ∈ (as.map Tm.toExpr).zip (bs.map Tm.toExpr), P p.1 p.2
  | [], _, _, _, hp => by simp at hp
  | _ :: _, [], _, _, hp => by simp at hp
  | a :: as, b :: bs, h, p, hp => by
    rw [List.map_cons, List.map_cons, List.zip_cons_cons] at hp
    rcases List.mem_cons.mp hp with hp | hp
    · subst hp; exact h (a, b) (by simp)
    · exact zip_map_toExpr (fun q hq => h q (by rw [List.zip_cons_cons]; exact List.mem_cons.mpr (Or.inr hq))) p hp

/-- **`Red.iotaSlot`**, at every oracle, from the bundles. -/
theorem derRed_iotaSlot {env : Env} {Γ : Ctx} {c : Name} {us : List Lev}
    (u : RecUse env c us) (m : CtorUse env Γ u) (hcert : CtorCert env Γ m.cij m.usj m.margs)
    (h3 : ThreeCmp env Γ u m.cij m.usj m.margs) {r : Tm} (hr : r.toExpr = iotaReductOf u m) :
    TRed env Γ (Tm.mkAppN (.const c us) u.args) r := by
  intro o
  letI := o
  obtain ⟨doms', tys', hd, htl, hi, he⟩ := hcert
  obtain ⟨residual, I, lsI, rps, ridx, hr', hre, hrl, hidx⟩ := h3.hres
  rw [hr, Tm.toExpr_mkAppN, iotaReductOf, List.map_append, List.map_take, List.map_drop]
  have hred := m.hred o
  rw [← getD_map_toExpr] at hred
  have hslot := m.hslot
  rw [List.map_take] at hslot
  have hpar := zip_map_toExpr (P := fun a b => DefEq env Γ.toExprs a b) (h3.hpar o)
  rw [List.map_take, List.map_take] at hpar
  have hidx' := zip_map_toExpr (P := fun a b => DefEq env Γ.toExprs a b) (hidx o)
  rw [List.map_drop, List.map_take] at hidx'
  have hlev := h3.hlev
  rw [lvs_lastOf] at hlev
  exact Sw.Red.iotaSlot u.hfind u.hkind ((List.length_map _).trans u.hus) (by rw [List.length_map]; exact u.hlen) u.hpis hred
    (by rw [m.hmaj, Tm.toExpr_mkAppN]; rfl) (List.mem_map_of_mem m.hrl) m.hctor m.hinst
    m.hfind ((List.length_map _).trans m.husj) (by rw [List.length_map]; exact m.hmlen) m.hpis hslot hd
    (by rw [List.length_map, List.length_map]; exact htl)
    (zip_map_toExpr (P := fun a b => Infer env Γ.toExprs a b) (hi o))
    (zip_map_toExpr (P := fun a b => DefEq env Γ.toExprs a b) (he o))
    (LevelFacts.eqList_oracle hlev) hpar hr'
    (by rw [hre, Tm.toExpr_mkAppN, List.map_append]; rfl) (by rw [List.length_map]; exact hrl) hidx'

/-- **`Red.iotaStrict`**, at every oracle, from the bundles. -/
theorem derRed_iotaStrict {env : Env} {Γ : Ctx} {c : Name} {us : List Lev}
    (u : RecUse env c us) (m : CtorUse env Γ u) (hsc : StrictCase env m.dM)
    (h3 : ThreeCmp env Γ u m.cij m.usj m.margs) {r : Tm} (hr : r.toExpr = iotaReductOf u m) :
    TRed env Γ (Tm.mkAppN (.const c us) u.args) r := by
  intro o
  letI := o
  obtain ⟨I₀, ls₀, dargs, ci₀, nP₀, nI₀, cs₀, S₀, hdM, hf₀, hk₀, hl₀, hd₀, hp₀, hle⟩ := hsc
  obtain ⟨residual, I, lsI, rps, ridx, hr', hre, hrl, hidx⟩ := h3.hres
  rw [hr, Tm.toExpr_mkAppN, iotaReductOf, List.map_append, List.map_take, List.map_drop]
  have hred := m.hred o
  rw [← getD_map_toExpr] at hred
  have hslot := m.hslot
  rw [List.map_take] at hslot
  have hpar := zip_map_toExpr (P := fun a b => DefEq env Γ.toExprs a b) (h3.hpar o)
  rw [List.map_take, List.map_take] at hpar
  have hidx' := zip_map_toExpr (P := fun a b => DefEq env Γ.toExprs a b) (hidx o)
  rw [List.map_drop, List.map_take] at hidx'
  have hlev := h3.hlev
  rw [lvs_lastOf] at hlev
  exact Sw.Red.iotaStrict u.hfind u.hkind ((List.length_map _).trans u.hus) (by rw [List.length_map]; exact u.hlen) u.hpis hred
    (by rw [m.hmaj, Tm.toExpr_mkAppN]; rfl) (List.mem_map_of_mem m.hrl) m.hctor m.hinst
    m.hfind ((List.length_map _).trans m.husj) (by rw [List.length_map]; exact m.hmlen) m.hpis hslot
    (by rw [hdM, Tm.toExpr_mkAppN]; rfl) hf₀ hk₀ ((List.length_map _).trans hl₀) (by rw [List.length_map]; exact hd₀) hp₀
    (LevelFacts.oracle_le hle) (LevelFacts.eqList_oracle hlev) hpar hr'
    (by rw [hre, Tm.toExpr_mkAppN, List.map_append]; rfl) (by rw [List.length_map]; exact hrl) hidx'

/-- Arguments after a reduced spine (`Red.appFn`, through `red_mkAppN`). -/
theorem derRed_extra {env : Env} {Γ : Ctx} {f r : Tm} {args : List Tm}
    (h : TRed env Γ (Tm.mkAppN f args) r) (extra : List Tm) :
    TRed env Γ (Tm.mkAppN f (args ++ extra)) (Tm.mkAppN r extra) := by
  intro o
  letI := o
  have h' := h o
  rw [Tm.toExpr_mkAppN] at h'
  rw [Tm.toExpr_mkAppN, Tm.toExpr_mkAppN, List.map_append, Expr.mkAppN_append]
  exact red_mkAppN _ h'

omit [Switch] in
/-- A spine at least as long as the telescope: the telescope's
arguments, then the rest. -/
theorem RecUse.append_drop {env : Env} {c : Name} {us : List Lev} {u : RecUse env c us}
    {allArgs : List Tm} (hargs : u.args = allArgs.take u.total) :
    u.args ++ allArgs.drop u.total = allArgs := by
  rw [hargs]
  exact List.take_append_drop _ _

/-- `Red.iotaSlot` on the whole spine (0.3.2's `iotaRec`): the
telescope reduced, the arguments after it carried. -/
theorem derRed_iotaSlot_all {env : Env} {Γ : Ctx} {c : Name} {us : List Lev}
    (u : RecUse env c us) (allArgs : List Tm) (hargs : u.args = allArgs.take u.total)
    (m : CtorUse env Γ u) (hcert : CtorCert env Γ m.cij m.usj m.margs)
    (h3 : ThreeCmp env Γ u m.cij m.usj m.margs) {r : Tm} (hr : r.toExpr = iotaReductOf u m) :
    TRed env Γ (Tm.mkAppN (.const c us) allArgs)
      (Tm.mkAppN r (allArgs.drop (u.nP + u.nMot + u.nMin + u.nI + 1))) := by
  have h := derRed_extra (derRed_iotaSlot u m hcert h3 hr) (allArgs.drop u.total)
  rw [RecUse.append_drop hargs] at h
  exact h

/-- `Red.iotaStrict` on the whole spine (0.3.2's `iotaRec`). -/
theorem derRed_iotaStrict_all {env : Env} {Γ : Ctx} {c : Name} {us : List Lev}
    (u : RecUse env c us) (allArgs : List Tm) (hargs : u.args = allArgs.take u.total)
    (m : CtorUse env Γ u) (hsc : StrictCase env m.dM)
    (h3 : ThreeCmp env Γ u m.cij m.usj m.margs) {r : Tm} (hr : r.toExpr = iotaReductOf u m) :
    TRed env Γ (Tm.mkAppN (.const c us) allArgs)
      (Tm.mkAppN r (allArgs.drop (u.nP + u.nMot + u.nMin + u.nI + 1))) := by
  have h := derRed_extra (derRed_iotaStrict u m hsc h3 hr) (allArgs.drop u.total)
  rw [RecUse.append_drop hargs] at h
  exact h

end ProvedCore
