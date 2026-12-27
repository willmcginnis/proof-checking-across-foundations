/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.1.0 (2026-11-29). Adapted from the small checker's
`checker/Checker/Typing.lean` at commit a87db5ac1: the same functions, in
the same order of steps; inference, reduction and equality return the fragment's derivation with
each successful answer (a failure carries none). Changed in proved-core 0.5.0 (2026-12-03): ι by K
(`Red.iotaK`) in `iotaCtor`, which checker 0.3.2 does not take. Changed in
proved-core 0.8.0 (2026-12-22): on the core's own terms (`Tm.lean`), with
tables (`Memo.lean`), several variables replaced in one walk (`Subst.lean`)
and η (`DefEq.eta`).
-/
import ProvedCore.Reduce
import ProvedCore.NumStep
import ProvedCore.NumDrop
import ProvedCore.LevelFacts
import ProvedCore.Iota
import ProvedCore.StructEta
import ProvedCore.Thin
import ProvedCore.Guess

/-!
# Type inference and definitional equality, proved by construction

`infer` returns a type with its `Infer` derivation, `sortOf` a level with
the `Infer`/`Red` pair every rule uses for "is a type", `defEq` an answer
whose `yes` carries a `DefEq` derivation (`Rules.lean`). Each case
returns where the small checker's case returns, with the rule applied to
the sub-calls' derivations.

(0.8.0) Terms are `Tm` and contexts `Ctx`; every derivation is about
con-leche's terms of them (`Tm.toExpr`, `Ctx.toExprs`). `infer`,
`whnfCore`, `whnf` and `defEq` look the question up, in the part of the
context the terms need (0.19.0: `place`, else `part`), and only then work it out
(`inferRaw`, `whnfCoreRaw`, `whnfRaw`, `defEqRaw`: the functions 0.7.0
had under the plain names).

**Where a computed step goes** (0.9.0). Arithmetic on numerals is worked out
by other means than one rule after another, with the same derivation at the
end (`NumStep.lean`). `Nat.ble` and `Nat.beq` of two numbers are reduced in
`whnfCore`, when its table has no answer: every head reduction, `whnf`'s and
`defEq`'s included, goes through there, after δ has been held back. Two
numbers are compared in `defEqRaw`, when both sides are reduced and are no
sorts, Πs or λs.

| function | rules |
|---|---|
| `whnfCoreRaw`, `headStep`, `betaMany` | `Red.beta`, `Red.zeta` under `Red.appFn` (`red_mkAppN`), `Red.trans`, `Red.refl` |
| `iota` … `iotaSlot` | `Red.iotaStrict` or `Red.iotaSlot` (`Iota.lean`), or (0.5.0, `iotaCtor`) `Red.iotaK`, under `Red.appFn` for the arguments after the telescope |
| `ctorCert`, `inferAll` | `Red.iotaSlot`'s `Infer`/`DefEq` premises on the constructor's telescope |
| `threeComparisons`, `residualIdx`, `residualAt`, `defEqPairs` | the two rules' shared `DefEq` premises |
| `whnfRaw` | `whnfCore`, then `Red.delta` (`unfold?`), repeated |
| `inferRaw`, `inferArgs` | `Infer.bvar`, `.sort`, `.const`, `.app`, `.lam`, `.pi`, `.letE` |
| `infer`, `whnfCore`, `whnf`, `defEq` | none of their own: a kept derivation, put in the whole context by `RenameRules.lean` or `Weaken.lean`; `defEq` also `DefEq.refl` |
| `defEqRaw` | `DefEq.refl`; `redL` with β/ζ/ι on each side (`symm` on the right); `sort`; `pi`; λ telescopes (`lams`) |
| `numRed`, `numCmp` (`NumStep.lean`) | the rules at the numerals, by the theorems of `Numbers/Ops.lean` and `Numbers/Pieces/` |
| `lazyDelta` | `redL` with δ on either side; same head: `const` and `app` down the spine |
| `structural`, `etaLam` | `app` down the spine, `const` or `refl` at the head; `eta` when one side is a λ |
| `lamCongr`, `lamBodies`, `bodiesTyped` | `DefEqLams.outer`, `.inner`, `.refl` |
| `leafCheck`, `proofOrData` | `DefEq.proofIrrel` |

**The λ-telescope subtlety.** In `lamCongr`, a success may come from the
proof-irrelevance leaf instead of the descent. Then the outer level has
no `DefEqLams` for the bodies; what it has is the leaf's `DefEq` and the
two inferred types the leaf compared, which are exactly the typed
premises of `DefEqLams.inner`. So every λ-level result is a `LamOk`:
a `DefEqLams`, or a `DefEq` with its typed premise (`LamOk.outer`).

**What no derivation reads:** `stuck?`, roles, positions (lazy δ's
order), `spec`, `codomain`, and every `no`/`unk`: they decide between
reject and decline, or which side to unfold, never acceptance.

**Depth.** (Until 0.7.0 as checker 0.3.2's; since 0.8.0 two levels where a
question is looked up first, under twice the bound, `fuel`.) Head reduction is in the mutual block and
takes the derivation depth `n` and the context Γ (0.3.2's
`checker/Checker/Typing.lean` 213-248): its steps are bounded by the
depth of the derivation it serves, not by a fixed count, so a run ends. `headStep`'s constant case is ι
`iota` and the functions under it are 0.3.2's, one for
one, with its depth decrements, each returning `none` where 0.3.2's
does (ι did not fire) and carrying nothing then, except that since
0.5.0 `iotaCtor` also tries ι by K where 0.3.2 returns `none`. Level
comparisons that 0.3.2 makes three-valued (`DefEq.sort`'s, the heads'
in `structural`) decline above 0.3.2's cap with its message; the
Boolean ones (lazy δ's same head, `proofOrData`) are false there, as
0.3.2's (`LevelDefs.lean`, `leD` and the rest).
-/

namespace ProvedCore

open Fragment hiding Infer Red DefEq DefEqLams DefEqIn
open Sw

variable [Switch]

/-- The leaf's result: `DefEq.proofIrrel`, with the two types it
compared (`DefEqLams.inner`'s typed premise). -/
abbrev Leaf (env : Env) (Γ : Ctx) (a b : Tm) : Prop :=
  ∀ o : LevelOracle, @DefEq _ o env Γ.toExprs a.toExpr b.toExpr ∧
    ∃ t₁ t₂, @Infer _ o env Γ.toExprs a.toExpr t₁ ∧ @Infer _ o env Γ.toExprs b.toExpr t₂ ∧ @DefEq _ o env Γ.toExprs t₁ t₂

/-- The failure for a term that should reduce to `what` and does not:
a decline at a stuck head, a reject at a rigid one. -/
def notA {α : Type} (env : PEnv) (e : Tm) (what : String) : CM env.env α :=
  match stuck? env e with
  | some why => decline why
  | none => reject s!"expected {what}"

/-- (0.8.0) Is `e` worth looking up before it is reduced? Not when it is a head normal form of one node. -/
def worthKeeping : Tm → Bool
  | .app .. => true
  | .letE .. => true
  | .const .. => true
  | _ => false

def isTypeForm : Tm → Bool
  | .sort _ => true
  | .pi .. => true
  | _ => false

/-- (0.8.0) The domain and body of a λ. -/
def lamOf? : (e : Tm) → Option {p : Tm × Tm // e = .lam p.1 p.2}
  | .lam A b => some ⟨(A, b), rfl⟩
  | _ => none

/-- Is the constant an inductive type former whose block has one
constructor (the types where Lean's structure η and unit η apply)? An
accepted block's constructors are the specification's; a declined
block's are its record's. (0.3.2's `isOneCtorType`, `Typing.lean` 82-87.) -/
def isOneCtorType (env : PEnv) (c : Name) : Bool :=
  match env.role? c with
  | some en =>
    match en.info.kind, en.role with
    | .induct _ _ ctors _, _ => ctors.length == 1
    | _, .assumedType oneCtor .. => oneCtor
    | _, _ => false
  | none => false

/-- Is `e` headed by such a type former? -/
def headIsOneCtorType (env : PEnv) (e : Tm) : Bool :=
  match Tm.headOf e with
  | .const c _ => isOneCtorType env c
  | _ => false

/-- Is `e` headed by a constructor of such a type? -/
def headIsOneCtorCtor (env : PEnv) (e : Tm) : Bool :=
  match Tm.headOf e with
  | .const c _ =>
    match env.role? c with
    | some en =>
      match en.info.kind, en.role with
      | .ctor I _ _, _ => isOneCtorType env I
      | _, .assumedCtor I _ => isOneCtorType env I
      | _, _ => false
    | none => false
  | _ => false

/-- The decline for a level comparison above the procedure's cap (0.3.2's text). -/
def levelCapWhy : String :=
  "levels: a comparison with more split parameters than the level procedure's cap"

/-- One δ step at the head; called only where `deltaHead?` found a
definition there. -/
def unfoldHead (env : PEnv) (e : Tm) : CM env.env {e' : Tm // ∀ Γ, TRed env.env Γ e e'} := do
  match ← unfold? env e with
  | some x => pure x
  | none => decline "internal: no δ step at a definition's head"

/-- Do two spine heads agree? The same variable (`DefEq.refl`), or the
same constant at levels the procedure calls equal (`DefEq.const`):
`yes`; `unk` when the levels' comparison is above the cap (0.3.2's
`eqListD`); else `no`. -/
def headEq? (h₁ h₂ : Tm) : R (∀ env Γ, TEq env Γ h₁ h₂) :=
  match h₁, h₂ with
  | .bvar i, .bvar j => if hij : i = j then .yes (fun _ _ _ => by subst hij; exact .refl) else .no
  | .const c ls, .const c' ls' =>
    if hc : c = c' then
      match hl : ProvedCore.Level.eqListD (lvs ls) (lvs ls') with
      | some true =>
        .yes (fun _ _ _ => by subst hc; exact .const (LevelFacts.eqList_oracle (LevelFacts.eqListD_sound hl)))
      | some false => .no
      | none => .unk levelCapWhy
    else .no
  | _, _ => .no

/-- `headEq?`'s cost (`chargeLevels`). -/
def chargeHeads {E : Env} : Tm → Tm → CM E Unit
  | .const _ ls, .const _ ls' => chargeLevelLists ls ls'
  | _, _ => pure ()

/-- The heads `defEq` compares after reducing both sides, with the
equations that say so. -/
inductive Shape (a b : Tm) where
  | sorts (u v : Lev) (ha : a = .sort u) (hb : b = .sort v)
  | pis (A₁ B₁ A₂ B₂ : Tm) (ha : a = .pi A₁ B₁) (hb : b = .pi A₂ B₂)
  | lams (A₁ b₁ A₂ b₂ : Tm) (ha : a = .lam A₁ b₁) (hb : b = .lam A₂ b₂)
  | other

def shape : (a b : Tm) → Shape a b
  | .sort u, .sort v => .sorts u v rfl rfl
  | .pi A₁ B₁, .pi A₂ B₂ => .pis A₁ B₁ A₂ B₂ rfl rfl
  | .lam A₁ b₁, .lam A₂ b₂ => .lams A₁ b₁ A₂ b₂ rfl rfl
  | _, _ => .other

/-- An ι step as `iotaSlot` returns it: the reduct, its `DerRed`, and
which of the fragment's rules the derivation applied (`strict`:
`Red.iotaStrict`, else `Red.iotaSlot` or, since proved-core 0.5.0,
`Red.iotaK`, which `iotaCtor` takes only on a major whose reduct is no
constructor application `Red.iotaSlot` can use: `CtorPre.find?` gives
`none`). The tag is
read by no theorem; `iota` drops it, and the unit tests read it through
`iotaRule` to show each rule is really taken (since proved-core 0.3.2). -/
structure IotaStep (env : Env) (Γ : Ctx) (e : Tm) where
  e' : Tm
  h : TRed env Γ e e'
  strict : Bool

/-- The ticks η may spend in a comparison that is only tried (lazy δ comparing two applications of one definition by their
arguments, before it unfolds them). Measured on the Principia slices: with none, one record of pm-free is lost
(`PM.Graded.KVal.tv_mk`); with 1,000, 10,000 or 100,000 the same records are accepted, in the same time; with 10,000 a
file of 2,500 such comparisons that fail runs out of budget. -/
def etaCap : Nat := 1000

/-- η where a λ meets another term. In lazy δ's try at the arguments (`Ask.tried`) it gets `etaCap` ticks, and running out
of them or of depth is "not known": the comparison goes on by unfolding, as it did before the core had η (since
0.8.1). Everywhere else no other attempt follows, so there is no cap: ι's comparisons too, although only their `yes` counts
(with a cap there, a valid file was declined at any budget). -/
def etaTry {E : Env} {P : Prop} (spec : Ask) (x : CM E (R P)) : CM E (R P) := do
  if spec = .tried then trying etaCap x
  else match ← attempt x with
    | .ok r => pure r
    | .error (.limit m) => throw (.limit m)
    | .error e => pure (.unk s!"η: a compared term could not be typed: {e.msg}")

/-- (0.9.2) What to answer where congruence shows nothing and neither side is settled (a head is stuck, a level comparison is above
its cap, or an argument was not decided): `yes` when both sides are proofs of one proposition (`x`, `leafCheck`), else that it is not
known, for the reason `why`. Lean's kernel asks this before it looks at the heads. Until 0.9.1 it was asked only of settled sides, and a
projection of a proof out of a structure whose field types name earlier fields was declined: its two sides differ by two stuck
uses of a recursor, both proofs. Running out of depth in `x` is no answer: without it there was none either. (0.9.3) `x` gets a
quarter of the ticks that are left, and running out of them is no answer: the comparison may still be settled without it, by a later argument that differs and proof
irrelevance further out. In 0.9.2 it got them all, and could end the run there. -/
def orProofs {env : Env} {Γ : Ctx} {a b : Tm} (spec : Ask) (why : String) (x : CM env (R (Leaf env Γ a b))) :
    CM env (R (TEq env Γ a b)) := do
  if spec.onlyYes then return .unk why
  match ← trying ((← get).left / 4) x with
  | .yes h => pure (.yes fun o => (h o).1)
  | .unk m =>
    if m.startsWith "budget:" then pure (.unk s!"budget: the work budget for asking whether two terms are proofs ran out, and without that: {why}")
    else pure (.unk why)
  | .no => pure (.unk why)

/-- (0.8.0) β at a λ-telescope, for as many arguments as it has binders: the bodies are passed with the arguments
kept (`rs`), and all of them are put in at once (`sub`). One `Red.beta` for each (`subAt_inst`). -/
def betaMany {E : Env} : (h : Tm) → (rs : Ctx) → (args : List Tm) →
    CM E {r : Tm // ∀ {env : Env} {Γ : Ctx} (o : LevelOracle),
      @Red _ o env Γ.toExprs (Expr.mkAppN (subAt h.toExpr rs.toExprs 0) (args.map Tm.toExpr)) r.toExpr}
  | .lam A b, rs, a :: args => do
    let ⟨r, hr⟩ ← betaMany b (.cons a rs) args
    pure ⟨r, fun {env Γ} o => by
      have h := @hr env Γ o
      rw [Ctx.toExprs_cons, ← subAt_inst] at h
      rw [Tm.toExpr_lam, subAt, List.map_cons, Expr.mkAppN_cons]
      exact .trans (@red_mkAppN _ o _ _ _ _ _ .beta) h⟩
  | h, rs, args => do
    let ⟨b, hb⟩ ← sub rs h
    let ⟨r, hr⟩ ← shareApps b args
    pure ⟨r, fun o => by rw [hr, Tm.toExpr_mkAppN, hb]; exact .refl⟩

/-- (0.8.0) `Infer.app` once for each argument: `f`'s type is `T` with the arguments met so far (`rs`) still to be
put in. Each argument's type is compared with its domain, the arguments before it put in in one walk; what is left of
the type is made only at the end, or when it is not a Π as it stands. The three functions it is given (`inf`, `wh`,
`eq`) are `infer`, `whnf` and `defEq` at one depth, `inferRaw`'s, for every argument: so a term nested in the last of
many arguments costs no more depth than one nested in the only one (in 0.8.0 each argument cost
a level). The call for the rest of the arguments is the last thing it does, so it costs no stack. -/
def inferArgs (env : PEnv) (Γ : Ctx) (inf : (e : Tm) → CM env.env {T : Tm // TDer env.env Γ e T})
    (wh : (e : Tm) → CM env.env {e' : Tm // TRed env.env Γ e e'})
    (eq : (a b : Tm) → CM env.env (R (TEq env.env Γ a b))) : (f : Tm) → (T : Tm) → (rs : Ctx) → (args : List Tm) →
    (∀ o : LevelOracle, @Infer _ o env.env Γ.toExprs f.toExpr (subAt T.toExpr rs.toExprs 0)) →
    CM env.env {r : Tm // TDer env.env Γ (Tm.mkAppN f args) r}
  | _, T, rs, [], hf => do
    let ⟨r, hr⟩ ← sub rs T
    pure ⟨r, fun o => by rw [hr]; exact hf o⟩
  | f, .pi A B, rs, a :: as, hf => do
    let ⟨ta, ha⟩ ← inf a
    let ⟨A', hA⟩ ← sub rs A
    match ← eq ta A' with
    | .yes hd =>
      inferArgs env Γ inf wh eq (.app f a) B (.cons a rs) as (fun o => by
        rw [Ctx.toExprs_cons, ← subAt_inst]
        have h := hd o
        rw [hA] at h
        exact .app (hf o) .refl (ha o) h)
    | .no => reject "an argument's type is not the function's domain"
    | .unk why => decline why
  | f, T, rs, a :: as, hf => do
    let ⟨tf0, h0⟩ ← sub rs T
    let ⟨tf, hr⟩ ← wh tf0
    match tf, hr with
    | .pi A B, hr =>
      let ⟨ta, ha⟩ ← inf a
      match ← eq ta A with
      | .yes hd =>
        inferArgs env Γ inf wh eq (.app f a) B (.cons a .nil) as (fun o => by
          rw [Ctx.toExprs_cons, Ctx.toExprs_nil, subAt_one]
          have h := hr o
          rw [h0] at h
          exact .app (hf o) h (ha o) (hd o))
      | .no => reject "an argument's type is not the function's domain"
      | .unk why => decline why
    | tf, _ => notA env tf "a function type"

/-- (0.19.0) Two terms that look like what head reduction leaves of one operation at one number (`callHead`: the head and two places, so that a term made to look so is taken for one; its yes has its derivation all the same, but the comparison
can run out of depth where the ordinary rules would not), compared by what else they have: by the other side of a sum, a product or a difference, or as spines, where it is a power. Head reduction takes such a term
apart in one of two ways (`callRed`), so two that differ only there can come out in different forms, and then meet again one step further down, or never. Asked where the two are not both read as numbers, and before what came out is unfolded: as lazy
δ asks the arguments of two applications of one definition. -/
def sameCall (env : PEnv) {Γ : Ctx} (eq : (a b : Tm) → Ask → CM env.env (R (TEq env.env Γ a b))) (args : (as bs : List Tm) → Ask → CM env.env (R (TArgs env.env Γ as bs))) (a b : Tm) : CM env.env (Option (PLift (TEq env.env Γ a b))) := do
  if !(callHead env.num a && callHead env.num b) then return none
  if (recCallParts a).isSome then
    match ha : a, hb : b with
    | .app f x, .app g y =>
      let ⟨q, hq⟩ ← synEq f g
      if h : q = true then
        match ← eq x y .tried with
        | .yes hxy => pure (some ⟨fun o => by rw [ha, hb, Tm.toExpr_app, Tm.toExpr_app, hq h]; exact .app .refl (hxy o)⟩)
        | _ => pure none
      else pure none
    | _, _ => pure none
  else match powCallParts a, powCallParts b with
    | some (_, i), some (_, j) =>
      let ⟨q, _⟩ ← synEq i j
      if !q then return none
      match hsa : Tm.spine a, hsb : Tm.spine b with
      | (f, as), (g, bs) =>
        let ⟨q, hq⟩ ← synEq f g
        if h : q = true then
          match ← args as bs .tried with
          | .yes hs => pure (some ⟨fun o => by
              rw [Tm.eq_of_spine hsa, Tm.eq_of_spine hsb, Tm.toExpr_mkAppN, Tm.toExpr_mkAppN, hq h]
              exact defEq_mkAppN .refl (hs o)⟩)
          | _ => pure none
        else pure none
    | _, _ => pure none

/-- (0.19.0) A question about `e`, asked in the part of `Γ` that it needs (`place`); and where its answer could not be brought back from there, asked in the first entries of `Γ`. -/
def placed (env : PEnv) (Γ : Ctx) (e : Tm) {α : Type} (ask : Placed env.env Γ e e → CM env.env (Option α)) : CM env.env α := do
  match ← ask (← place env Γ e e) with
  | some r => pure r
  | none => match ← ask (← placeFirst Γ e e) with
    | some r => pure r
    | none => outOfDepth

mutual

/-- **`Infer env Γ e T`**, case by case. -/
def inferRaw (env : PEnv) : Nat → (Γ : Ctx) → (e : Tm) → CM env.env {T : Tm // TDer env.env Γ e T}
  | 0, _, _ => outOfDepth
  | _ + 1, Γ, .bvar i => do
    tick
    chargePast i
    match Γ.get? i with
    | some ⟨A, h⟩ =>
      let ⟨T, hT⟩ ← liftN (i + 1) A
      pure ⟨T, fun _ => by rw [hT]; exact .bvar h⟩
    | none => reject s!"a bound variable (index {i}) with no binder"
  | _ + 1, _, .sort u => do
    tick
    pure ⟨.sort (.succ u), fun _ => .sort⟩
  | _ + 1, _, .const c ls => do
    tick
    chargeList ls.length
    match env.find? c with
    | none => reject s!"unknown constant {c}"
    | some ⟨en, hf⟩ =>
      if hl : ls.length = en.info.lparams.length then
        let ⟨T, hT⟩ ← instL en.info.lparams ls en.ty
        pure ⟨T, fun _ => by rw [hT, en.hty]; exact .const hf ((List.length_map _).trans hl)⟩
      else reject s!"{c} has {en.info.lparams.length} universe parameters but is used at {ls.length} levels"
  | n + 1, Γ, .app f a => do
    tick
    match hs : Tm.spine (.app f a) with
    | (h, args) =>
      let ⟨T, hT⟩ ← infer env n Γ h
      let ⟨r, hr⟩ ← inferArgs env Γ (infer env n Γ) (whnf env n Γ) (fun a b => defEq env n Γ a b .all) h T .nil args (fun o => by rw [Ctx.toExprs_nil, subAt_nil]; exact hT o)
      pure ⟨r, by rw [Tm.eq_of_spine hs]; exact hr⟩
  | n + 1, Γ, .lam A b => do
    tick
    let ⟨_, hs⟩ ← sortOf env n Γ A
    let ⟨bt, hb⟩ ← infer env n (.cons A Γ) b
    let ⟨r, hr⟩ ← share (.pi A bt)
    pure ⟨r, fun o => by
      rw [hr]
      obtain ⟨s, h1, h2⟩ := hs
      exact .lam (h1 o) (h2 o) (hb o)⟩
  | n + 1, Γ, .pi A B => do
    tick
    let ⟨u, hu⟩ ← sortOf env n Γ A
    let ⟨v, hv⟩ ← sortOf env n (.cons A Γ) B
    pure ⟨.sort (.imax u v), fun o => by
      obtain ⟨s, h1, h2⟩ := hu
      obtain ⟨t, h3, h4⟩ := hv
      exact .pi (h1 o) (h2 o) (h3 o) (h4 o)⟩
  | n + 1, Γ, .letE T v b => do
    tick
    let ⟨_, hs⟩ ← sortOf env n Γ T
    let ⟨tv, hv⟩ ← infer env n Γ v
    match ← defEq env n Γ tv T .all with
    | .yes hd =>
      let ⟨b', hb'⟩ ← inst b v
      let ⟨B, hB⟩ ← infer env n Γ b'
      pure ⟨B, fun o => by
        obtain ⟨s, h1, h2⟩ := hs
        have h3 := hB o
        rw [hb'] at h3
        exact .letE (h1 o) (h2 o) (hv o) (hd o) h3⟩
    | .no => reject "a let value's type is not its annotation"
    | .unk why => decline why

/-- `Infer env Γ A s` and `Red env Γ s (sort u)`: the premise every rule
uses to say "`A` is a type", returning `u`. -/
def sortOf (env : PEnv) : Nat → (Γ : Ctx) → (A : Tm) →
    CM env.env {u : Lev // ∃ s, TDer env.env Γ A s ∧ TRed env.env Γ s (.sort u)}
  | 0, _, _ => outOfDepth
  | n + 1, Γ, A => do
    let ⟨s0, hA⟩ ← infer env n Γ A
    let ⟨s, hr⟩ ← whnf env n Γ s0
    match s, hr with
    | .sort u, hr => pure ⟨u, s0, hA, hr⟩
    | s, _ => notA env s "a type (a term whose type reduces to a sort)"

/-- The inferred types of a list of terms, in order (`Infer`, once each;
0.3.2's `inferAll`): as many as the terms, each the type of its term
along the zip. -/
def inferAll (env : PEnv) : Nat → (Γ : Ctx) → (as : List Tm) →
    CM env.env {ts : List Tm // ts.length = as.length ∧
      ∀ o : LevelOracle, ∀ q ∈ as.zip ts, @Infer _ o env.env Γ.toExprs q.1.toExpr q.2.toExpr}
  | 0, _, _ => outOfDepth
  | _ + 1, _, [] => pure ⟨[], rfl, fun _ _ hq => by simp at hq⟩
  | n + 1, Γ, a :: as => do
    let ⟨t, ht⟩ ← infer env n Γ a
    let ⟨ts, hl, hs⟩ ← inferAll env n Γ as
    pure ⟨t :: ts, by simp [hl], fun o =>
      forall_zip_cons (R := fun x y : Tm => @Infer _ o env.env Γ.toExprs x.toExpr y.toExpr) (ht o) (hs o)⟩

/-- β and ζ (and, from 0.3.0, ι) at the head, repeated: `Red.trans`
of the steps `headStep` takes, `Red.refl` when none applies (0.3.2's
`whnfCore`, `checker/Checker/Typing.lean` 213-223). -/
def whnfCoreRaw (env : PEnv) : Nat → (Γ : Ctx) → (e : Tm) → CM env.env {e' : Tm // TRed env.env Γ e e'}
  | 0, _, _ => outOfDepth
  | n + 1, Γ, e => do
    tick
    -- (0.19.0) what reduction leaves of an operation is a recursor at a number: its shape says the next step
    if let some r ← (if callHead env.num e then callRed env Γ e else pure none) then return r
    match hs : Tm.spine e with
    | (h, args) =>
      chargeArgs args
      match ← headStep env n Γ h args with
      | some ⟨e1, h1⟩ =>
        let ⟨e2, h2⟩ ← whnfCore env n Γ e1
        pure ⟨e2, fun o => by rw [Tm.eq_of_spine hs]; exact .trans (h1 o) (h2 o)⟩
      | none => pure ⟨e, DerRed.refl⟩

/-- One head step of the spine with head `h` and arguments `args`:
`Red.beta` at a λ head, `Red.zeta` at a `let` head, each under
`Red.appFn` for the arguments it does not consume (`red_mkAppN`), ι at
a constant head (`iota`). `none` when no step applies (0.3.2's
`headStep`, 225-236). -/
def headStep (env : PEnv) : Nat → (Γ : Ctx) → (h : Tm) → (args : List Tm) →
    CM env.env (Option {e' : Tm // TRed env.env Γ (Tm.mkAppN h args) e'})
  | 0, _, _, _ => outOfDepth
  | _ + 1, Γ, .lam A b, a :: rest => do
    chargeArgs rest
    let ⟨r, hr⟩ ← betaMany (.lam A b) .nil (a :: rest)
    pure (some ⟨r, fun o => by
      have h := @hr env.env Γ o
      rw [Ctx.toExprs_nil, subAt_nil] at h
      rw [Tm.toExpr_mkAppN]
      exact h⟩)
  | _ + 1, _, .letE _ v b, args => do
    chargeArgs args
    let ⟨b', hb⟩ ← inst b v
    let ⟨r, hr⟩ ← shareApps b' args
    pure (some ⟨r, fun o => by
      rw [hr, Tm.toExpr_mkAppN, Tm.toExpr_mkAppN, hb]
      exact red_mkAppN _ .zeta⟩)
  | n + 1, Γ, .const c us, args => iota env n Γ c us args
  | _ + 1, _, _, _ => pure none

/-- Full head reduction: `whnfCore`, then `Red.delta` at the head,
repeated (0.3.2's `whnf`, 240-248). -/
def whnfRaw (env : PEnv) : Nat → (Γ : Ctx) → (e : Tm) → CM env.env {e' : Tm // TRed env.env Γ e e'}
  | 0, _, _ => outOfDepth
  | n + 1, Γ, e => do
    let ⟨e1, h1⟩ ← whnfCore env n Γ e
    -- (0.19.0) a difference of two numbers, before it is unfolded
    match ← subRed env Γ (whnfCore env n Γ) (whnf env n Γ) e1 with
    | some ⟨e2, h2⟩ =>
      let ⟨e3, h3⟩ ← whnf env n Γ e2
      pure ⟨e3, DerRed.trans (DerRed.trans h1 h2) h3⟩
    | none =>
      match ← unfold? env e1 with
      | some ⟨e2, h2⟩ =>
        let ⟨e3, h3⟩ ← whnf env n Γ e2
        pure ⟨e3, DerRed.trans (DerRed.trans h1 (h2 Γ)) h3⟩
      | none => pure ⟨e1, h1⟩

/-- ι at the head `c.{us}` of a spine with arguments `allArgs` (0.3.2's
`iota`): when `c` is stored, `iotaRec` on its entry (its rule tag
dropped). -/
def iota (env : PEnv) : Nat → (Γ : Ctx) → (c : Name) → (us : List Lev) → (allArgs : List Tm) →
    CM env.env (Option {e' : Tm // TRed env.env Γ (Tm.mkAppN (.const c us) allArgs) e'})
  | 0, _, _, _, _ => outOfDepth
  | n + 1, Γ, c, us, allArgs =>
    match env.find? c with
    | some ⟨en, hen⟩ => do
      match ← iotaRec env n Γ c us en hen allArgs with
      | some s => pure (some ⟨s.e', s.h⟩)
      | none => pure none
    | none => pure none

/-- A stored recursor applied to at least its whole telescope (0.3.2's
`iotaRec`): the step is taken on the telescope's arguments (`iotaUse`),
and carried under `Red.appFn` over the arguments after it
(`derRed_extra`). -/
def iotaRec (env : PEnv) : Nat → (Γ : Ctx) → (c : Name) → (us : List Lev) → (en : Entry) →
    env.env.find? c = some en.info → (allArgs : List Tm) →
    CM env.env (Option (IotaStep env.env Γ (Tm.mkAppN (.const c us) allArgs)))
  | 0, _, _, _, _, _, _ => outOfDepth
  | n + 1, Γ, c, us, en, hfind, allArgs =>
    match hk : en.info.kind with
    | .recursor nP nMot nMin nI _ =>
      if hl : nP + nMot + nMin + nI + 1 ≤ allArgs.length then do
        match ← iotaUse env n Γ c us en hfind nP nMot nMin nI (by rw [en.hrules, hk]; rfl)
            (allArgs.take (nP + nMot + nMin + nI + 1)) (length_take_of_le' hl) with
        | none => pure none
        | some ⟨e', h, strict⟩ =>
          chargeArgs allArgs
          let ⟨r, hr⟩ ← shareApps e' (allArgs.drop (nP + nMot + nMin + nI + 1))
          pure (some ⟨r, (by
            rw [hr]
            have h2 := derRed_extra h (allArgs.drop (nP + nMot + nMin + nI + 1))
            rw [List.take_append_drop] at h2
            exact h2), strict⟩)
      else pure none
    | .defn _ => pure none
    | .induct _ _ _ _ => pure none
    | .ctor _ _ _ => pure none
    | .assumed => pure none

/-- The premises both rules state up to the major, in 0.3.2's order
(`iotaUse`): the use's level count, the stored type's Π binders; then
the major reduced (`whnf`, its `DerRed` the rules' premise on the
major) and handed to `iotaCtor`. -/
def iotaUse (env : PEnv) : Nat → (Γ : Ctx) → (c : Name) → (us : List Lev) → (en : Entry) →
    env.env.find? c = some en.info → (nP nMot nMin nI : Nat) →
    en.info.kind = .recursor nP nMot nMin nI (en.rules.map TRule.rule) → (args : List Tm) →
    args.length = nP + nMot + nMin + nI + 1 →
    CM env.env (Option (IotaStep env.env Γ (Tm.mkAppN (.const c us) args)))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => outOfDepth
  | n + 1, Γ, c, us, en, hfind, nP, nMot, nMin, nI, hk, args, hlen => do
    chargeList us.length
    if hus : us.length = en.info.lparams.length then
      if hp : en.info.type.hasPis (nP + nMot + nMin + nI + 1) = true then
        let ⟨major, hred⟩ ← whnf env n Γ (args.getD (nP + nMot + nMin + nI) (.bvar 0))
        iotaCtor env n Γ c us ⟨en.info, nP, nMot, nMin, nI, en.rules, args, en.ty, en.hty, hfind, hk, hus, hlen, hp⟩ major hred
      else pure none
    else pure none

/-- The major's reduct (0.3.2's `iotaCtor`): its tests and the slot
(`CtorPre.find?`), then `iotaSlot`.

**(0.5.0) ι by K** (`Red.iotaK`, Lean's `to_cnstr_when_K`):
when the
reduct is no constructor application the first two rules can use
(`CtorPre.find?` gives `none`) and the recursor has a K-flagged rule
(the first, `u.rules.find? (·.k)`), the rule's type check on the major
**as it stands** (unreduced): its inferred type, reduced by `whnf` to a
spine `I.{lsI} targs` with a constant head (else no step); the
constructor fabricated at its parameters `rl.ctor.{lsI} (targs.take nP)`,
its inferred type; that type definitionally `I.{lsI} targs` (`yes` steps;
`no` and `unk` do not). The check runs under `attempt`, as `ctorCert`'s
inference does: a reject or decline from inside it is no step; the budget
or depth running out still ends the run. The step's derivation is the
fragment's rule applied to those results; no new message. -/
def iotaCtor (env : PEnv) : Nat → (Γ : Ctx) → (c : Name) → (us : List Lev) →
    (u : RecUse env.env c us) → (major : Tm) →
    TRed env.env Γ (u.args.getD (u.nP + u.nMot + u.nMin + u.nI) (.bvar 0)) major →
    CM env.env (Option (IotaStep env.env Γ (Tm.mkAppN (.const c us) u.args)))
  | 0, _, _, _, _, _, _ => outOfDepth
  | n + 1, Γ, c, us, u, major, hred => do
    chargeList u.rules.length
    chargeSpine major
    match ← CtorPre.find? env Γ u major hred with
    | none =>
      -- (0.5.0) ι by K: the recursor's first K-flagged rule, if any
      match hfr : u.rules.find? (fun r => r.rule.k) with
      | none => do
        -- (0.15.0) structure eta: the major is of a structure type, and becomes its constructor
        match ← etaMajor env Γ ⟨infer env n Γ, whnf env n Γ, sortOf env n, fun a b => defEq env n Γ a b .all⟩ u.rules (u.args.getD (u.nP + u.nMot) (.bvar 0)) major with
        | none => pure none
        | some ⟨m, hm⟩ => match ← CtorPre.find? env Γ u m (DerRed.trans hred hm) with
          | none => pure none
          | some p => iotaSlot env n Γ c us u p
      | some rl =>
        have hmem : rl ∈ u.rules := List.mem_of_find?_eq_some hfr
        have hk : rl.rule.k = true := by simpa using List.find?_some hfr
        let r ← attempt (α := Option (IotaStep env.env Γ (Tm.mkAppN (.const c us) u.args))) do
          let ⟨tM, hinf⟩ ← infer env n Γ u.major
          let ⟨tM', hredT⟩ ← whnf env n Γ tM
          match hs : Tm.spine tM' with
          | (.const I lsI, targs) =>
            chargeArgs targs
            let ⟨c0, hc0⟩ ← shareApps (.const rl.rule.ctor lsI) (targs.take u.nP)
            let ⟨tF, hinfF⟩ ← infer env n Γ c0
            let ⟨t0, ht0⟩ ← shareApps (.const I lsI) targs
            match ← defEq env n Γ tF t0 .all with
            | .yes hdeq =>
              let ⟨rhs, hrhs⟩ ← instL u.ci.lparams us rl.rhs
              let ⟨r, hr⟩ ← shareApps rhs (u.args.take (u.nP + u.nMot + u.nMin))
              pure (some ⟨r, fun o => by
                rw [hr]
                have h1 := hinf o
                have h2 := hredT o
                have h3 := hinfF o
                have h4 := hdeq o
                rw [RecUse.major, ← getD_map_toExpr] at h1
                rw [Tm.eq_of_spine hs, Tm.toExpr_mkAppN] at h2
                rw [hc0, Tm.toExpr_mkAppN, List.map_take] at h3
                rw [ht0, Tm.toExpr_mkAppN] at h4
                rw [Tm.toExpr_mkAppN, Tm.toExpr_mkAppN, hrhs, rl.h, List.map_take]
                exact Sw.Red.iotaK u.hfind u.hkind ((List.length_map _).trans u.hus) (by rw [List.length_map]; exact u.hlen) u.hpis
                  (List.mem_map_of_mem hmem) hk h1 h2 h3 h4, false⟩)
            | _ => pure none
          | _ => pure none
        match r with
        | .ok s => pure s
        | .error (.limit m) => throw (.limit m)
        | .error _ => pure none
    | some p => iotaSlot env n Γ c us u p

/-- With the major's slot a Π with domain `dM` (0.3.2's `iotaSlot`):
**`Red.iotaStrict`** when its case test holds of `dM` (`strictCaseAt`),
else **`Red.iotaSlot`** with its certificate on the constructor's
telescope (`ctorCert`); then the three comparisons both rules share, and
the reduct (`iotaReduct`). -/
def iotaSlot (env : PEnv) : Nat → (Γ : Ctx) → (c : Name) → (us : List Lev) →
    (u : RecUse env.env c us) → CtorPre env.env Γ u →
    CM env.env (Option (IotaStep env.env Γ (Tm.mkAppN (.const c us) u.args)))
  | 0, _, _, _, _, _ => outOfDepth
  | n + 1, Γ, c, us, u, p =>
    match hsl : p.slot with
    | some (.pi dM bM) => do
      chargeStrict env dM
      match strictCaseAt env dM with
      | some ⟨hsc⟩ => do
        match ← threeComparisons env n Γ c us u p.cij p.cty p.hcty p.usj p.margs with
        | none => pure none
        | some ⟨h3⟩ =>
          let ⟨r, hr⟩ ← iotaReduct u (p.toUse dM bM hsl)
          pure (some ⟨r, derRed_iotaStrict u (p.toUse dM bM hsl) hsc h3 hr, true⟩)
      | none => do
        match ← ctorCert env n Γ p.cij p.cty p.hcty p.usj p.margs with
        | none => pure none
        | some ⟨hc⟩ =>
          match ← threeComparisons env n Γ c us u p.cij p.cty p.hcty p.usj p.margs with
          | none => pure none
          | some ⟨h3⟩ =>
            let ⟨r, hr⟩ ← iotaReduct u (p.toUse dM bM hsl)
            pure (some ⟨r, derRed_iotaSlot u (p.toUse dM bM hsl) hc h3 hr, false⟩)
    | _ => pure none

/-- `Red.iotaSlot`'s certificate on the constructor's telescope, in its
premise order (0.3.2's `ctorCert`): the domains its stored type gives
the arguments (`ctorDomains`), the arguments' inferred types
(`inferAll`), each definitionally its domain (`defEqPairs`). A failure
to infer is no certificate; the budget or depth running out still ends
the run. -/
def ctorCert (env : PEnv) : Nat → (Γ : Ctx) → (cij : ConstInfo) → (cty : Tm) → cty.toExpr = cij.type → (usj : List Lev) →
    (margs : List Tm) → CM env.env (Option (PLift (CtorCert env.env Γ cij usj margs)))
  | 0, _, _, _, _, _, _ => outOfDepth
  | n + 1, Γ, cij, cty, hcty, usj, margs => do
    let rd ← ctorDomains cij cty hcty usj margs
    match hd : rd.1 with
    | none => pure none
    | some doms =>
      match ← attempt (inferAll env n Γ margs) with
      | .ok ⟨tys, htl, hi⟩ =>
        match ← defEqPairs env n Γ (tys.zip doms) with
        | some ⟨he⟩ => pure (some ⟨CtorCert.of_inferAll (rd.2.symm.trans (by rw [hd]; rfl)) htl hi he⟩)
        | none => pure none
      | .error (.limit m) => throw (.limit m)
      | .error _ => pure none

/-- The three comparisons of both rules, in their order (0.3.2's
`threeComparisons`): the constructor's levels the recursor's last ones
(the capped `eqListC`, 0.3.2's Boolean `eqList`), its parameters
definitionally the recursor's, then its residual type's index
expressions (`residualIdx`). -/
def threeComparisons (env : PEnv) : Nat → (Γ : Ctx) → (c : Name) → (us : List Lev) →
    (u : RecUse env.env c us) → (cij : ConstInfo) → (cty : Tm) → cty.toExpr = cij.type → (usj : List Lev) → (margs : List Tm) →
    CM env.env (Option (PLift (ThreeCmp env.env Γ u cij usj margs)))
  | 0, _, _, _, _, _, _, _, _, _ => outOfDepth
  | n + 1, Γ, c, us, u, cij, cty, hcty, usj, margs =>
    do
    chargeLevelLists usj (us.drop (us.length - usj.length))
    if hlev : ProvedCore.Level.eqListC (lvs usj) (lvs (us.drop (us.length - usj.length))) = true then
      match ← defEqPairs env n Γ ((margs.take u.nP).zip (u.args.take u.nP)) with
      | none => pure none
      | some ⟨hpar⟩ =>
        let rr ← ctorResidual cij cty hcty usj margs
        match ← residualIdx env n Γ c us u cij usj margs rr.1 rr.2 with
        | none => pure none
        | some ⟨hres⟩ => pure (some ⟨⟨LevelFacts.eqListC_sound hlev, hpar, hres⟩⟩)
    else pure none

/-- The third comparison, on the constructor's residual type (0.3.2's
`residualIdx`). -/
def residualIdx (env : PEnv) : Nat → (Γ : Ctx) → (c : Name) → (us : List Lev) →
    (u : RecUse env.env c us) → (cij : ConstInfo) → (usj : List Lev) → (margs : List Tm) →
    (r : Option Tm) → r.map Tm.toExpr = Expr.piResidual (cij.type.instL cij.lparams (lvs usj)) (margs.map Tm.toExpr) →
    CM env.env (Option (PLift (ResidualOk env.env Γ u cij usj margs)))
  | 0, _, _, _, _, _, _, _, _, _ => outOfDepth
  | n + 1, Γ, c, us, u, cij, usj, margs, some residual, hr =>
    residualAt env n Γ c us u cij usj margs residual hr.symm
  | _ + 1, _, _, _, _, _, _, _, none, _ => pure none

/-- The residual a constant applied to at least the parameter count of
arguments, those after the parameters definitionally the recursor's
index arguments (0.3.2's `residualAt`). -/
def residualAt (env : PEnv) : Nat → (Γ : Ctx) → (c : Name) → (us : List Lev) →
    (u : RecUse env.env c us) → (cij : ConstInfo) → (usj : List Lev) → (margs : List Tm) →
    (residual : Tm) →
    Expr.piResidual (cij.type.instL cij.lparams (lvs usj)) (margs.map Tm.toExpr) = some residual.toExpr →
    CM env.env (Option (PLift (ResidualOk env.env Γ u cij usj margs)))
  | 0, _, _, _, _, _, _, _, _, _ => outOfDepth
  | n + 1, Γ, _, _, u, _, _, _, residual, hres => do
    chargeSpine residual
    match hs : Tm.spine residual with
    | (.const _ _, rargs) =>
      if hn : rargs.length < u.nP then pure none
      else do
        match ← defEqPairs env n Γ ((rargs.drop u.nP).zip
            ((u.args.take (u.nP + u.nMot + u.nMin + u.nI)).drop (u.nP + u.nMot + u.nMin))) with
        | none => pure none
        | some ⟨hidx⟩ => pure (some ⟨ResidualOk.of_spine hres hs (Nat.le_of_not_lt hn) hidx⟩)
    | _ => pure none

/-- Each pair definitionally equal (`DefEq`, once per pair): only `yes`
counts (0.3.2's `defEqPairs`), and no other attempt follows. -/
def defEqPairs (env : PEnv) : Nat → (Γ : Ctx) → (ps : List (Tm × Tm)) →
    CM env.env (Option (PLift (∀ o : LevelOracle, ∀ q ∈ ps, @DefEq _ o env.env Γ.toExprs q.1.toExpr q.2.toExpr)))
  | 0, _, _ => outOfDepth
  | _ + 1, _, [] => pure (some ⟨fun _ _ hq => by simp at hq⟩)
  | n + 1, Γ, (a, b) :: ps => do
    match ← defEq env n Γ a b .yes with
    | .yes h =>
      match ← defEqPairs env n Γ ps with
      | some ⟨hs⟩ => pure (some ⟨fun o q hq => by
          rcases List.mem_cons.mp hq with hq | hq
          · subst hq; exact h o
          · exact hs o q hq⟩)
      | none => pure none
    | _ => pure none

/-- A type with every Π binder at its head removed, reducing at each
step under the binders it passes (0.3.2's `codomain`, 375-385). Read by
no derivation. -/
def codomain (env : PEnv) : Nat → Ctx → Tm → CM env.env Tm
  | 0, _, _ => outOfDepth
  | n + 1, Γ, e => do codomainOf env n Γ (← whnf env n Γ e).1

def codomainOf (env : PEnv) : Nat → Ctx → Tm → CM env.env Tm
  | 0, _, _ => outOfDepth
  | n + 1, Γ, .pi A B => codomain env n (.cons A Γ) B
  | _ + 1, _, e => pure e

/-- **`DefEq env Γ a b`**. When `spec` asks only for a `yes` (ι's
comparisons, and lazy δ trying the arguments first), the checks that
make a failure decisive are skipped. -/
def defEqRaw (env : PEnv) : Nat → (Γ : Ctx) → (a b : Tm) → Ask → CM env.env (R (TEq env.env Γ a b))
  | 0, _, _, _, _ => outOfDepth
  | n + 1, Γ, a, b, spec => do
    tick
    let ⟨a', ha⟩ ← whnfCore env n Γ a
    let ⟨b', hb⟩ ← whnfCore env n Γ b
    let ⟨q2, hq2⟩ ← synEq a' b'
    if h2 : q2 = true then
      return .yes (DerEq.redL ha (DerEq.redR hb (fun _ => by rw [hq2 h2]; exact .refl)))
    match shape a' b' with
    | .sorts u v e1 e2 =>
      chargeLevels u.l v.l
      match hl : ProvedCore.Level.eqD u.l v.l with
      | some true =>
        pure (.yes fun o => by
          subst e1; subst e2
          exact .redL (ha o) (.symm (.redL (hb o) (.symm (.sort (LevelFacts.oracle_eq (LevelFacts.eqD_sound hl)))))))
      | some false => pure .no
      | none => pure (.unk levelCapWhy)
    | .pis A₁ B₁ A₂ B₂ e1 e2 =>
      match ← defEq env n Γ A₁ A₂ spec with
      | .yes hA =>
        let r ← defEq env n (.cons A₂ Γ) B₁ B₂ spec
        pure (r.map fun hB o => by
          subst e1; subst e2
          exact .redL (ha o) (.symm (.redL (hb o) (.symm (.pi (hA o) (hB o))))))
      | .no => pure .no
      | .unk w => pure (.unk w)
    | .lams A₁ b₁ A₂ b₂ e1 e2 =>
      let r ← lamCongr env n Γ A₁ b₁ A₂ b₂ spec
      pure (r.map fun h o => by
        subst e1; subst e2
        exact .redL (ha o) (.symm (.redL (hb o) (.symm (LamOk.defEq h o)))))
    | .other =>
      -- (0.9.0) two numbers: compared as numbers, before a definition is unfolded
      match ← numCmp env Γ (whnfCore env n Γ) a' b' with
      | .yes h => pure (.yes (DerEq.redL ha (DerEq.redR hb h)))
      | .no => pure .no
      | .unk _ =>
        if let some ⟨h⟩ ← sameCall env (defEq env n Γ) (argsEq env n Γ) a b then return .yes h
        let r ← lazyDelta env n Γ a' b' spec
        pure (r.map fun h => DerEq.redL ha (DerEq.redR hb h))

/-- Lazy δ: unfold a definition at the head (`Red.delta` under
`Red.appFn`, by `DefEq.redL`, through `DefEq.symm` on the right), the
later-declared one first; when both sides have the same definition at
its head, first try its arguments (`DefEq.app` down the spine, with
`DefEq.const` at the head). With no definition at either head, the
comparison is structural. -/
def lazyDelta (env : PEnv) : Nat → (Γ : Ctx) → (a b : Tm) → Ask → CM env.env (R (TEq env.env Γ a b))
  | 0, _, _, _, _ => outOfDepth
  | n + 1, Γ, a, b, spec => do
    chargeSpine a
    chargeSpine b
    match deltaHead? env a, deltaHead? env b with
    | none, none => structural env n Γ a b spec
    | some _, none =>
      let ⟨a', ha⟩ ← unfoldHead env a
      let r ← defEq env n Γ a' b spec
      pure (r.map (DerEq.redL (ha Γ)))
    | none, some _ =>
      let ⟨b', hb⟩ ← unfoldHead env b
      let r ← defEq env n Γ a b' spec
      pure (r.map (DerEq.redR (hb Γ)))
    | some ⟨(c, ls, oa), hca⟩, some ⟨(c', ls', ob), hcb⟩ =>
      if hc : c = c' then
        chargeLevelLists ls ls'
        if hl : ProvedCore.Level.eqListC (lvs ls) (lvs ls') = true then
          match ← argsEq env n Γ (Tm.spine a).2 (Tm.spine b).2 .tried with
          | .yes hargs =>
            return .yes (fun o => by
              rw [Tm.headOf_eq hca, Tm.headOf_eq hcb, Tm.toExpr_mkAppN, Tm.toExpr_mkAppN]
              subst hc
              exact defEq_mkAppN (.const (LevelFacts.eqList_oracle (LevelFacts.eqListC_sound hl))) (hargs o))
          | _ => pure ()
        let ⟨a', ha⟩ ← unfoldHead env a
        let ⟨b', hb⟩ ← unfoldHead env b
        let r ← defEq env n Γ a' b' spec
        pure (r.map fun h => DerEq.redL (ha Γ) (DerEq.redR (hb Γ) h))
      else if oa > ob then
        let ⟨a', ha⟩ ← unfoldHead env a
        let r ← defEq env n Γ a' b spec
        pure (r.map (DerEq.redL (ha Γ)))
      else
        let ⟨b', hb⟩ ← unfoldHead env b
        let r ← defEq env n Γ a b' spec
        pure (r.map (DerEq.redR (hb Γ)))

/-- (0.8.0) **η** (`DefEq.eta`): a λ against a term `b` whose type reduces to a Π. The domains are compared, then
the λ's body with `b` applied to the variable, then, as the rule asks, the λ's body's type with the Π's body. No
answer here is decisive: a failure is `unk`. -/
def etaLam (env : PEnv) : Nat → (Γ : Ctx) → (A₁ b₁ b : Tm) → CM env.env (R (TEq env.env Γ (.lam A₁ b₁) b))
  | 0, _, _, _, _ => outOfDepth
  | n + 1, Γ, A₁, b₁, b => do
    let ⟨tb, h1⟩ ← infer env n Γ b
    let ⟨tp, h2⟩ ← whnf env n Γ tb
    match tp, h2 with
    | .pi A₂ B, h2 =>
      match ← defEq env n Γ A₂ A₁ .all with
      | .yes hA =>
        let ⟨bl, hbl⟩ ← liftN 1 b
        let ⟨ba, hba⟩ ← share (.app bl (.bvar 0))
        match ← defEq env n (.cons A₁ Γ) b₁ ba .all with
        | .yes hb =>
          let ⟨t₁, h3⟩ ← infer env n (.cons A₁ Γ) b₁
          match ← defEq env n (.cons A₁ Γ) t₁ B .all with
          | .yes hB => pure (.yes fun o => by
              have h4 := hb o
              rw [hba, Tm.toExpr_app, hbl] at h4
              exact .eta (h1 o) (h2 o) (hA o) h4 (h3 o) (hB o))
          | _ => pure (.unk "η: the λ's body's type was not shown to be the Π's body")
        | .no => pure (.unk "η: the λ's body is not the other side applied")
        | .unk w => pure (.unk ("η: " ++ w))
      | _ => pure (.unk "η: the domains were not shown equal")
    | _, _ => pure (.unk "η: a λ compared with a term whose type does not reduce to a Π")

/-- Both sides head-normal with no definition at the head: η where one is
a λ (`etaTry`), else congruence (`DefEq.app` down the spines,
`DefEq.const` or `refl` at the heads), else proof irrelevance (`leafCheck`,
`orProofs`), or a failure, decisive or not. -/
def structural (env : PEnv) : Nat → (Γ : Ctx) → (a b : Tm) → Ask → CM env.env (R (TEq env.env Γ a b))
  | 0, _, _, _, _ => outOfDepth
  | n + 1, Γ, a, b, spec => do
    if let some ⟨(A₁, b₁), hla⟩ := lamOf? a then
      let r ← etaTry spec (etaLam env n Γ A₁ b₁ b)
      return r.map fun h o => by rw [hla]; exact h o
    if let some ⟨(A₁, b₁), hlb⟩ := lamOf? b then
      let r ← etaTry spec (etaLam env n Γ A₁ b₁ a)
      return r.map fun h o => by rw [hlb]; exact .symm (h o)
    let r : R (TEq env.env Γ a b) ← (do
      let stuckWhy := stuck? env a <|> stuck? env b
      match hsa : Tm.spine a, hsb : Tm.spine b with
      | (h₁, as), (h₂, bs) =>
        chargeHeads h₁ h₂
        match headEq? h₁ h₂, decide (as.length = bs.length) with
        | .unk w, _ => return ← orProofs spec w (leafCheck env n Γ a b)
        | .yes hh, true =>
          match ← argsEq env n Γ as bs spec with
          | .yes hargs =>
            return .yes (fun o => by
              rw [Tm.eq_of_spine hsa, Tm.eq_of_spine hsb, Tm.toExpr_mkAppN, Tm.toExpr_mkAppN]
              exact defEq_mkAppN (hh env.env Γ o) (hargs o))
          | .no =>
            match stuckWhy with
            | some w => return ← orProofs spec w (leafCheck env n Γ a b)
            | none =>
              if spec.onlyYes then return .no
              let r ← leafCheck env n Γ a b
              return r.map fun h o => (h o).1
          | .unk w => return ← orProofs spec (stuckWhy.getD w) (leafCheck env n Γ a b)
        | _, _ =>
          match stuckWhy with
          | some w => return ← orProofs spec w (leafCheck env n Γ a b)
          | none =>
            if spec.onlyYes then return .no
            let r ← leafCheck env n Γ a b
            return r.map fun h o => (h o).1)
    match r with
    | .yes h => pure (.yes h)
    | r =>
      -- (0.15.0) structure eta, when nothing else has shown it. A failure leaves the answer as it was
      match ← etaCompare env Γ ⟨infer env n Γ, whnf env n Γ, sortOf env n, fun a b => defEq env n Γ a b .all⟩ (decide (spec = .tried)) etaCap a b with
      | some ⟨h⟩ => pure (.yes h)
      | none => pure r

/-- The arguments of two spines, pairwise (`DefEq.app`, once per
argument). One decisive `no` decides: the heads are rigid. -/
def argsEq (env : PEnv) : Nat → (Γ : Ctx) → (as bs : List Tm) → Ask →
    CM env.env (R (TArgs env.env Γ as bs))
  | 0, _, _, _, _ => outOfDepth
  | _ + 1, _, [], [], _ => pure (.yes fun _ => .nil)
  | n + 1, Γ, x :: xs, y :: ys, spec => do
    match ← defEq env n Γ x y spec with
    | .yes hxy =>
      let r ← argsEq env n Γ xs ys spec
      pure (r.map fun hs o => .cons (hxy o) (hs o))
    | .no => pure .no
    | .unk w =>
      if spec.onlyYes then pure (.unk w)
      else
        match ← argsEq env n Γ xs ys spec with
        | .no => pure .no
        | _ => pure (.unk w)
  | _ + 1, _, _, _, _ => pure .no

/-- **λ congruence** (`DefEq.lams` over `DefEqLams`): the domains, then
the bodies under the right domain (`lamBodies`); on a decisive failure,
proof irrelevance between the two λs (`leafCheck`). -/
def lamCongr (env : PEnv) : Nat → (Γ : Ctx) → (A₁ b₁ A₂ b₂ : Tm) → Ask →
    CM env.env (R (TLamOk env.env Γ (.lam A₁ b₁) (.lam A₂ b₂)))
  | 0, _, _, _, _, _, _ => outOfDepth
  | n + 1, Γ, A₁, b₁, A₂, b₂, spec => do
    let rd ← defEq env n Γ A₁ A₂ spec
    let r : R (TLamOk env.env Γ (.lam A₁ b₁) (.lam A₂ b₂)) ← match rd with
      | .yes hA => do
        let rb ← lamBodies env n (.cons A₂ Γ) b₁ b₂ spec
        pure (rb.map (TLamOk.outer hA))
      | .no => pure .no
      | .unk w => pure (.unk w)
    match r with
    | .no =>
      if spec.onlyYes then pure .no
      else do
        let rl ← leafCheck env n Γ (.lam A₁ b₁) (.lam A₂ b₂)
        pure (rl.map fun h o => .inr (h o))
    | r => pure r

/-- The bodies of two λs, under the right domain: `DefEqLams.outer` (or
`.refl`) while both are syntactic λs, else the bodies and their types
(`DefEqLams.inner`'s premises). -/
def lamBodies (env : PEnv) : Nat → (Γ : Ctx) → (b₁ b₂ : Tm) → Ask → CM env.env (R (TLamOk env.env Γ b₁ b₂))
  | 0, _, _, _, _ => outOfDepth
  | n + 1, Γ, .lam A₁ c₁, .lam A₂ c₂, spec => do
    let ⟨q, hq⟩ ← synEq (.lam A₁ c₁) (.lam A₂ c₂)
    if h : q = true then
      return .yes (fun _ => .inl (by rw [hq h]; exact .refl))
    lamCongr env n Γ A₁ c₁ A₂ c₂ spec
  | n + 1, Γ, b₁, b₂, spec => do
    match ← defEq env n Γ b₁ b₂ spec with
    | .yes hd =>
      let rt ← bodiesTyped env n Γ b₁ b₂ spec
      pure (rt.map fun ht o => .inr ⟨hd o, ht o⟩)
    | .no => pure .no
    | .unk w => pure (.unk w)

/-- `DefEqLams.inner`'s typed premise: the two bodies' inferred types,
definitionally equal. Lean's kernel does not compare them, so a failure
here is never decisive. -/
def bodiesTyped (env : PEnv) : Nat → (Γ : Ctx) → (b₁ b₂ : Tm) → Ask → CM env.env (R (TTyped env.env Γ b₁ b₂))
  | 0, _, _, _, _ => outOfDepth
  | n + 1, Γ, b₁, b₂, spec => do
    let r ← attempt (α := R (TTyped env.env Γ b₁ b₂)) do
      let ⟨t₁, h₁⟩ ← infer env n Γ b₁
      let ⟨t₂, h₂⟩ ← infer env n Γ b₂
      let d ← defEq env n Γ t₁ t₂ spec
      pure (d.map fun hd o => ⟨t₁.toExpr, t₂.toExpr, h₁ o, h₂ o, hd o⟩)
    match r with
    | .ok (.yes h) => pure (.yes h)
    | .ok _ => pure (.unk "λ congruence: the bodies' types (a premise of DefEqLams.inner) were not shown equal")
    | .error (.limit m) => throw (.limit m)
    | .error e => pure (.unk s!"λ congruence: a body could not be typed: {e.msg}")

/-- A decisive failure, unless proof irrelevance (`DefEq.proofIrrel`)
makes the two sides equal, or structure η (not a rule of the fragment)
might. A sort or a Π is a type: never a proof, never a structure's value. -/
def leafCheck (env : PEnv) : Nat → (Γ : Ctx) → (a b : Tm) → CM env.env (R (Leaf env.env Γ a b))
  | 0, _, _, _ => outOfDepth
  | n + 1, Γ, a, b => do
    if isTypeForm a || isTypeForm b then return .no
    match ← attempt (proofOrData env n Γ a b) with
    | .ok r => pure r
    | .error (.limit m) => throw (.limit m)
    | .error e => pure (.unk s!"a compared term could not be typed: {e.msg}")

/-- Are the two sides proofs (`DefEq.proofIrrel`: each one's type has
type `Prop`)? Both proofs: equal when their types are, the comparison
Lean's kernel makes, kept here as a guard on the rule and returned as
`DefEqLams.inner`'s typed premise. Data: not equal, unless their type
has one constructor (structure η or unit η, not rules of the fragment)
or is stuck. Undetermined: `unk`. -/
def proofOrData (env : PEnv) : Nat → (Γ : Ctx) → (a b : Tm) → CM env.env (R (Leaf env.env Γ a b))
  | 0, _, _, _ => outOfDepth
  | n + 1, Γ, a, b => do
    let ⟨ta, hta⟩ ← infer env n Γ a
    let ⟨ua, hua⟩ ← sortOf env n Γ ta
    chargeLevels ua.l (.succ .zero)
    if ProvedCore.Level.leC (.succ .zero) ua.l then
      let tw ← codomain env n Γ ta
      chargeSpine tw
      if let some w := stuck? env tw then return .unk w
      if headIsOneCtorType env tw || headIsOneCtorCtor env a || headIsOneCtorCtor env b then
        return .unk (if Switch.on then "structure η: the compared terms' type (or its codomain) has one constructor, and with structure eta too they were not shown equal"
          else "structure η: the compared terms' type (or its codomain) has one constructor; structure η is not a rule of the fragment")
      return .no
    if hza : ProvedCore.Level.eqC ua.l .zero = true then
      let ⟨tb, htb⟩ ← infer env n Γ b
      let ⟨ub, hub⟩ ← sortOf env n Γ tb
      chargeLevels ub.l (.succ .zero)
      if ProvedCore.Level.leC (.succ .zero) ub.l then return .no
      if hzb : ProvedCore.Level.eqC ub.l .zero = true then
        let d ← defEq env n Γ ta tb .all
        return d.map fun hd o => by
          obtain ⟨sa, h1, h2⟩ := hua
          obtain ⟨sb, h3, h4⟩ := hub
          exact ⟨.proofIrrel (hta o) (h1 o) (h2 o) (LevelFacts.oracle_eq (LevelFacts.eqC_sound hza))
              (htb o) (h3 o) (h4 o) (LevelFacts.oracle_eq (LevelFacts.eqC_sound hzb)),
            ta.toExpr, tb.toExpr, hta o, htb o, hd o⟩
      else
        return .unk "proof irrelevance: whether the compared terms are proofs depends on a universe parameter"
    else
      return .unk "proof irrelevance: whether the compared terms are proofs depends on a universe parameter"

/-- **`Infer env Γ e T`** (0.8.0): looked up, else worked out (`inferRaw`) and kept with its derivation. Asked and kept in the part of the context that `e` needs (`place`), else in the first entries that it can reach (`part`), and
put back in the whole (`Place.up`), so a kept answer serves in every context with that part. A term of one node and a small one of variables, sorts and binders (`Tm.easy`) are not
kept. -/
def infer (env : PEnv) : Nat → (Γ : Ctx) → (e : Tm) → CM env.env {T : Tm // TDer env.env Γ e T}
  | 0, _, _ => outOfDepth
  | n + 1, Γ, e => do
    if e.size ≤ 1 || e.easy then return ← inferRaw env n Γ e
    placed env Γ e fun ⟨P, x, _, hx, _⟩ => do
      let k := keyHash P.G x
      let known := (← get).infers.getD k []
      let ⟨T, h⟩ ← match findInfer P.G x known with
        | some r => do tick; pure r
        | none =>
          let ⟨T, h⟩ ← inferRaw env n P.G x
          modify fun s => { s with infers := s.infers.put k ⟨P.G, x, T, h⟩ }
          pure ⟨T, h⟩
      match ← P.back T with
      | some ⟨T', hT⟩ => pure (some ⟨T', P.infer hx hT h⟩)
      | none => pure none

/-- β, ζ and ι at the head (0.8.0): looked up, else worked out (`whnfCoreRaw`) and kept, as `infer`. (0.9.0) `Nat.ble` and
`Nat.beq` of two numbers are worked out by arithmetic (`numRed`), and what was worked out around an attempt at arithmetic
that ran out of its bounds is not kept. (0.19.0) Nor what was worked out around anything else that was only tried and ran
out (`MemoSt.cuts`, which counts both): a step of ι may be missing for that alone. -/
def whnfCore (env : PEnv) : Nat → (Γ : Ctx) → (e : Tm) → CM env.env {e' : Tm // TRed env.env Γ e e'}
  | 0, _, _ => outOfDepth
  | n + 1, Γ, e => do
    if worthKeeping e then
      placed env Γ e fun ⟨P, x, _, hx, _⟩ => do
        let k := keyHash P.G x
        let (known, cuts) ← modifyGet fun s => ((s.cores.getD k [], s.cuts), s)
        let ⟨r, h⟩ ← match findRed P.G x known with
          | some r => do tick; pure r
          | none =>
            let ⟨r, h⟩ ← match ← numRed env P.G (whnfCore env n P.G) x with
              | some r => pure r
              | none => whnfCoreRaw env n P.G x
            if (← get).cuts = cuts then modify fun s => { s with cores := s.cores.put k ⟨P.G, x, r, h⟩ }
            pure ⟨r, h⟩
        match ← P.back r with
        | some ⟨r', hr⟩ => pure (some ⟨r', P.red hx hr h⟩)
        | none => pure none
    else whnfCoreRaw env n Γ e

/-- Full head reduction (0.8.0): looked up, else worked out (`whnfRaw`) and kept, as `infer`. -/
def whnf (env : PEnv) : Nat → (Γ : Ctx) → (e : Tm) → CM env.env {e' : Tm // TRed env.env Γ e e'}
  | 0, _, _ => outOfDepth
  | n + 1, Γ, e => do
    if worthKeeping e then
      placed env Γ e fun ⟨P, x, _, hx, _⟩ => do
        let k := keyHash P.G x
        let (known, cuts) ← modifyGet fun s => ((s.whnfs.getD k [], s.cuts), s)
        let ⟨r, h⟩ ← match findRed P.G x known with
          | some r => do tick; pure r
          | none =>
            let ⟨r, h⟩ ← whnfRaw env n P.G x
            if (← get).cuts = cuts then modify fun s => { s with whnfs := s.whnfs.put k ⟨P.G, x, r, h⟩ }
            pure ⟨r, h⟩
        match ← P.back r with
        | some ⟨r', hr⟩ => pure (some ⟨r', P.red hx hr h⟩)
        | none => pure none
    else whnfRaw env n Γ e

/-- (0.19.0) What `guess` says of `e`, the parts that it went through charged as a list is. -/
def guessed (env : PEnv) (Γ : Ctx) (e : Tm) : CM env.env Guess := do
  let (g, w) := guess env guessSteps Γ e 0
  chargeList w
  pure g

/-- (0.19.0) Two terms that may be proofs (`guess`), compared by proof irrelevance before either is reduced. Only a yes is an answer. It is tried on a quarter of the ticks that are left, since the ordinary comparison follows; on a sixteenth when
that ran out of them once before in this run, on a 36th after two times, and so on: all the tries that run out of what they were given so take less than half of the ticks, however often the same is asked. (One that ends without a yes before that costs what it used, and is not counted.) It is not tried where one of them is known to be no proof. `.error true`: a full comparison, which asks this again where nothing else has shown the two equal, passed it over, since of neither term it is known. -/
def proofsFirst (env : PEnv) (full : Bool) : Nat → (Γ : Ctx) → (a b : Tm) → CM env.env (Except Bool (PLift (TEq env.env Γ a b)))
  | 0, _, _, _ => outOfDepth
  | n + 1, Γ, a, b => do
    let ga ← guessed env Γ a
    if ga = .data then return .error false
    let gb ← guessed env Γ b
    if gb = .data then return .error false
    if full && ga = .open_ && gb = .open_ then return .error true
    let s ← get
    let give := s.left / (4 * (s.proofsOut + 1) ^ 2)
    match ← trying give (leafCheck env n Γ a b) with
    | .yes h => pure (.ok ⟨fun o => (h o).1⟩)
    | _ =>
      modify fun t => if s.left - t.left ≥ give then { t with proofsOut := t.proofsOut + 1 } else t
      pure (.error false)

/-- **`DefEq env Γ a b`** (0.8.0): looked up, else worked out (`defEqRaw`); a `yes` is kept with its derivation, as
`infer`. -/
def defEq (env : PEnv) : Nat → (Γ : Ctx) → (a b : Tm) → Ask → CM env.env (R (TEq env.env Γ a b))
  | 0, _, _, _, _ => outOfDepth
  | n + 1, Γ, a, b, spec => do
    let ⟨q, hq⟩ ← synEq a b
    if h : q = true then return .yes (fun _ => by rw [hq h]; exact .refl)
    if a.easy && b.easy then return ← defEqRaw env n Γ a b spec
    let ⟨P, x, y, hx, hy⟩ ← place env Γ a b
    let k := mixHash (keyHash P.G x) y.hcode
    let known := (← get).eqs.getD k []
    match findEq P.G x y known with
    | some ⟨h⟩ => do tick; pure (.yes (P.eq hx hy h))
    | none =>
      match findNeq P.G x y spec.rank ((← get).neqs.getD k []) with
      | some why => do tick; pure (match why with | none => .no | some w => .unk w)
      | none =>
        let cuts := (← get).cuts
        let keep (passed : Bool) (why : Option String) : CM env.env Unit := do
          if (← get).cuts = cuts then modify fun s => { s with neqs := s.neqs.put k ⟨P.G, x, y, spec.rank, passed, why⟩ }
        match ← proofsFirst env (decide (spec = .all)) n P.G x y with
        | .ok ⟨h⟩ =>
          modify fun s => { s with eqs := s.eqs.put k ⟨P.G, x, y, h⟩ }
          pure (.yes (P.eq hx hy h))
        | .error passed =>
          match ← defEqRaw env n P.G x y spec with
          | .yes h =>
            modify fun s => { s with eqs := s.eqs.put k ⟨P.G, x, y, h⟩ }
            pure (.yes (P.eq hx hy h))
          | .no => do keep passed none; pure .no
          | .unk w => do keep passed (some w); pure (.unk w)

end

/-- **Which rule the proved ι step takes** at `c.{us}` applied to `args`
(test tooling, read by no theorem): `some true` when `iotaSlot` returned
`Red.iotaStrict`'s derivation, `some false` for `Red.iotaSlot`'s or
(0.5.0) `iotaCtor`'s `Red.iotaK`, `none` when ι does not fire. It is `iota`'s own path (`iotaRec` on the stored
entry), with the tag `iotaSlot` sets beside the derivation it builds. -/
def iotaRule (env : PEnv) (n : Nat) (Γ : Ctx) (c : Name) (us : List Lev) (args : List Tm) :
    CM env.env (Option Bool) :=
  match env.find? c with
  | some ⟨en, hen⟩ => do
    let r ← iotaRec env n Γ c us en hen args
    pure (r.map (·.strict))
  | none => pure none

end ProvedCore
