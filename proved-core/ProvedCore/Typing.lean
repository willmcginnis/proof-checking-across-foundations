/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.1.0 (2026-11-29). Adapted from the small checker's
`checker/Checker/Typing.lean` at commit a87db5ac1: the same functions, in
the same order of steps; inference, reduction and equality return the fragment's derivation with
each successful answer (a failure carries none). Changed in proved-core 0.5.0 (2026-12-03): ι by K
(`Red.iotaK`) in `iotaCtor`, which checker 0.3.2 does not take.
-/
import ProvedCore.Reduce
import ProvedCore.LevelFacts
import ProvedCore.Iota

/-!
# Type inference and definitional equality, proved by construction

`infer` returns a type with its `Infer` derivation, `sortOf` a level with
the `Infer`/`Red` pair every rule uses for "is a type", `defEq` an answer
whose `yes` carries a `DefEq` derivation (`Rules.lean`). Each case
returns where the small checker's case returns, with the rule applied to
the sub-calls' derivations:

| function | rules |
|---|---|
| `whnfCore`, `headStep` | `Red.beta`, `Red.zeta` under `Red.appFn` (`red_mkAppN`), `Red.trans`, `Red.refl` |
| `iota` … `iotaSlot` | `Red.iotaStrict` or `Red.iotaSlot` (`Iota.lean`), or (0.5.0, `iotaCtor`) `Red.iotaK`, under `Red.appFn` for the arguments after the telescope |
| `ctorCert`, `inferAll` | `Red.iotaSlot`'s `Infer`/`DefEq` premises on the constructor's telescope |
| `threeComparisons`, `residualIdx`, `residualAt`, `defEqPairs` | the two rules' shared `DefEq` premises |
| `whnf` | `whnfCore`, then `Red.delta` (`unfold?`), repeated |
| `infer` | `Infer.bvar`, `.sort`, `.const`, `.app`, `.lam`, `.pi`, `.letE` |
| `defEq` | `DefEq.refl`; `redL` with β/ζ/ι on each side (`symm` on the right); `sort`; `pi`; λ telescopes (`lams`) |
| `lazyDelta` | `redL` with δ on either side; same head: `const` and `app` down the spine |
| `structural` | `app` down the spine, `const` or `refl` at the head |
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

**Depth, as checker 0.3.2.** Head reduction is in the mutual block and
takes the derivation depth `n` and the context Γ (0.3.2's
`checker/Checker/Typing.lean` 213-248): its steps are bounded by the
depth of the derivation it serves, not by a fixed count, so the core
runs out of depth where 0.3.2 does. `headStep`'s constant case is ι:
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

open Fragment

/-- The leaf's result: `DefEq.proofIrrel`, with the two types it
compared (`DefEqLams.inner`'s typed premise). -/
abbrev Leaf (env : Env) (Γ : List Expr) (a b : Expr) : Prop :=
  ∀ o : LevelOracle, @DefEq o env Γ a b ∧
    ∃ t₁ t₂, @Infer o env Γ a t₁ ∧ @Infer o env Γ b t₂ ∧ @DefEq o env Γ t₁ t₂

/-- The failure for a term that should reduce to `what` and does not:
a decline at a stuck head, a reject at a rigid one. -/
def notA {α : Type} (env : PEnv) (e : Expr) (what : String) : CM α :=
  match stuck? env e with
  | some why => decline why
  | none => reject s!"expected {what}"

def isTypeForm : Expr → Bool
  | .sort _ => true
  | .pi .. => true
  | _ => false

def isLam : Expr → Bool
  | .lam .. => true
  | _ => false

/-- Is the constant an inductive type former whose block has one
constructor (the types where Lean's structure η and unit η apply)? An
accepted block's constructors are the specification's; a declined
block's are its record's. (0.3.2's `isOneCtorType`, `Typing.lean` 82-87.) -/
def isOneCtorType (env : PEnv) (c : Name) : Bool :=
  match env.role? c with
  | some ⟨⟨_, _, .induct _ _ ctors _⟩, _, _⟩ => ctors.length == 1
  | some ⟨_, .assumedType oneCtor .., _⟩ => oneCtor
  | _ => false

/-- Is `e` headed by such a type former? -/
def headIsOneCtorType (env : PEnv) (e : Expr) : Bool :=
  match headOf e with
  | .const c _ => isOneCtorType env c
  | _ => false

/-- Is `e` headed by a constructor of such a type? -/
def headIsOneCtorCtor (env : PEnv) (e : Expr) : Bool :=
  match headOf e with
  | .const c _ =>
    match env.role? c with
    | some ⟨⟨_, _, .ctor I _ _⟩, _, _⟩ => isOneCtorType env I
    | some ⟨_, .assumedCtor I _, _⟩ => isOneCtorType env I
    | _ => false
  | _ => false

/-- The decline for a level comparison above the procedure's cap (0.3.2's text). -/
def levelCapWhy : String :=
  "levels: a comparison with more split parameters than the level procedure's cap"

/-- One δ step at the head; called only where `deltaHead?` found a
definition there. -/
def unfoldHead (env : PEnv) (e : Expr) : CM {e' : Expr // ∀ Γ, DerRed env.env Γ e e'} := do
  match ← unfold? env e with
  | some x => pure x
  | none => decline "internal: no δ step at a definition's head"

/-- Do two spine heads agree? The same variable (`DefEq.refl`), or the
same constant at levels the procedure calls equal (`DefEq.const`):
`yes`; `unk` when the levels' comparison is above the cap (0.3.2's
`eqListD`); else `no`. -/
def headEq? (h₁ h₂ : Expr) : R (∀ env Γ, DerEq env Γ h₁ h₂) :=
  match h₁, h₂ with
  | .bvar i, .bvar j => if hij : i = j then .yes (fun _ _ _ => by subst hij; exact .refl) else .no
  | .const c ls, .const c' ls' =>
    if hc : c = c' then
      match hl : ProvedCore.Level.eqListD ls ls' with
      | some true =>
        .yes (fun _ _ _ => by subst hc; exact .const (LevelFacts.eqList_oracle (LevelFacts.eqListD_sound hl)))
      | some false => .no
      | none => .unk levelCapWhy
    else .no
  | _, _ => .no

/-- The heads `defEq` compares after reducing both sides, with the
equations that say so. -/
inductive Shape (a b : Expr) where
  | sorts (u v : Level) (ha : a = .sort u) (hb : b = .sort v)
  | pis (A₁ B₁ A₂ B₂ : Expr) (ha : a = .pi A₁ B₁) (hb : b = .pi A₂ B₂)
  | lams (A₁ b₁ A₂ b₂ : Expr) (ha : a = .lam A₁ b₁) (hb : b = .lam A₂ b₂)
  | other

def shape : (a b : Expr) → Shape a b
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
structure IotaStep (env : Env) (Γ : List Expr) (e : Expr) where
  e' : Expr
  h : DerRed env Γ e e'
  strict : Bool

mutual

/-- **`Infer env Γ e T`**, case by case. -/
def infer (env : PEnv) : Nat → (Γ : List Expr) → (e : Expr) → CM {T : Expr // Der env.env Γ e T}
  | 0, _, _ => outOfDepth
  | _ + 1, Γ, .bvar i => do
    tick
    match h : Γ[i]? with
    | some A =>
      let ⟨T, hT⟩ ← liftN (i + 1) A
      pure ⟨T, fun _ => by subst hT; exact .bvar h⟩
    | none => reject s!"a bound variable (index {i}) with no binder"
  | _ + 1, _, .sort u => do
    tick
    pure ⟨.sort (.succ u), fun _ => .sort⟩
  | _ + 1, _, .const c ls => do
    tick
    match env.find? c with
    | none => reject s!"unknown constant {c}"
    | some ⟨en, hf⟩ =>
      if hl : ls.length = en.info.lparams.length then
        let ⟨T, hT⟩ ← instL en.info.lparams ls en.info.type
        pure ⟨T, fun _ => by subst hT; exact .const hf hl⟩
      else reject s!"{c} has {en.info.lparams.length} universe parameters but is used at {ls.length} levels"
  | n + 1, Γ, .app f a => do
    tick
    let ⟨tf0, hf⟩ ← infer env n Γ f
    let ⟨tf, hr⟩ ← whnf env n Γ tf0
    match tf, hr with
    | .pi A B, hr =>
      let ⟨ta, ha⟩ ← infer env n Γ a
      match ← defEq env n Γ ta A false with
      | .yes hd =>
        let ⟨T, hT⟩ ← inst B a
        pure ⟨T, fun o => by subst hT; exact .app (hf o) (hr o) (ha o) (hd o)⟩
      | .no => reject "an argument's type is not the function's domain"
      | .unk why => decline why
    | tf, _ => notA env tf "a function type"
  | n + 1, Γ, .lam A b => do
    tick
    let ⟨_, hs⟩ ← sortOf env n Γ A
    let ⟨bt, hb⟩ ← infer env n (A :: Γ) b
    pure ⟨.pi A bt, fun o => by
      obtain ⟨s, h1, h2⟩ := hs
      exact .lam (h1 o) (h2 o) (hb o)⟩
  | n + 1, Γ, .pi A B => do
    tick
    let ⟨u, hu⟩ ← sortOf env n Γ A
    let ⟨v, hv⟩ ← sortOf env n (A :: Γ) B
    pure ⟨.sort (.imax u v), fun o => by
      obtain ⟨s, h1, h2⟩ := hu
      obtain ⟨t, h3, h4⟩ := hv
      exact .pi (h1 o) (h2 o) (h3 o) (h4 o)⟩
  | n + 1, Γ, .letE T v b => do
    tick
    let ⟨_, hs⟩ ← sortOf env n Γ T
    let ⟨tv, hv⟩ ← infer env n Γ v
    match ← defEq env n Γ tv T false with
    | .yes hd =>
      let ⟨b', hb'⟩ ← inst b v
      let ⟨B, hB⟩ ← infer env n Γ b'
      pure ⟨B, fun o => by
        subst hb'
        obtain ⟨s, h1, h2⟩ := hs
        exact .letE (h1 o) (h2 o) (hv o) (hd o) (hB o)⟩
    | .no => reject "a let value's type is not its annotation"
    | .unk why => decline why

/-- `Infer env Γ A s` and `Red env Γ s (sort u)`: the premise every rule
uses to say "`A` is a type", returning `u`. -/
def sortOf (env : PEnv) : Nat → (Γ : List Expr) → (A : Expr) →
    CM {u : Level // ∃ s, Der env.env Γ A s ∧ DerRed env.env Γ s (.sort u)}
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
def inferAll (env : PEnv) : Nat → (Γ : List Expr) → (as : List Expr) →
    CM {ts : List Expr // ts.length = as.length ∧
      ∀ o : LevelOracle, ∀ q ∈ as.zip ts, @Infer o env.env Γ q.1 q.2}
  | 0, _, _ => outOfDepth
  | _ + 1, _, [] => pure ⟨[], rfl, fun _ _ hq => by simp at hq⟩
  | n + 1, Γ, a :: as => do
    let ⟨t, ht⟩ ← infer env n Γ a
    let ⟨ts, hl, hs⟩ ← inferAll env n Γ as
    pure ⟨t :: ts, by simp [hl], fun o =>
      forall_zip_cons (R := fun x y => @Infer o env.env Γ x y) (ht o) (hs o)⟩

/-- β and ζ (and, from 0.3.0, ι) at the head, repeated: `Red.trans`
of the steps `headStep` takes, `Red.refl` when none applies (0.3.2's
`whnfCore`, `checker/Checker/Typing.lean` 213-223). -/
def whnfCore (env : PEnv) : Nat → (Γ : List Expr) → (e : Expr) → CM {e' : Expr // DerRed env.env Γ e e'}
  | 0, _, _ => outOfDepth
  | n + 1, Γ, e => do
    tick
    match hs : spine e with
    | (h, args) =>
      match ← headStep env n Γ h args with
      | some ⟨e1, h1⟩ =>
        let ⟨e2, h2⟩ ← whnfCore env n Γ e1
        pure ⟨e2, fun o => by rw [eq_of_spine hs]; exact .trans (h1 o) (h2 o)⟩
      | none => pure ⟨e, DerRed.refl⟩

/-- One head step of the spine with head `h` and arguments `args`:
`Red.beta` at a λ head, `Red.zeta` at a `let` head, each under
`Red.appFn` for the arguments it does not consume (`red_mkAppN`), ι at
a constant head (`iota`). `none` when no step applies (0.3.2's
`headStep`, 225-236). -/
def headStep (env : PEnv) : Nat → (Γ : List Expr) → (h : Expr) → (args : List Expr) →
    CM (Option {e' : Expr // DerRed env.env Γ (Expr.mkAppN h args) e'})
  | 0, _, _, _ => outOfDepth
  | _ + 1, _, .lam _ b, a :: rest => do
    let ⟨b', hb⟩ ← inst b a
    pure (some ⟨Expr.mkAppN b' rest, fun o => by
      rw [Expr.mkAppN_cons]
      subst hb
      exact red_mkAppN rest .beta⟩)
  | _ + 1, _, .letE _ v b, args => do
    let ⟨b', hb⟩ ← inst b v
    pure (some ⟨Expr.mkAppN b' args, fun o => by
      subst hb
      exact red_mkAppN args .zeta⟩)
  | n + 1, Γ, .const c us, args => iota env n Γ c us args
  | _ + 1, _, _, _ => pure none

/-- Full head reduction: `whnfCore`, then `Red.delta` at the head,
repeated (0.3.2's `whnf`, 240-248). -/
def whnf (env : PEnv) : Nat → (Γ : List Expr) → (e : Expr) → CM {e' : Expr // DerRed env.env Γ e e'}
  | 0, _, _ => outOfDepth
  | n + 1, Γ, e => do
    let ⟨e1, h1⟩ ← whnfCore env n Γ e
    match ← unfold? env e1 with
    | some ⟨e2, h2⟩ =>
      let ⟨e3, h3⟩ ← whnf env n Γ e2
      pure ⟨e3, DerRed.trans (DerRed.trans h1 (h2 Γ)) h3⟩
    | none => pure ⟨e1, h1⟩

/-- ι at the head `c.{us}` of a spine with arguments `allArgs` (0.3.2's
`iota`): when `c` is stored, `iotaRec` on its entry (its rule tag
dropped). -/
def iota (env : PEnv) : Nat → (Γ : List Expr) → (c : Name) → (us : List Level) → (allArgs : List Expr) →
    CM (Option {e' : Expr // DerRed env.env Γ (Expr.mkAppN (.const c us) allArgs) e'})
  | 0, _, _, _, _ => outOfDepth
  | n + 1, Γ, c, us, allArgs =>
    match env.find? c with
    | some ⟨en, hen⟩ => do
      match ← iotaRec env n Γ c us en.info hen allArgs with
      | some s => pure (some ⟨s.e', s.h⟩)
      | none => pure none
    | none => pure none

/-- A stored recursor applied to at least its whole telescope (0.3.2's
`iotaRec`): the step is taken on the telescope's arguments (`iotaUse`),
and carried under `Red.appFn` over the arguments after it
(`derRed_extra`). -/
def iotaRec (env : PEnv) : Nat → (Γ : List Expr) → (c : Name) → (us : List Level) → (ci : ConstInfo) →
    env.env.find? c = some ci → (allArgs : List Expr) →
    CM (Option (IotaStep env.env Γ (Expr.mkAppN (.const c us) allArgs)))
  | 0, _, _, _, _, _, _ => outOfDepth
  | n + 1, Γ, c, us, ci, hfind, allArgs =>
    match hk : ci.kind with
    | .recursor nP nMot nMin nI rules =>
      if hl : nP + nMot + nMin + nI + 1 ≤ allArgs.length then do
        match ← iotaUse env n Γ c us ci hfind nP nMot nMin nI rules hk
            (allArgs.take (nP + nMot + nMin + nI + 1)) (length_take_of_le' hl) with
        | none => pure none
        | some ⟨e', h, strict⟩ =>
          pure (some ⟨Expr.mkAppN e' (allArgs.drop (nP + nMot + nMin + nI + 1)), (by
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
def iotaUse (env : PEnv) : Nat → (Γ : List Expr) → (c : Name) → (us : List Level) → (ci : ConstInfo) →
    env.env.find? c = some ci → (nP nMot nMin nI : Nat) → (rules : List RecRule) →
    ci.kind = .recursor nP nMot nMin nI rules → (args : List Expr) →
    args.length = nP + nMot + nMin + nI + 1 →
    CM (Option (IotaStep env.env Γ (Expr.mkAppN (.const c us) args)))
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => outOfDepth
  | n + 1, Γ, c, us, ci, hfind, nP, nMot, nMin, nI, rules, hk, args, hlen =>
    if hus : us.length = ci.lparams.length then
      if hp : ci.type.hasPis (nP + nMot + nMin + nI + 1) = true then do
        let ⟨major, hred⟩ ← whnf env n Γ (args.getD (nP + nMot + nMin + nI) (.bvar 0))
        iotaCtor env n Γ c us ⟨ci, nP, nMot, nMin, nI, rules, args, hfind, hk, hus, hlen, hp⟩ major hred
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
def iotaCtor (env : PEnv) : Nat → (Γ : List Expr) → (c : Name) → (us : List Level) →
    (u : RecUse env.env c us) → (major : Expr) →
    DerRed env.env Γ (u.args.getD (u.nP + u.nMot + u.nMin + u.nI) (.bvar 0)) major →
    CM (Option (IotaStep env.env Γ (Expr.mkAppN (.const c us) u.args)))
  | 0, _, _, _, _, _, _ => outOfDepth
  | n + 1, Γ, c, us, u, major, hred => do
    match ← CtorPre.find? env Γ u major hred with
    | none =>
      -- (0.5.0) ι by K: the recursor's first K-flagged rule, if any
      match hfr : u.rules.find? (fun r => r.k) with
      | none => pure none
      | some rl =>
        have hmem : rl ∈ u.rules := List.mem_of_find?_eq_some hfr
        have hk : rl.k = true := by simpa using List.find?_some hfr
        let r ← attempt (α := Option (IotaStep env.env Γ (Expr.mkAppN (.const c us) u.args))) do
          let ⟨tM, hinf⟩ ← infer env n Γ u.major
          let ⟨tM', hredT⟩ ← whnf env n Γ tM
          match hs : spine tM' with
          | (.const I lsI, targs) =>
            let ⟨tF, hinfF⟩ ← infer env n Γ (Expr.mkAppN (.const rl.ctor lsI) (targs.take u.nP))
            match ← defEq env n Γ tF (Expr.mkAppN (.const I lsI) targs) false with
            | .yes hdeq =>
              pure (some ⟨Expr.mkAppN (rl.rhs.instL u.ci.lparams us) (u.args.take (u.nP + u.nMot + u.nMin)),
                fun o => Red.iotaK u.hfind u.hkind u.hus u.hlen u.hpis hmem hk (hinf o)
                  (by have h := hredT o; rw [eq_of_spine hs] at h; exact h) (hinfF o) (hdeq o), false⟩)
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
def iotaSlot (env : PEnv) : Nat → (Γ : List Expr) → (c : Name) → (us : List Level) →
    (u : RecUse env.env c us) → CtorPre env.env Γ u →
    CM (Option (IotaStep env.env Γ (Expr.mkAppN (.const c us) u.args)))
  | 0, _, _, _, _, _ => outOfDepth
  | n + 1, Γ, c, us, u, p =>
    match hsl : p.slot with
    | some (.pi dM bM) =>
      match strictCaseAt env dM with
      | some ⟨hsc⟩ => do
        match ← threeComparisons env n Γ c us u p.cij p.usj p.margs with
        | none => pure none
        | some ⟨h3⟩ =>
          let ⟨r, hr⟩ ← iotaReduct u (p.toUse dM bM hsl)
          pure (some ⟨r, (by rw [hr]; exact derRed_iotaStrict u (p.toUse dM bM hsl) hsc h3), true⟩)
      | none => do
        match ← ctorCert env n Γ p.cij p.usj p.margs with
        | none => pure none
        | some ⟨hc⟩ =>
          match ← threeComparisons env n Γ c us u p.cij p.usj p.margs with
          | none => pure none
          | some ⟨h3⟩ =>
            let ⟨r, hr⟩ ← iotaReduct u (p.toUse dM bM hsl)
            pure (some ⟨r, (by rw [hr]; exact derRed_iotaSlot u (p.toUse dM bM hsl) hc h3), false⟩)
    | _ => pure none

/-- `Red.iotaSlot`'s certificate on the constructor's telescope, in its
premise order (0.3.2's `ctorCert`): the domains its stored type gives
the arguments (`ctorDomains`), the arguments' inferred types
(`inferAll`), each definitionally its domain (`defEqPairs`). A failure
to infer is no certificate; the budget or depth running out still ends
the run. -/
def ctorCert (env : PEnv) : Nat → (Γ : List Expr) → (cij : ConstInfo) → (usj : List Level) →
    (margs : List Expr) → CM (Option (PLift (CtorCert env.env Γ cij usj margs)))
  | 0, _, _, _, _ => outOfDepth
  | n + 1, Γ, cij, usj, margs => do
    let rd ← ctorDomains cij usj margs
    match hd : rd.1 with
    | none => pure none
    | some doms =>
      match ← attempt (inferAll env n Γ margs) with
      | .ok ⟨tys, htl, hi⟩ =>
        match ← defEqPairs env n Γ (tys.zip doms) with
        | some ⟨he⟩ => pure (some ⟨CtorCert.of_inferAll (rd.2.symm.trans hd) htl hi he⟩)
        | none => pure none
      | .error (.limit m) => throw (.limit m)
      | .error _ => pure none

/-- The three comparisons of both rules, in their order (0.3.2's
`threeComparisons`): the constructor's levels the recursor's last ones
(the capped `eqListC`, 0.3.2's Boolean `eqList`), its parameters
definitionally the recursor's, then its residual type's index
expressions (`residualIdx`). -/
def threeComparisons (env : PEnv) : Nat → (Γ : List Expr) → (c : Name) → (us : List Level) →
    (u : RecUse env.env c us) → (cij : ConstInfo) → (usj : List Level) → (margs : List Expr) →
    CM (Option (PLift (ThreeCmp env.env Γ u cij usj margs)))
  | 0, _, _, _, _, _, _, _ => outOfDepth
  | n + 1, Γ, c, us, u, cij, usj, margs =>
    if hlev : ProvedCore.Level.eqListC usj (us.drop (us.length - usj.length)) = true then do
      match ← defEqPairs env n Γ ((margs.take u.nP).zip (u.args.take u.nP)) with
      | none => pure none
      | some ⟨hpar⟩ =>
        let rr ← ctorResidual cij usj margs
        match ← residualIdx env n Γ c us u cij usj margs rr.1 rr.2 with
        | none => pure none
        | some ⟨hres⟩ => pure (some ⟨⟨LevelFacts.eqListC_sound hlev, hpar, hres⟩⟩)
    else pure none

/-- The third comparison, on the constructor's residual type (0.3.2's
`residualIdx`). -/
def residualIdx (env : PEnv) : Nat → (Γ : List Expr) → (c : Name) → (us : List Level) →
    (u : RecUse env.env c us) → (cij : ConstInfo) → (usj : List Level) → (margs : List Expr) →
    (r : Option Expr) → r = Expr.piResidual (cij.type.instL cij.lparams usj) margs →
    CM (Option (PLift (ResidualOk env.env Γ u cij usj margs)))
  | 0, _, _, _, _, _, _, _, _, _ => outOfDepth
  | n + 1, Γ, c, us, u, cij, usj, margs, some residual, hr =>
    residualAt env n Γ c us u cij usj margs residual hr.symm
  | _ + 1, _, _, _, _, _, _, _, none, _ => pure none

/-- The residual a constant applied to at least the parameter count of
arguments, those after the parameters definitionally the recursor's
index arguments (0.3.2's `residualAt`). -/
def residualAt (env : PEnv) : Nat → (Γ : List Expr) → (c : Name) → (us : List Level) →
    (u : RecUse env.env c us) → (cij : ConstInfo) → (usj : List Level) → (margs : List Expr) →
    (residual : Expr) → Expr.piResidual (cij.type.instL cij.lparams usj) margs = some residual →
    CM (Option (PLift (ResidualOk env.env Γ u cij usj margs)))
  | 0, _, _, _, _, _, _, _, _, _ => outOfDepth
  | n + 1, Γ, _, _, u, _, _, _, residual, hres =>
    match hs : spine residual with
    | (.const _ _, rargs) =>
      if hn : rargs.length < u.nP then pure none
      else do
        match ← defEqPairs env n Γ ((rargs.drop u.nP).zip
            ((u.args.take (u.nP + u.nMot + u.nMin + u.nI)).drop (u.nP + u.nMot + u.nMin))) with
        | none => pure none
        | some ⟨hidx⟩ => pure (some ⟨ResidualOk.of_spine hres hs (Nat.le_of_not_lt hn) hidx⟩)
    | _ => pure none

/-- Each pair definitionally equal (`DefEq`, once per pair), asked
speculatively: only `yes` counts (0.3.2's `defEqPairs`). -/
def defEqPairs (env : PEnv) : Nat → (Γ : List Expr) → (ps : List (Expr × Expr)) →
    CM (Option (PLift (∀ o : LevelOracle, ∀ q ∈ ps, @DefEq o env.env Γ q.1 q.2)))
  | 0, _, _ => outOfDepth
  | _ + 1, _, [] => pure (some ⟨fun _ _ hq => by simp at hq⟩)
  | n + 1, Γ, (a, b) :: ps => do
    match ← defEq env n Γ a b true with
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
def codomain (env : PEnv) : Nat → List Expr → Expr → CM Expr
  | 0, _, _ => outOfDepth
  | n + 1, Γ, e => do codomainOf env n Γ (← whnf env n Γ e).1

def codomainOf (env : PEnv) : Nat → List Expr → Expr → CM Expr
  | 0, _, _ => outOfDepth
  | n + 1, Γ, .pi A B => codomain env n (A :: Γ) B
  | _ + 1, _, e => pure e

/-- **`DefEq env Γ a b`**. With `spec` set the call is a speculative one
(lazy δ trying the arguments first): only `yes` is used, so the
decisive-failure checks are skipped. -/
def defEq (env : PEnv) : Nat → (Γ : List Expr) → (a b : Expr) → Bool → CM (R (DerEq env.env Γ a b))
  | 0, _, _, _, _ => outOfDepth
  | n + 1, Γ, a, b, spec => do
    tick
    let ⟨q1, hq1⟩ ← synEq a b
    if h1 : q1 = true then
      return .yes (fun _ => by rw [hq1 h1]; exact .refl)
    let ⟨a', ha⟩ ← whnfCore env n Γ a
    let ⟨b', hb⟩ ← whnfCore env n Γ b
    let ⟨q2, hq2⟩ ← synEq a' b'
    if h2 : q2 = true then
      return .yes (DerEq.redL ha (DerEq.redR hb (fun _ => by rw [hq2 h2]; exact .refl)))
    match shape a' b' with
    | .sorts u v e1 e2 =>
      match hl : ProvedCore.Level.eqD u v with
      | some true =>
        pure (.yes fun o => by
          subst e1; subst e2
          exact .redL (ha o) (.symm (.redL (hb o) (.symm (.sort (LevelFacts.oracle_eq (LevelFacts.eqD_sound hl)))))))
      | some false => pure .no
      | none => pure (.unk levelCapWhy)
    | .pis A₁ B₁ A₂ B₂ e1 e2 =>
      match ← defEq env n Γ A₁ A₂ spec with
      | .yes hA =>
        let r ← defEq env n (A₂ :: Γ) B₁ B₂ spec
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
      let r ← lazyDelta env n Γ a' b' spec
      pure (r.map fun h => DerEq.redL ha (DerEq.redR hb h))

/-- Lazy δ: unfold a definition at the head (`Red.delta` under
`Red.appFn`, by `DefEq.redL`, through `DefEq.symm` on the right), the
later-declared one first; when both sides have the same definition at
its head, first try its arguments (`DefEq.app` down the spine, with
`DefEq.const` at the head). With no definition at either head, the
comparison is structural. -/
def lazyDelta (env : PEnv) : Nat → (Γ : List Expr) → (a b : Expr) → Bool → CM (R (DerEq env.env Γ a b))
  | 0, _, _, _, _ => outOfDepth
  | n + 1, Γ, a, b, spec => do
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
        if hl : ProvedCore.Level.eqListC ls ls' = true then
          match ← argsEq env n Γ (spine a).2 (spine b).2 true with
          | .yes hargs =>
            return .yes (fun o => by
              rw [headOf_eq hca, headOf_eq hcb]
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

/-- Both sides head-normal with no definition at the head: congruence
(`DefEq.app` down the spines, `DefEq.const` or `refl` at the heads), or
a failure, decisive or not. -/
def structural (env : PEnv) : Nat → (Γ : List Expr) → (a b : Expr) → Bool → CM (R (DerEq env.env Γ a b))
  | 0, _, _, _, _ => outOfDepth
  | n + 1, Γ, a, b, spec => do
    if isLam a || isLam b then
      return .unk "η: a function compared with a term that is not a λ; η (DefEq.eta) is not used"
    let stuckWhy := stuck? env a <|> stuck? env b
    match hsa : spine a, hsb : spine b with
    | (h₁, as), (h₂, bs) =>
      match headEq? h₁ h₂, decide (as.length = bs.length) with
      | .unk w, _ => return .unk w
      | .yes hh, true =>
        match ← argsEq env n Γ as bs spec with
        | .yes hargs =>
          return .yes (fun o => by
            rw [eq_of_spine hsa, eq_of_spine hsb]
            exact defEq_mkAppN (hh env.env Γ o) (hargs o))
        | .no =>
          match stuckWhy with
          | some w => return .unk w
          | none =>
            if spec then return .no
            let r ← leafCheck env n Γ a b
            return r.map fun h o => (h o).1
        | .unk w => return .unk (stuckWhy.getD w)
      | _, _ =>
        match stuckWhy with
        | some w => return .unk w
        | none =>
          if spec then return .no
          let r ← leafCheck env n Γ a b
          return r.map fun h o => (h o).1

/-- The arguments of two spines, pairwise (`DefEq.app`, once per
argument). One decisive `no` decides: the heads are rigid. -/
def argsEq (env : PEnv) : Nat → (Γ : List Expr) → (as bs : List Expr) → Bool →
    CM (R (DerArgs env.env Γ as bs))
  | 0, _, _, _, _ => outOfDepth
  | _ + 1, _, [], [], _ => pure (.yes fun _ => .nil)
  | n + 1, Γ, x :: xs, y :: ys, spec => do
    match ← defEq env n Γ x y spec with
    | .yes hxy =>
      let r ← argsEq env n Γ xs ys spec
      pure (r.map fun hs o => .cons (hxy o) (hs o))
    | .no => pure .no
    | .unk w =>
      if spec then pure (.unk w)
      else
        match ← argsEq env n Γ xs ys spec with
        | .no => pure .no
        | _ => pure (.unk w)
  | _ + 1, _, _, _, _ => pure .no

/-- **λ congruence** (`DefEq.lams` over `DefEqLams`): the domains, then
the bodies under the right domain (`lamBodies`); on a decisive failure,
proof irrelevance between the two λs (`leafCheck`). -/
def lamCongr (env : PEnv) : Nat → (Γ : List Expr) → (A₁ b₁ A₂ b₂ : Expr) → Bool →
    CM (R (LamOk env.env Γ (.lam A₁ b₁) (.lam A₂ b₂)))
  | 0, _, _, _, _, _, _ => outOfDepth
  | n + 1, Γ, A₁, b₁, A₂, b₂, spec => do
    let rd ← defEq env n Γ A₁ A₂ spec
    let r : R (LamOk env.env Γ (.lam A₁ b₁) (.lam A₂ b₂)) ← match rd with
      | .yes hA => do
        let rb ← lamBodies env n (A₂ :: Γ) b₁ b₂ spec
        pure (rb.map (LamOk.outer hA))
      | .no => pure .no
      | .unk w => pure (.unk w)
    match r with
    | .no =>
      if spec then pure .no
      else do
        let rl ← leafCheck env n Γ (.lam A₁ b₁) (.lam A₂ b₂)
        pure (rl.map fun h o => .inr (h o))
    | r => pure r

/-- The bodies of two λs, under the right domain: `DefEqLams.outer` (or
`.refl`) while both are syntactic λs, else the bodies and their types
(`DefEqLams.inner`'s premises). -/
def lamBodies (env : PEnv) : Nat → (Γ : List Expr) → (b₁ b₂ : Expr) → Bool → CM (R (LamOk env.env Γ b₁ b₂))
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
def bodiesTyped (env : PEnv) : Nat → (Γ : List Expr) → (b₁ b₂ : Expr) → Bool → CM (R (Typed env.env Γ b₁ b₂))
  | 0, _, _, _, _ => outOfDepth
  | n + 1, Γ, b₁, b₂, spec => do
    let r ← attempt (α := R (Typed env.env Γ b₁ b₂)) do
      let ⟨t₁, h₁⟩ ← infer env n Γ b₁
      let ⟨t₂, h₂⟩ ← infer env n Γ b₂
      let d ← defEq env n Γ t₁ t₂ spec
      pure (d.map fun hd o => ⟨t₁, t₂, h₁ o, h₂ o, hd o⟩)
    match r with
    | .ok (.yes h) => pure (.yes h)
    | .ok _ => pure (.unk "λ congruence: the bodies' types (a premise of DefEqLams.inner) were not shown equal")
    | .error (.limit m) => throw (.limit m)
    | .error e => pure (.unk s!"λ congruence: a body could not be typed: {e.msg}")

/-- A decisive failure, unless proof irrelevance (`DefEq.proofIrrel`)
makes the two sides equal, or structure η (not a rule of the fragment)
might. A sort or a Π is a type: never a proof, never a structure's value. -/
def leafCheck (env : PEnv) : Nat → (Γ : List Expr) → (a b : Expr) → CM (R (Leaf env.env Γ a b))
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
def proofOrData (env : PEnv) : Nat → (Γ : List Expr) → (a b : Expr) → CM (R (Leaf env.env Γ a b))
  | 0, _, _, _ => outOfDepth
  | n + 1, Γ, a, b => do
    let ⟨ta, hta⟩ ← infer env n Γ a
    let ⟨ua, hua⟩ ← sortOf env n Γ ta
    if ProvedCore.Level.leC (.succ .zero) ua then
      let tw ← codomain env n Γ ta
      if let some w := stuck? env tw then return .unk w
      if headIsOneCtorType env tw || headIsOneCtorCtor env a || headIsOneCtorCtor env b then
        return .unk "structure η: the compared terms' type (or its codomain) has one constructor; structure η is not a rule of the fragment"
      return .no
    if hza : ProvedCore.Level.eqC ua .zero = true then
      let ⟨tb, htb⟩ ← infer env n Γ b
      let ⟨ub, hub⟩ ← sortOf env n Γ tb
      if ProvedCore.Level.leC (.succ .zero) ub then return .no
      if hzb : ProvedCore.Level.eqC ub .zero = true then
        let d ← defEq env n Γ ta tb false
        return d.map fun hd o => by
          obtain ⟨sa, h1, h2⟩ := hua
          obtain ⟨sb, h3, h4⟩ := hub
          exact ⟨.proofIrrel (hta o) (h1 o) (h2 o) (LevelFacts.oracle_eq (LevelFacts.eqC_sound hza))
              (htb o) (h3 o) (h4 o) (LevelFacts.oracle_eq (LevelFacts.eqC_sound hzb)),
            ta, tb, hta o, htb o, hd o⟩
      else
        return .unk "proof irrelevance: whether the compared terms are proofs depends on a universe parameter"
    else
      return .unk "proof irrelevance: whether the compared terms are proofs depends on a universe parameter"

end

/-- **Which rule the proved ι step takes** at `c.{us}` applied to `args`
(test tooling, read by no theorem): `some true` when `iotaSlot` returned
`Red.iotaStrict`'s derivation, `some false` for `Red.iotaSlot`'s or
(0.5.0) `iotaCtor`'s `Red.iotaK`, `none` when ι does not fire. It is `iota`'s own path (`iotaRec` on the stored
entry), with the tag `iotaSlot` sets beside the derivation it builds. -/
def iotaRule (env : PEnv) (n : Nat) (Γ : List Expr) (c : Name) (us : List Level) (args : List Expr) :
    CM (Option Bool) :=
  match env.find? c with
  | some ⟨en, hen⟩ => do
    let r ← iotaRec env n Γ c us en.info hen args
    pure (r.map (·.strict))
  | none => pure none

end ProvedCore
