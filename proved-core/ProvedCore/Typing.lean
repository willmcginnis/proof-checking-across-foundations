/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.1.0 (2026-11-29). Adapted from the small checker's
`checker/Checker/Typing.lean` at commit a87db5ac1: the same functions, in
the same order of steps; inference, reduction and equality return the fragment's derivation with
each successful answer (a failure carries none).
-/
import ProvedCore.Reduce
import ProvedCore.LevelFacts

/-!
# Type inference and definitional equality, proved by construction

`infer` returns a type with its `Infer` derivation, `sortOf` a level with
the `Infer`/`Red` pair every rule uses for "is a type", `defEq` an answer
whose `yes` carries a `DefEq` derivation (`Rules.lean`). Each case
returns where the small checker's case returns, with the rule applied to
the sub-calls' derivations:

| function | rules |
|---|---|
| `infer` | `Infer.bvar`, `.sort`, `.const`, `.app`, `.lam`, `.pi`, `.letE` |
| `defEq` | `DefEq.refl`; `redL` with β/ζ on each side (`symm` on the right); `sort`; `pi`; λ telescopes (`lams`) |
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
order), `spec`, and every `no`/`unk`: they decide between reject and
decline, or which side to unfold, never acceptance.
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

/-- Is `e` headed by an inductive type former whose block lists one
constructor (where Lean's structure η and unit η apply)? -/
def headIsOneCtorType (env : PEnv) (e : Expr) : Bool :=
  match headOf e with
  | .const c _ =>
    match env.role? c with
    | some ⟨_, .blockType oneCtor .., _⟩ => oneCtor
    | _ => false
  | _ => false

/-- Is `e` headed by a constructor of such a type? -/
def headIsOneCtorCtor (env : PEnv) (e : Expr) : Bool :=
  match headOf e with
  | .const c _ =>
    match env.role? c with
    | some ⟨_, .blockCtor I _, _⟩ =>
      match env.role? I with
      | some ⟨_, .blockType oneCtor .., _⟩ => oneCtor
      | _ => false
    | _ => false
  | _ => false

/-- A type with every Π binder at its head removed, reducing at each
step (read by no derivation). -/
def codomainGo (env : PEnv) : Nat → Expr → CM Expr
  | 0, _ => outOfDepth
  | n + 1, e => do
    match (← whnf env e).1 with
    | .pi _ B => codomainGo env n B
    | e' => pure e'

def codomain (env : PEnv) (e : Expr) : CM Expr := codomainGo env stepBound e

/-- One δ step at the head; called only where `deltaHead?` found a
definition there. -/
def unfoldHead (env : PEnv) (e : Expr) : CM {e' : Expr // ∀ Γ, DerRed env.env Γ e e'} := do
  match ← unfold? env e with
  | some x => pure x
  | none => decline "internal: no δ step at a definition's head"

/-- Two spine heads that agree: the same variable (`DefEq.refl`), or the
same constant at levels the procedure calls equal (`DefEq.const`). -/
def headEq? (h₁ h₂ : Expr) : Option (PLift (∀ env Γ, DerEq env Γ h₁ h₂)) :=
  match h₁, h₂ with
  | .bvar i, .bvar j => if hij : i = j then some ⟨fun _ _ _ => by subst hij; exact .refl⟩ else none
  | .const c ls, .const c' ls' =>
    if hc : c = c' then
      if hl : ProvedCore.Level.eqList ls ls' = true then
        some ⟨fun _ _ _ => by subst hc; exact .const (LevelFacts.eqList_oracle hl)⟩
      else none
    else none
  | _, _ => none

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
    let ⟨tf, hr⟩ ← whnf env tf0
    match tf, hr with
    | .pi A B, hr =>
      let ⟨ta, ha⟩ ← infer env n Γ a
      match ← defEq env n Γ ta A false with
      | .yes hd =>
        let ⟨T, hT⟩ ← inst B a
        pure ⟨T, fun o => by subst hT; exact .app (hf o) (hr Γ o) (ha o) (hd o)⟩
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
    let ⟨s, hr⟩ ← whnf env s0
    match s, hr with
    | .sort u, hr => pure ⟨u, s0, hA, hr Γ⟩
    | s, _ => notA env s "a type (a term whose type reduces to a sort)"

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
    let ⟨a', ha⟩ ← whnfCore a
    let ⟨b', hb⟩ ← whnfCore b
    let ⟨q2, hq2⟩ ← synEq a' b'
    if h2 : q2 = true then
      return .yes (DerEq.redL (ha env.env Γ) (DerEq.redR (hb env.env Γ) (fun _ => by rw [hq2 h2]; exact .refl)))
    match shape a' b' with
    | .sorts u v e1 e2 =>
      if hl : ProvedCore.Level.eq u v = true then
        pure (.yes fun o => by
          subst e1; subst e2
          exact .redL (ha env.env Γ o) (.symm (.redL (hb env.env Γ o) (.symm (.sort (LevelFacts.oracle_eq hl))))))
      else pure .no
    | .pis A₁ B₁ A₂ B₂ e1 e2 =>
      match ← defEq env n Γ A₁ A₂ spec with
      | .yes hA =>
        let r ← defEq env n (A₂ :: Γ) B₁ B₂ spec
        pure (r.map fun hB o => by
          subst e1; subst e2
          exact .redL (ha env.env Γ o) (.symm (.redL (hb env.env Γ o) (.symm (.pi (hA o) (hB o))))))
      | .no => pure .no
      | .unk w => pure (.unk w)
    | .lams A₁ b₁ A₂ b₂ e1 e2 =>
      let r ← lamCongr env n Γ A₁ b₁ A₂ b₂ spec
      pure (r.map fun h o => by
        subst e1; subst e2
        exact .redL (ha env.env Γ o) (.symm (.redL (hb env.env Γ o) (.symm (LamOk.defEq h o)))))
    | .other =>
      let r ← lazyDelta env n Γ a' b' spec
      pure (r.map fun h => DerEq.redL (ha env.env Γ) (DerEq.redR (hb env.env Γ) h))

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
        if hl : ProvedCore.Level.eqList ls ls' = true then
          match ← argsEq env n Γ (spine a).2 (spine b).2 true with
          | .yes hargs =>
            return .yes (fun o => by
              rw [headOf_eq hca, headOf_eq hcb]
              subst hc
              exact defEq_mkAppN (.const (LevelFacts.eqList_oracle hl)) (hargs o))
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
      return .unk "η: a function compared with a term that is not a λ; η (DefEq.eta) is not in this step"
    let stuckWhy := stuck? env a <|> stuck? env b
    match hsa : spine a, hsb : spine b with
    | (h₁, as), (h₂, bs) =>
      match headEq? h₁ h₂, decide (as.length = bs.length) with
      | some ⟨hh⟩, true =>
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
    if ProvedCore.Level.le (.succ .zero) ua then
      let tw ← codomain env ta
      if let some w := stuck? env tw then return .unk w
      if headIsOneCtorType env tw || headIsOneCtorCtor env a || headIsOneCtorCtor env b then
        return .unk "structure η: the compared terms' type (or its codomain) has one constructor; structure η is not a rule of the fragment"
      return .no
    if hza : ProvedCore.Level.eq ua .zero = true then
      let ⟨tb, htb⟩ ← infer env n Γ b
      let ⟨ub, hub⟩ ← sortOf env n Γ tb
      if ProvedCore.Level.le (.succ .zero) ub then return .no
      if hzb : ProvedCore.Level.eq ub .zero = true then
        let d ← defEq env n Γ ta tb false
        return d.map fun hd o => by
          obtain ⟨sa, h1, h2⟩ := hua
          obtain ⟨sb, h3, h4⟩ := hub
          exact ⟨.proofIrrel (hta o) (h1 o) (h2 o) (LevelFacts.oracle_eq hza)
              (htb o) (h3 o) (h4 o) (LevelFacts.oracle_eq hzb),
            ta, tb, hta o, htb o, hd o⟩
      else
        return .unk "proof irrelevance: whether the compared terms are proofs depends on a universe parameter"
    else
      return .unk "proof irrelevance: whether the compared terms are proofs depends on a universe parameter"

end

end ProvedCore
