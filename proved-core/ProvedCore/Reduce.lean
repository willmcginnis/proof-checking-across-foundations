/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.1.0 (2026-11-29). Adapted from the small checker's
`checker/Checker/Reduce.lean` at commit a87db5ac1.
-/
import ProvedCore.Env
import ProvedCore.Term

/-!
# Head reduction: β, ζ and δ, each with its `Red` chain

`Red.beta` and `Red.zeta` at the head, `Red.delta` at the head, each
under `Red.appFn` for the arguments around it (`red_mkAppN`), chained by
`Red.trans`, `Red.refl` when nothing fires. β and ζ need no environment,
so `whnfCore`'s chain holds in every environment and context; δ's holds
in the environment it read. ι is not here: a recursor applied to a
constructor stays as it is, and `stuck?` reports such a head so that a
failure there becomes a decline, not a reject.
-/

namespace ProvedCore

open Fragment

/-- The bound on the number of steps of one reduction. -/
def stepBound : Nat := 4096

/-- β and ζ at the head, repeated. -/
def whnfCoreGo : Nat → (e : Expr) → CM {e' : Expr // ∀ env Γ, DerRed env Γ e e'}
  | 0, _ => outOfDepth
  | n + 1, e => do
    tick
    match hs : spine e with
    | (.lam _ b, a :: rest) =>
      let ⟨b', hb⟩ ← inst b a
      let ⟨r, hr⟩ ← whnfCoreGo n (Expr.mkAppN b' rest)
      pure ⟨r, fun env Γ o => by
        rw [eq_of_spine hs, Expr.mkAppN_cons]
        subst hb
        exact .trans (red_mkAppN rest .beta) (hr env Γ o)⟩
    | (.letE _ v b, args) =>
      let ⟨b', hb⟩ ← inst b v
      let ⟨r, hr⟩ ← whnfCoreGo n (Expr.mkAppN b' args)
      pure ⟨r, fun env Γ o => by
        rw [eq_of_spine hs]
        subst hb
        exact .trans (red_mkAppN args .zeta) (hr env Γ o)⟩
    | _ => pure ⟨e, fun _ _ _ => .refl⟩

def whnfCore (e : Expr) : CM {e' : Expr // ∀ env Γ, DerRed env Γ e e'} := whnfCoreGo stepBound e

/-- The definition at the head of `e`, if δ applies there: its name, its
levels and its position. -/
def deltaHead? (env : PEnv) (e : Expr) : Option {p : Name × List Level × Nat // headOf e = .const p.1 p.2.1} :=
  match headOf e with
  | .const c ls =>
    match env.role? c with
    | some ⟨⟨lps, _, .defn _⟩, _, o⟩ => if ls.length == lps.length then some ⟨(c, ls, o), rfl⟩ else none
    | _ => none
  | _ => none

/-- One δ step at the head, under `Red.appFn`: `c.{ls} args ↦ v.instL lps ls args`
(`Red.delta`). `none` when the head is not a definition. -/
def unfold? (env : PEnv) (e : Expr) : CM (Option {e' : Expr // ∀ Γ, DerRed env.env Γ e e'}) := do
  match hs : spine e with
  | (.const c ls, args) =>
    match env.find? c with
    | some ⟨⟨⟨lps, _, .defn v⟩, _, _⟩, hf⟩ =>
      if hl : ls.length = lps.length then
        tick
        let ⟨v', hv⟩ ← instL lps ls v
        pure (some ⟨Expr.mkAppN v' args, fun _ o => by
          rw [eq_of_spine hs]
          subst hv
          exact red_mkAppN args (.delta hf rfl hl)⟩)
      else pure none
    | _ => pure none
  | _ => pure none

/-- Full head reduction: β, ζ, then δ at the head, repeated. -/
def whnfGo (env : PEnv) : Nat → (e : Expr) → CM {e' : Expr // ∀ Γ, DerRed env.env Γ e e'}
  | 0, _ => outOfDepth
  | n + 1, e => do
    let ⟨e1, h1⟩ ← whnfCore e
    match ← unfold? env e1 with
    | some ⟨e2, h2⟩ =>
      let ⟨e3, h3⟩ ← whnfGo env n e2
      pure ⟨e3, fun Γ => DerRed.trans (DerRed.trans (h1 env.env Γ) (h2 Γ)) (h3 Γ)⟩
    | none => pure ⟨e1, fun Γ => h1 env.env Γ⟩

def whnf (env : PEnv) (e : Expr) : CM {e' : Expr // ∀ Γ, DerRed env.env Γ e e'} :=
  whnfGo env stepBound e

/-- Why a head-normal term might still reduce by a rule this core leaves
out: a recursor applied to all its arguments (ι), or a definition whose
own check was declined (its δ is withheld), or a definition used at the
wrong number of levels. `none` when the head is rigid. Read by no
derivation: it only turns a failure into a decline. -/
def stuck? (env : PEnv) (e : Expr) : Option String :=
  match spine e with
  | (.const c ls, args) =>
    match env.role? c with
    | some ⟨_, .blockRec arity, _⟩ =>
      if args.length ≥ arity then some s!"needs ι (step 6): {c} applied to all its arguments" else none
    | some ⟨_, .declined, _⟩ => some s!"depends on a declined definition: {c}"
    | some ⟨⟨lps, _, .defn _⟩, _, _⟩ =>
      if ls.length != lps.length then some s!"wrong number of levels: {c}" else none
    | _ => none
  | _ => none

end ProvedCore
