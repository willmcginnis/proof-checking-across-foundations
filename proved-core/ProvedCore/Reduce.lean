/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.1.0 (2026-11-29). Adapted from the small checker's
`checker/Checker/Reduce.lean` at commit a87db5ac1; since 0.3.0, as in
checker 0.3.2 (65a990d), β, ζ and the head-reduction loops are in
`Typing.lean`.
-/
import ProvedCore.Env
import ProvedCore.Term

/-!
# δ at the head, and what a stuck head is waiting for

`Red.delta` at the head of a spine, under `Red.appFn` for the arguments
around it (`red_mkAppN`); its chain holds in the environment it read and
in every context. β, ζ and the head-reduction loops `whnfCore`/`whnf`
are in `Typing.lean`, in the mutual block with `infer` and `defEq`, as
in checker 0.3.2: they take the derivation depth and the context, which
ι's certificates need. ι is not in this file either: `Typing.lean` performs an ι step when it establishes the
premises of `Red.iotaStrict`, `Red.iotaSlot` or, since 0.5.0, `Red.iotaK` (bundles in `Iota.lean`). `stuck?` reports a
head that stays stuck (for example a fully applied recursor that did not reduce), so that a failure there becomes a
decline, not a reject.
-/

namespace ProvedCore

open Fragment hiding Infer Red DefEq DefEqLams DefEqIn
open Sw

variable [Switch]

/-- The definition at the head of `e`, if δ applies there: its name, its
levels and its position. -/
def deltaHead? (env : PEnv) (e : Tm) : Option {p : Name × List Lev × Nat // Tm.headOf e = .const p.1 p.2.1} :=
  match Tm.headOf e with
  | .const c ls =>
    match env.role? c with
    | some en =>
      match en.info.kind with
      | .defn _ => if ls.length == en.info.lparams.length then some ⟨(c, ls, en.order), rfl⟩ else none
      | _ => none
    | none => none
  | _ => none

/-- One δ step at the head, under `Red.appFn`: `c.{ls} args ↦ v.instL lps ls args`
(`Red.delta`). `none` when the head is not a definition. -/
def unfold? (env : PEnv) (e : Tm) : CM env.env (Option {e' : Tm // ∀ Γ, TRed env.env Γ e e'}) := do
  match hs : Tm.spine e with
  | (.const c ls, args) =>
    match env.find? c with
    | some ⟨en, hf⟩ =>
      match hv : en.val with
      | some v =>
        chargeList ls.length
        if hl : ls.length = en.info.lparams.length then
          tick
          chargeArgs args
          let ⟨v', hv'⟩ ← instL en.info.lparams ls v
          let ⟨r, hr⟩ ← shareApps v' args
          pure (some ⟨r, fun _ o => by
            rw [hr, Tm.eq_of_spine hs, Tm.toExpr_mkAppN, Tm.toExpr_mkAppN, hv']
            refine red_mkAppN _ (.delta hf ?_ ((List.length_map _).trans hl))
            have h := en.hval
            rw [hv] at h
            exact h.symm⟩)
        else pure none
      | none => pure none
    | _ => pure none
  | _ => pure none

/-- Why a head-normal term might still reduce by a rule this core leaves
out (0.3.2's `stuck?`, `Reduce.lean` 60-75): a stored recursor applied
to its whole telescope that ι did not reduce, a recursor of a declined
block applied to all its arguments, a definition whose own check was
declined (its δ is withheld), or a definition used at the wrong number
of levels. `none` when the head is rigid. Read by no
derivation: it only turns a failure into a decline. -/
def stuck? (env : PEnv) (e : Tm) : Option String :=
  match Tm.spine e with
  | (.const c ls, args) =>
    match env.role? c with
    | some en =>
      match en.info.kind, en.role with
      | .recursor nP nMot nMin nI _, _ =>
        if args.length ≥ nP + nMot + nMin + nI + 1 then
          some s!"ι did not fire: {c} applied to its whole telescope (its major is not a constructor application, or a certificate of the fragment's ι was not shown; structure η or K might still reduce it)"
        else none
      | _, .assumedRec arity =>
        if args.length ≥ arity then some s!"depends on a declined inductive block: {c} applied to all its arguments" else none
      | _, .declined => some s!"depends on a declined definition: {c}"
      | .defn _, _ => if ls.length != en.info.lparams.length then some s!"wrong number of levels: {c}" else none
      | _, _ => none
    | none => none
  | _ => none

end ProvedCore
