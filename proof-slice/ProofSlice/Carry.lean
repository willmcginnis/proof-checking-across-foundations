/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the proof slice, proof-slice 0.1.0 (2026-11-29).
-/
import ProofSlice.Reduce

/-!
# Style (b): proof-carrying

`inferB` is `inferA` (`After.lean`) with each answer paired with its
derivation: it returns `{T // Der env Γ e T}`, where `Der` is the
fragment's `Infer` at every level oracle (`Reduce.lean`). Soundness is
by construction; the "theorem" is a projection.

Each branch writes the rule it applies, with the sub-runs' derivations
as its premises. The proofs are erased when the function is compiled,
so it runs as fast as `inferA` (the tests run both).
-/

namespace ProofSlice

open Fragment

/-- Style (b): type inference returning the type and its derivation. -/
def inferB (env : Env) : Nat → (Γ : List Expr) → (e : Expr) → Option {T // Der env Γ e T}
  | 0, _, _ => none
  | _ + 1, Γ, .bvar i =>
    match h : Γ[i]? with
    | some A => some ⟨A.liftN (i + 1), fun _ => .bvar h⟩
    | none => none
  | _ + 1, _, .sort u => some ⟨.sort (.succ u), fun _ => .sort⟩
  | _ + 1, _, .const c ls =>
    match h : env.find? c with
    | some ci =>
      if hl : ls.length = ci.lparams.length then
        some ⟨ci.type.instL ci.lparams ls, fun _ => .const h hl⟩
      else none
    | none => none
  | n + 1, Γ, .app f a =>
    match inferB env n Γ f with
    | some ⟨tf, hf⟩ =>
      match hw : whnf env n tf with
      | .pi A B =>
        match inferB env n Γ a with
        | some ⟨ta, ha⟩ =>
          if hd : defEqS env n ta A then
            some ⟨B.inst a, fun o => .app (hf o) (red_of_whnf_eq hw) (ha o) (defEq_of_defEqS hd)⟩
          else none
        | none => none
      | _ => none
    | none => none
  | n + 1, Γ, .lam A b =>
    match inferB env n Γ A with
    | some ⟨s, hs⟩ =>
      match hu : whnf env n s with
      | .sort _ =>
        match inferB env n (A :: Γ) b with
        | some ⟨bt, hb⟩ => some ⟨.pi A bt, fun o => .lam (hs o) (red_of_whnf_eq hu) (hb o)⟩
        | none => none
      | _ => none
    | none => none
  | n + 1, Γ, .pi A B =>
    match inferB env n Γ A with
    | some ⟨s, hs⟩ =>
      match hu : whnf env n s with
      | .sort u =>
        match inferB env n (A :: Γ) B with
        | some ⟨t, ht⟩ =>
          match hv : whnf env n t with
          | .sort v =>
            some ⟨.sort (.imax u v),
              fun o => .pi (hs o) (red_of_whnf_eq hu) (ht o) (red_of_whnf_eq hv)⟩
          | _ => none
        | none => none
      | _ => none
    | none => none
  | n + 1, Γ, .letE T v b =>
    match inferB env n Γ T with
    | some ⟨s, hs⟩ =>
      match hu : whnf env n s with
      | .sort _ =>
        match inferB env n Γ v with
        | some ⟨tv, hv⟩ =>
          if hd : defEqS env n tv T then
            match inferB env n Γ (b.inst v) with
            | some ⟨B, hB⟩ =>
              some ⟨B, fun o => .letE (hs o) (red_of_whnf_eq hu) (hv o) (defEq_of_defEqS hd) (hB o)⟩
            | none => none
          else none
        | none => none
      | _ => none
    | none => none

/-- **Style (b), the theorem**: a projection. -/
theorem inferB_sound [LevelOracle] {env : Env} {n : Nat} {Γ : List Expr} {e : Expr}
    {x : {T // Der env Γ e T}} (_ : inferB env n Γ e = some x) : Infer env Γ e x.1 :=
  x.2 inferInstance

end ProofSlice
