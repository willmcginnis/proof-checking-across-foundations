/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the proof slice, proof-slice 0.1.0 (2026-11-29).
-/
import ProofSlice.Reduce

/-!
# Style (a): a plain function, proved afterwards

`inferA` is type inference over the fragment's terms, returning a type
or `none`. It covers every term former of the fragment: bound variables,
sorts, constants, application, λ, Π and `let`. Application compares the
argument's type with the domain by `defEqS` (syntactic, or after head
reduction; no congruence).

`inferA_sound`: whatever it returns is a derivation of the fragment's
`Infer` (`Rules.lean`), at every level oracle. The proof is one fuel
induction whose step is one lemma per term former, in the pattern
con-leche uses for its own bridge (`ConLeche/Verify/Rules`): unfold one
step, case on each sub-run, close with the rule whose premises are the
sub-runs.

**No well-formedness hypothesis is needed.** The fragment's rules carry
no well-formedness premises (`Rules.lean`, "premise discipline");
well-formedness enters only `Fragment.soundness`, semantically. So there
is no substitution lemma, no weakening and no context validity here.
-/

namespace ProofSlice

open Fragment

/-- Style (a): type inference, a plain function. Fuel `n` bounds the
depth of the recursion and each head reduction. -/
def inferA (env : Env) : Nat → List Expr → Expr → Option Expr
  | 0, _, _ => none
  | _ + 1, Γ, .bvar i =>
    match Γ[i]? with
    | some A => some (A.liftN (i + 1))
    | none => none
  | _ + 1, _, .sort u => some (.sort (.succ u))
  | _ + 1, _, .const c ls =>
    match env.find? c with
    | some ci => if ls.length = ci.lparams.length then some (ci.type.instL ci.lparams ls) else none
    | none => none
  | n + 1, Γ, .app f a =>
    match inferA env n Γ f with
    | some tf =>
      match whnf env n tf with
      | .pi A B =>
        match inferA env n Γ a with
        | some ta => if defEqS env n ta A then some (B.inst a) else none
        | none => none
      | _ => none
    | none => none
  | n + 1, Γ, .lam A b =>
    match inferA env n Γ A with
    | some s =>
      match whnf env n s with
      | .sort _ =>
        match inferA env n (A :: Γ) b with
        | some bt => some (.pi A bt)
        | none => none
      | _ => none
    | none => none
  | n + 1, Γ, .pi A B =>
    match inferA env n Γ A with
    | some s =>
      match whnf env n s with
      | .sort u =>
        match inferA env n (A :: Γ) B with
        | some t =>
          match whnf env n t with
          | .sort v => some (.sort (.imax u v))
          | _ => none
        | none => none
      | _ => none
    | none => none
  | n + 1, Γ, .letE T v b =>
    match inferA env n Γ T with
    | some s =>
      match whnf env n s with
      | .sort _ =>
        match inferA env n Γ v with
        | some tv => if defEqS env n tv T then inferA env n Γ (b.inst v) else none
        | none => none
      | _ => none
    | none => none

section Proofs

variable [LevelOracle] {env : Env}

/-- The induction hypothesis: at fuel `n`, every `some T` that `inferA` returns has a derivation. -/
abbrev SoundAt (env : Env) (n : Nat) : Prop :=
  ∀ {Γ : List Expr} {e T : Expr}, inferA env n Γ e = some T → Infer env Γ e T

theorem sound_bvar {n : Nat} {Γ : List Expr} {i : Nat} {T : Expr}
    (h : inferA env (n + 1) Γ (.bvar i) = some T) : Infer env Γ (.bvar i) T := by
  simp only [inferA] at h
  split at h
  · rename_i _ hA
    cases h
    exact .bvar hA
  · cases h

theorem sound_sort {n : Nat} {Γ : List Expr} {u : Level} {T : Expr}
    (h : inferA env (n + 1) Γ (.sort u) = some T) : Infer env Γ (.sort u) T := by
  simp only [inferA] at h
  cases h
  exact .sort

theorem sound_const {n : Nat} {Γ : List Expr} {c : Name} {ls : List Level} {T : Expr}
    (h : inferA env (n + 1) Γ (.const c ls) = some T) : Infer env Γ (.const c ls) T := by
  simp only [inferA] at h
  split at h
  · rename_i _ hci
    split at h
    · rename_i hl
      cases h
      exact .const hci hl
    · cases h
  · cases h

theorem sound_app {n : Nat} (ih : SoundAt env n) {Γ : List Expr} {f a T : Expr}
    (h : inferA env (n + 1) Γ (.app f a) = some T) : Infer env Γ (.app f a) T := by
  simp only [inferA] at h
  split at h
  · rename_i _ htf
    split at h
    · rename_i _ _ hw
      split at h
      · rename_i _ hta
        split at h
        · rename_i hd
          cases h
          exact .app (ih htf) (red_of_whnf_eq hw) (ih hta) (defEq_of_defEqS hd)
        · cases h
      · cases h
    · cases h
  · cases h

theorem sound_lam {n : Nat} (ih : SoundAt env n) {Γ : List Expr} {A b T : Expr}
    (h : inferA env (n + 1) Γ (.lam A b) = some T) : Infer env Γ (.lam A b) T := by
  simp only [inferA] at h
  split at h
  · rename_i _ hs
    split at h
    · rename_i _ hu
      split at h
      · rename_i _ hbt
        cases h
        exact .lam (ih hs) (red_of_whnf_eq hu) (ih hbt)
      · cases h
    · cases h
  · cases h

theorem sound_pi {n : Nat} (ih : SoundAt env n) {Γ : List Expr} {A B T : Expr}
    (h : inferA env (n + 1) Γ (.pi A B) = some T) : Infer env Γ (.pi A B) T := by
  simp only [inferA] at h
  split at h
  · rename_i _ hs
    split at h
    · rename_i _ hu
      split at h
      · rename_i _ ht
        split at h
        · rename_i _ hv
          cases h
          exact .pi (ih hs) (red_of_whnf_eq hu) (ih ht) (red_of_whnf_eq hv)
        · cases h
      · cases h
    · cases h
  · cases h

theorem sound_letE {n : Nat} (ih : SoundAt env n) {Γ : List Expr} {T₀ v b T : Expr}
    (h : inferA env (n + 1) Γ (.letE T₀ v b) = some T) : Infer env Γ (.letE T₀ v b) T := by
  simp only [inferA] at h
  split at h
  · rename_i _ hs
    split at h
    · rename_i _ hu
      split at h
      · rename_i _ htv
        split at h
        · rename_i hd
          exact .letE (ih hs) (red_of_whnf_eq hu) (ih htv) (defEq_of_defEqS hd) (ih h)
        · cases h
      · cases h
    · cases h
  · cases h

end Proofs

/-- **Style (a), the theorem.** Whatever `inferA` answers is a
derivation of the fragment's typing judgement, in that environment and
context, at every level oracle; no hypothesis on `env` or `Γ`. -/
theorem inferA_sound [LevelOracle] (env : Env) :
    ∀ (n : Nat) (Γ : List Expr) (e T : Expr), inferA env n Γ e = some T → Infer env Γ e T
  | 0, _, _, _, h => by simp [inferA] at h
  | n + 1, _, e, _, h => by
    have ih : SoundAt env n := fun {Γ' e' T'} h' => inferA_sound env n Γ' e' T' h'
    cases e with
    | bvar _ => exact sound_bvar h
    | sort _ => exact sound_sort h
    | const _ _ => exact sound_const h
    | app _ _ => exact sound_app ih h
    | lam _ _ => exact sound_lam ih h
    | pi _ _ => exact sound_pi ih h
    | letE _ _ _ => exact sound_letE ih h

end ProofSlice
