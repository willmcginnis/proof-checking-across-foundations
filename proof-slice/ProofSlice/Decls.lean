/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the proof slice, proof-slice 0.1.0 (2026-11-29).
-/
import ProofSlice.After
import Fragment.Modular

/-!
# Declarations: definitions and theorems

The fragment's main theorem (`model_exists`, `Main.lean`) is stated for
a list of declarations that `Checks` from the empty environment
(`Modular.lean`): each declaration's `Decl.Ok` against the environment
before it. For a definition that is `DefOk`, for a theorem `ThmOk`
(`Decl.lean`). `checkAll` here checks that, for definitions and
theorems only (an inductive block or a hole is refused), using `inferA`;
`checks_of_checkAll` proves that acceptance yields a `Checks`
derivation. It is not a decision procedure: a `false` may also come
from running out of fuel.

What a caller of the fragment's soundness theorems must supply is
therefore, for this slice: a `Checks` derivation (given here), a level
oracle (any; one exists, `classicalOracle`), and a set theory `V` with
the fragment's libraries (`IndLib V`), which is not built here; a
search of con-leche's Lean sources at the pinned commit on 2026-11-29
found the class `IndLib` and no instance of it.
-/

namespace ProofSlice

open Fragment

/-- `DefOk`: the name is new, the type is a type, the value has a type
definitionally equal to it, and both use only the declared level
parameters. -/
def checkDefn (n : Nat) (env : Env) (c : Name) (ci : ConstInfo) : Bool :=
  match env.find? c with
  | some _ => false
  | none =>
    match inferA env n [] ci.type with
    | none => false
    | some s =>
      match whnf env n s with
      | .sort _ =>
        match ci.kind with
        | .defn v =>
          match inferA env n [] v with
          | none => false
          | some T => defEqS env n T ci.type && v.lparamsIn ci.lparams && ci.type.lparamsIn ci.lparams
        | _ => false
      | _ => false

/-- `ThmOk`: stored as an assumption, its statement and proof pass the
definition check, and the statement's sort is `0` at every valuation. -/
def checkThm (n : Nat) (env : Env) (c : Name) (ci : ConstInfo) (v : Expr) : Bool :=
  match ci.kind with
  | .assumed =>
    if checkDefn n env c { ci with kind := .defn v } then
      match inferA env n [] ci.type with
      | none => false
      | some s =>
        match whnf env n s with
        | .sort u => isZero u
        | _ => false
    else false
  | _ => false

def checkDecl (n : Nat) (env : Env) : Decl → Bool
  | .defn c ci => checkDefn n env c ci
  | .thm c ci v => checkThm n env c ci v
  | .ind _ => false
  | .hole _ _ _ => false

/-- Check a list of declarations, each against the environment the ones
before it leave. -/
def checkAll (n : Nat) : Env → List Decl → Bool
  | _, [] => true
  | E, d :: ds => checkDecl n E d && checkAll n (d.apply E) ds

section Proofs

variable [LevelOracle]

theorem defOk_of_checkDefn {n : Nat} {env : Env} {c : Name} {ci : ConstInfo}
    (h : checkDefn n env c ci = true) : DefOk env c ci := by
  unfold DefOk
  unfold checkDefn at h
  split at h
  · cases h
  · rename_i hf
    split at h
    · cases h
    · rename_i s hs
      split at h
      · rename_i u hu
        split at h
        · rename_i v hk
          split at h
          · cases h
          · rename_i T hT
            simp only [Bool.and_eq_true] at h
            obtain ⟨⟨hd, hv⟩, hty⟩ := h
            exact ⟨hf, ⟨s, u, inferA_sound env n [] _ _ hs, red_of_whnf_eq hu⟩,
              ⟨v, T, hk, inferA_sound env n [] _ _ hT, defEq_of_defEqS hd, hv⟩, hty⟩
        · cases h
      · cases h

theorem thmOk_of_checkThm {n : Nat} {env : Env} {c : Name} {ci : ConstInfo} {v : Expr}
    (h : checkThm n env c ci v = true) : ThmOk env c ci v := by
  unfold ThmOk
  unfold checkThm at h
  split at h
  · rename_i hk
    split at h
    · rename_i hd
      split at h
      · cases h
      · rename_i s hs
        split at h
        · rename_i u hu
          exact ⟨hk, defOk_of_checkDefn hd,
            s, u, inferA_sound env n [] _ _ hs, red_of_whnf_eq hu, oracle_eq_zero_of_isZero h⟩
        · cases h
    · cases h
  · cases h

theorem ok_of_checkDecl {n : Nat} {env : Env} :
    ∀ {d : Decl}, checkDecl n env d = true → d.Ok env
  | .defn _ _, h => defOk_of_checkDefn h
  | .thm _ _ _, h => thmOk_of_checkThm h
  | .ind _, h => by simp [checkDecl] at h
  | .hole _ _ _, h => by simp [checkDecl] at h

/-- **The declarations `checkAll` accepts `Checks`**: the hypothesis of
the fragment's `model_exists`. -/
theorem checks_of_checkAll {n : Nat} :
    ∀ {E : Env} {ds : List Decl}, checkAll n E ds = true → Checks E ds
  | _, [], _ => .nil
  | _, _ :: _, h => by
    simp only [checkAll, Bool.and_eq_true] at h
    exact .cons (ok_of_checkDecl h.1) (checks_of_checkAll h.2)

end Proofs

/-- A level oracle exists (classically), so a `[LevelOracle]`
hypothesis can always be met; the slice's checks never consult it, so
any oracle will do. -/
@[instance_reducible] noncomputable def classicalOracle : LevelOracle where
  le a b := @decide (∀ φ : Name → Nat, Level.eval φ a ≤ Level.eval φ b) (Classical.propDecidable _)
  eq a b := @decide (∀ φ : Name → Nat, Level.eval φ a = Level.eval φ b) (Classical.propDecidable _)
  le_iff a b := by simp
  eq_iff a b := by simp

end ProofSlice
