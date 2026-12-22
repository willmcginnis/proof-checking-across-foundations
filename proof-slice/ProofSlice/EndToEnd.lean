/-
SPDX-License-Identifier: Apache-2.0
Part of the proof slice, proof-slice 0.1.0 (2026-11-29). New, but for one step of a proof: the call of `blockModel`
and its arguments in `checkAll_closed_term` are those of con-leche's `no_empty_prop_inhabitant`
(whitepaper/Fragment/Main.lean at 4d39834, Apache-2.0), modified.
-/
import ProofSlice.Decls
import Fragment.Main

/-!
# End to end, for definitions and theorems

`checkAll_model`: what `checkAll` accepts from the empty environment
has a model of its constants (the fragment's `model_exists`), in every
set theory `V` with the fragment's libraries. `checkAll_closed_term`:
a closed term `inferA` types in the environment those declarations
leave denotes a member of its type's denotation (the fragment's
`closed_infer`, at the model `Checks.blockModel` builds, as
`no_empty_prop_inhabitant` does in `Main.lean`).

Besides the check's acceptance, the typeclass hypotheses are `[IndLib V]`, a set
theory with the fragment's universe and inductive libraries, and, for
`checkAll_model` and `checkAll_closed_term`, a level oracle
`[LevelOracle]` (one is defined, `classicalOracle` in `Decls.lean`,
which `checkAll_model'` uses). A search of con-leche's Lean sources at
the pinned commit on 2026-11-29 found the class `IndLib` and no
instance of it, and none is built here, so these say "in every such
`V`". Until one is constructed, they give no unconditional result.
-/

namespace ProofSlice

open Fragment SetLib IndLib

universe w

theorem checkAll_model (V : Type w) [IndLib V] [LevelOracle] {n : Nat} {ds : List Decl}
    (h : checkAll n Env.empty ds = true) :
    ∃ M : Name → List Nat → V, IsModel V M (constantsOf ds) :=
  model_exists V (checks_of_checkAll h)

/-- The same, with no level oracle among the hypotheses: the check
never consults one, so the classical oracle serves. -/
theorem checkAll_model' (V : Type w) [IndLib V] {n : Nat} {ds : List Decl}
    (h : checkAll n Env.empty ds = true) :
    ∃ M : Name → List Nat → V, IsModel V M (constantsOf ds) :=
  @checkAll_model V _ classicalOracle n ds h

theorem checkAll_closed_term (V : Type w) [IndLib V] [LevelOracle] {n : Nat} {ds : List Decl}
    (h : checkAll n Env.empty ds = true) {k : Nat} {e T : Expr}
    (he : inferA (applyAll ds Env.empty) k [] e = some T) (φ : Name → Nat) :
    ∃ m : EnvModel V (applyAll ds Env.empty),
      ∀ ρ : Nat → V, interp m.M φ ρ e ∈ˢ interp m.M φ ρ T := by
  obtain ⟨m, -, -, -⟩ := (checks_of_checkAll h).blockModel Env.Scoped.empty
    (BlockModel.empty (V := V) fun _ _ => pt) (fun _ _ hf => by simp at hf) (Holds.empty _)
  exact ⟨m.toEnvModel, fun ρ => closed_infer m.toEnvModel φ (inferA_sound _ k [] e T he) ρ⟩

end ProofSlice
