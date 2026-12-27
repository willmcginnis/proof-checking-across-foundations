/-
SPDX-License-Identifier: Apache-2.0
Part of zf-wider 0.1.0. The statement; the proof is in Proof.lean beside it.
-/
import ZfWider.Defs

/-!
# A `∀` of the wider condition lies in its stage

**The case on which the wider condition stands or falls.** In zf-stages' proof the one rule that needs a `∀` to lie in its sort's set is `Infer.pi`. Three claims,
over any structure with zf-stages' laws and none more:

1. the rule itself, for the wider `Val`: with both parts read as types, the `∀` has the whole claim of `Infer`, membership and the new clause `one` among it.
   That what the list calls a proposition has sort zero is a premise; `syntax_kept` gives it;
2. the reading "`A`'s type reduces to `Sort u`, so `A` is a type of that sort" (`typeSem_of_infer` in zf-stages), with the new clause;
3. the new clause for a family of the list `one`, from what the list asks of the model.

-/

namespace ZfStages.Wider
open Fragment
open ZfStages.SetLib ZfStages.IndLib

universe u

def PiStatement : Prop :=
  ∀ (V : Type u) [IndLib V] (H : Heads) (env : Env) (m : EnvModel V env) (φ : Name → Nat),
    (∀ (Γ : List Expr) (A B : Expr) (u v : Level),
      (isProp H A = true → Level.eval φ u = 0) → (isProp H B = true → Level.eval φ v = 0) →
      TypeSem H m φ Γ A u → TypeSem H m φ (A :: Γ) B v → InferSem H m φ Γ (.pi A B) (.sort (.imax u v))) ∧
    ∀ [LevelOracle], EnvShape H env →
      (∀ (Γ : List Expr) (A S : Expr) (u : Level), Typ H A → Infer env Γ A S → Red env Γ S (.sort u) →
        InferSem H m φ Γ A S → RedSem m φ Γ S (.sort u) → TypeSem H m φ Γ A u) ∧
      ∀ (Γ : List Expr) (e : Expr) (u : Level), OneLaw H m → Infer env Γ e (.sort u) → headed H.one e 0 = true →
        (∀ ρ : Nat → V, Sat m.M φ Γ ρ → WellDenoted m.M φ ρ e) → ∀ D, OneBound m φ Γ e D (Level.eval φ u)

end ZfStages.Wider
