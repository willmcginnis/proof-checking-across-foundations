/-
SPDX-License-Identifier: Apache-2.0
Part of zf-wider 0.1.0. The statement; the proof is in Proof.lean beside it.
-/
import ZfWider.Defs

/-!
# The wider condition is kept by everything the checker does to a term

By lifting, by putting a value in for a variable, by level instances; and, in an environment of the shape, by reduction (every rule of `Red`, the recursors' among
them), which keeps `Val` with no typing asked. Given `Infer`, inference keeps `Typ`, in a context of types.

The last clause: given `Infer`, the type inferred for what the list calls a proposition is literally a sort, and that sort is zero at all level values.

-/

namespace ZfStages.Wider
open Fragment
open ZfStages.SetLib ZfStages.IndLib

universe u

def SyntaxStatement : Prop :=
  ∀ H : Heads,
    (∀ (e : Expr) (t : Bool) (n k : Nat), Shape H e t → Shape H (e.liftN n k) t) ∧
    (∀ (e a : Expr) (t : Bool) (k : Nat), Val H a → Shape H e t → Shape H (e.inst a k) t) ∧
    (∀ (e : Expr) (t : Bool) (ps : List Name) (ls : List Level), Shape H e t → Shape H (e.instL ps ls) t) ∧
    ∀ [LevelOracle] (env : Env), EnvShape H env →
      (∀ Γ e e', Red env Γ e e' → Val H e → Val H e') ∧
      (∀ Γ e T, Infer env Γ e T → CtxTyp H Γ → Typ H e → Typ H T) ∧
      ∀ Γ e T, Infer env Γ e T → isProp H e = true → ∃ w, T = .sort w ∧ ∀ φ, Level.eval φ w = 0

end ZfStages.Wider
