/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: `SoundClaims` restates the statement of con-leche's `soundness`, Sound.lean of its proof fragment at con-leche 4d39834, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche, modified: in its bounded form
(BoundedFragment/Sound.lean), for the rules with structure eta, with `BlockModel` for `EnvModel`, and with the hypotheses `Env.Scoped` and `BlocksCovered` more.)
Parts of this file restate con-leche's text.
New in bounded-fragment. The statement; it is proved in another file.
-/
import BoundedFragment.Eta.Rules
import BoundedFragment.Eta.ExpandStatement
import BoundedFragment.Eta.ProjectorsBelowStatement
import BoundedFragment.Sound

/-!
# The rules with structure eta are sound in every model

Two claims about the relations of Rules.lean:

* **`Contains`**: whatever con-leche's rules derive, these derive. So every file checked today is checked by them too.
* **`SoundClaims`**: they are sound, in the words of `BoundedFragment.soundness` (Sound.lean): the same three claims `RedSem`, `DefEqSem`, `InferSem`, about the same models. The hypotheses are those of `soundness` and what the new rule
  needs beside them: the model remembers its blocks (`BlockModel` for `EnvModel`), the environment is in scope, and where the model speaks of a structure it speaks of its constructor and recursor (`BlocksCovered`).
  All three are proved of the model of every accepted file: `fileOk_model` (bounded-fragment/link/BoundedFragmentLink/Axioms/OneModel.lean) and `blocksCovered_of_checks` (…/CoveredRec.lean).

`ExpandStatement` and `ProjectorsBelowStatement` are hypotheses here; both are proved (Expand.lean, ProjectorsBelow.lean).

**What this does not give**: a model of a file whose declarations were checked by these rules. The models are built along con-leche's `Checks` (`install_def'`, `install_ind'`), whose judgments are the ones without the new rule; those
steps have to be said again for these. That is ModelStatement.lean.
-/

namespace BoundedFragment.Eta
open Fragment BoundedFragment.SetLib

universe u

/-- **con-leche's five relations are contained in these.** -/
def Contains : Prop :=
  ∀ [LevelOracle] (env : Env),
    (∀ {Γ : List Expr} {e e' : Expr}, Fragment.Red env Γ e e' → Red env Γ e e') ∧
    (∀ {Γ : List Expr} {a b : Expr}, Fragment.DefEq env Γ a b → DefEq env Γ a b) ∧
    (∀ {Γ : List Expr} {a b : Expr}, Fragment.DefEqLams env Γ a b → DefEqLams env Γ a b) ∧
    (∀ {Γ : List Expr} {T a b : Expr}, Fragment.DefEqIn env Γ T a b → DefEqIn env Γ T a b) ∧
    (∀ {Γ : List Expr} {e T : Expr}, Fragment.Infer env Γ e T → Infer env Γ e T)

/-- **The claims of `soundness`, for these rules.** -/
def SoundClaims : Prop :=
  ∀ [LevelOracle] (V : Type u) [IndLib V] (adm : Name → List Nat → Prop) (env : Env) (m : BlockModel V adm env) (φ : Name → Nat),
    EnvBelow adm (bound (V := V)) env → Env.Scoped env → BlocksCovered adm (bound (V := V)) env →
    (∀ {Γ : List Expr} {e e' : Expr}, Red env Γ e e' → CtxBelow adm (bound (V := V)) φ Γ →
      BelowTy adm (bound (V := V)) φ e → RedSem m.toEnvModel φ Γ e e') ∧
    (∀ {Γ : List Expr} {a b : Expr}, DefEq env Γ a b → CtxBelow adm (bound (V := V)) φ Γ →
      BelowTy adm (bound (V := V)) φ a → BelowTy adm (bound (V := V)) φ b → DefEqSem m.toEnvModel φ Γ a b) ∧
    (∀ {Γ : List Expr} {e T : Expr}, Infer env Γ e T → CtxBelow adm (bound (V := V)) φ Γ →
      Below adm (bound (V := V)) φ e → InferSem m.toEnvModel φ Γ e T)

/-- **The rules with structure eta contain con-leche's, and are sound in every model**, given `ExpandStatement` and `ProjectorsBelowStatement`. -/
def EtaSoundStatement : Prop := ExpandStatement.{u} → ProjectorsBelowStatement → Contains ∧ SoundClaims.{u}

end BoundedFragment.Eta
