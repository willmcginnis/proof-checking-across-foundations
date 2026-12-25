/-
SPDX-License-Identifier: MIT OR Apache-2.0
New in bounded-fragment. The statement; it is proved in another file.
-/
import BoundedFragment.Axioms.Layer
import BoundedFragment.Eta.Projectors

/-!
# In every model, a value of a structure is its constructor at its projections

`t` and `c.{ls} ps t.0 … t.(n-1)` (`Struct.expand`) have one value, for any number of fields, each type free to depend on the parameters and on the fields before it, and for a recursive structure too.

It is said of terms, and the hypotheses are what the soundness proof of a rule has in hand where the rule is used (EtaSoundProof/Sound.lean), so that nothing has to be converted there:

* the type `S.{ls} ps` is well denoted, a type, and within the bound; `t` is well denoted and a member of it;
* the type of each field, as it stands in the projector's motive, is well denoted and a member of `Sort us[k]`, for every `x` in `S ps`: this is what makes the recursor's application well typed;
* `t`'s value is not the point. Where it is (every proof has that value) nothing is claimed, as in `RedSem`; there the structure is a proposition.

The conclusion is that of `RedSem` (Motive.lean): the expanded term is well denoted, and has the value of `t`.
-/

namespace BoundedFragment
open Fragment BoundedFragment.SetLib

universe u

/-- **In every model, a value of a structure is its constructor at its projections.** -/
def ExpandStatement : Prop :=
  ∀ (V : Type u) [IndLib V] (adm : Name → List Nat → Prop) (env : Env) (m : BlockModel V adm env),
    EnvBelow adm (SetLib.bound (V := V)) env → Env.Scoped env → BlocksCovered adm (SetLib.bound (V := V)) env →
    ∀ (S : IndSpec) (c : CtorSpec), IsStructure env S c →
    ∀ (φ : Name → Nat) (ρ : Nat → V) (ls : List Level) (ps : List Expr) (us : List Level) (t : Expr),
      ls.length = S.lparams.length → ps.length = S.nP → us.length = c.fields.length →
      -- the levels: each field's sort is below the bound; and a recursor that eliminates into propositions alone serves fields that are propositions
      (∀ u ∈ us, Level.eval φ u < SetLib.bound (V := V)) → (S.large = true ∨ ∀ u ∈ us, Level.eval φ u = 0) →
      -- the type `S.{ls} ps`
      Below adm (SetLib.bound (V := V)) φ (Struct.typeAt S ls ps) → WellDenoted m.M φ ρ (Struct.typeAt S ls ps) → IsTy (interp m.M φ ρ (Struct.typeAt S ls ps)) →
      -- the fields' types, at every `x` in it
      (∀ (k : Nat) (F : Expr) (u : Level), (Struct.fieldTypes S c ls ps us)[k]? = some F → us[k]? = some u → ∀ x, x ∈ˢ interp m.M φ ρ (Struct.typeAt S ls ps) →
        WellDenoted m.M φ (cons x ρ) F ∧ interp m.M φ (cons x ρ) F ∈ˢ typeU (Level.eval φ u)) →
      -- the term `t : S.{ls} ps`
      WellDenoted m.M φ ρ t → interp m.M φ ρ t ∈ˢ interp m.M φ ρ (Struct.typeAt S ls ps) → interp m.M φ ρ t ≠ pt →
      WellDenoted m.M φ ρ (Struct.expand S c ls ps us t) ∧ interp m.M φ ρ t = interp m.M φ ρ (Struct.expand S c ls ps us t)

end BoundedFragment
