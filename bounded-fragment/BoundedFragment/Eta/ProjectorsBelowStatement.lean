/-
SPDX-License-Identifier: MIT OR Apache-2.0
New in bounded-fragment. The statement; it is proved in another file.
-/
import BoundedFragment.Axioms.Layer
import BoundedFragment.Eta.Projectors

/-!
# The projections of a structure name no higher sort than its type does

A projection written as a term of the fragment has parts that do not stand in the file: the motive, the binders' types, a level for the motive's sort (Projectors.lean). A model speaks of a term only where all its sorts are below
the bound `N` and all its constants stand at level values that are covered (`Below adm N φ`). So these parts could cost something: a higher bound, or level values.

They do not: **where the type `S.{ls} ps` is within the bound, so is every projector of it**, for any set `adm` of covered level values that holds a structure's constructor and recursor where it holds the structure
(`BlocksCovered`), in an environment within the bound (`EnvBelow`). The levels given for the fields are at most the structure's own, as con-leche and Lean ask when a structure is declared; and all are 0 unless the structure's recursor goes into every sort.

No model and no typing occurs. Used in two places: the soundness of the rules with structure eta needs that the new rule keeps terms within the bound (SoundStatement.lean), and so does the comparison of what two
readings of a file cover (bounded-fragment/link/BoundedFragmentLink/Axioms/SparingStatement.lean).
-/

namespace BoundedFragment
open Fragment

/-- **Where a structure's type is within the bound, its projectors are**, under the conditions above. -/
def ProjectorsBelowStatement : Prop :=
  ∀ (adm : Name → List Nat → Prop) (N : Nat) (env : Env), EnvBelow adm N env → BlocksCovered adm N env →
    ∀ (S : IndSpec) (c : CtorSpec), IsStructure env S c →
    ∀ (φ : Name → Nat) (ls : List Level) (ps : List Expr) (us : List Level),
      ls.length = S.lparams.length → ps.length = S.nP → us.length = c.fields.length →
      Below adm N φ (Struct.typeAt S ls ps) →
      (∀ u ∈ us, Level.eval φ u ≤ Level.eval φ (S.sort.subst S.lparams ls)) → (S.large = true ∨ ∀ u ∈ us, Level.eval φ u = 0) →
      ∀ q ∈ Struct.projectors S c ls ps us, Below adm N φ q

end BoundedFragment
