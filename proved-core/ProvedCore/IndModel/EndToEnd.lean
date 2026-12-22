/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.4.0.
-/
import ProvedCore.EndToEnd
import ProvedCore.IndModel.TupleTag
import ProvedCore.IndModel.FromConLeche

/-!
# `run_model` with its library hypothesis replaced

`ProvedCore.run_model` (`ProvedCore/EndToEnd.lean`) is stated for a `V` with `[IndLib V]`. Here
its conclusion is restated, copied verbatim, under other hypotheses:

* `run_model_of_univLib`: any `V` with the fragment's `UnivLib V` (the universes alone), through
  `indLibOfUnivLib` (`TupleTag.lean`). This is the headline form. `UnivLib V` and
  `IndLib V` give each other (`IndLib` extends `UnivLib`; `indLibOfUnivLib` goes back), and
  `UnivLib V` is implied by `ConLeche.SetTheory V` (machine-checked, `univLibOfSetTheory`);
  whether that implication is strict is not proved.
* `run_model_of_setTheory`: any `V` with con-leche's `ConLeche.SetTheory V`, through
  `univLibOfSetTheory` (`FromConLeche.lean`).

**These are conditional theorems.** Neither hypothesis is shown inhabited here. A written
argument, not machine-checked and resting on two premises (README.md, "Why the assumption is not removed"),
says that Lean 4 proves neither `Nonempty (Fragment.UnivLib V)` nor
`Nonempty (ConLeche.SetTheory V)` for any `V`: each hypothesis asks for an ω-chain of
Grothendieck universes (ω inaccessible cardinals suffice; that they are needed is not shown).
So the results hold under con-leche's set-theory interface as stated in Lean; they
are not results about plain ZF, and `run_model`'s hypothesis is not discharged by them.

In each proof the `IndLib V` passed to `run_model` is the one built from the theorem's own
hypothesis (`@run_model V (indLibOfUnivLib V) …`), and the `SetLib V` in the conclusion
(`IsModel V M …`) is that hypothesis's: for `run_model_of_univLib` the given `UnivLib V`'s, and
for `run_model_of_setTheory` the one of `univLibOfSetTheory V`, made a local instance in that
section only.
-/

namespace ProvedCore.IndModel

open Fragment SetLib IndLib

universe w

section OfUnivLib

/-- **`run_model` under the universes alone** (conditional; see the module docstring): for any
`V` with the fragment's `UnivLib V`, a run that accepts every declaration has a model in `V`,
and every inductive block's records agree with the generated block that is stored, the recursor up
to the consumed annotations (`BlockMatches`; that those are identities is the separate
`run_blocks_annotations`). The conclusion is `run_model`'s, verbatim. -/
theorem run_model_of_univLib (V : Type w) [UnivLib V] (decls : List Checker.Translate.FDecl)
    (budget : Nat) (h : ∀ it ∈ (run decls budget).items, it.outcome = .accepted) :
    (∃ M : Name → List Nat → V, IsModel V M (constantsOf (decls.flatMap fun d => toDecls d .accepted))) ∧
      ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ decls →
        ∃ S, specOfE types ctors recs = .ok S ∧ BlockMatches types ctors recs S :=
  @run_model V (indLibOfUnivLib V) decls budget h

end OfUnivLib

section OfSetTheory

attribute [local instance] univLibOfSetTheory

/-- **`run_model` under con-leche's set-theory interface as stated in Lean** (conditional; see
the module docstring): for any `V` with `ConLeche.SetTheory V`, a run that accepts every
declaration has a model in `V` (membership con-leche's, universes con-leche's tower `tg`), and
every inductive block's records agree with the generated block that is stored, the recursor up to
the consumed annotations (`BlockMatches`). The conclusion is `run_model`'s, verbatim; its
`SetLib V` is `univLibOfSetTheory V`'s, the only instance in scope. -/
theorem run_model_of_setTheory (V : Type w) [ConLeche.SetTheory V]
    (decls : List Checker.Translate.FDecl) (budget : Nat)
    (h : ∀ it ∈ (run decls budget).items, it.outcome = .accepted) :
    (∃ M : Name → List Nat → V, IsModel V M (constantsOf (decls.flatMap fun d => toDecls d .accepted))) ∧
      ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ decls →
        ∃ S, specOfE types ctors recs = .ok S ∧ BlockMatches types ctors recs S :=
  @run_model_of_univLib V (univLibOfSetTheory V) decls budget h

end OfSetTheory

end ProvedCore.IndModel
