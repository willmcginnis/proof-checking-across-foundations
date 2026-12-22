/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core-bridge-mathlib 0.1.0, a separate Lake package beside proved-core.
-/
import ConLecheBridge.Carneiro
import ProvedCore.IndModel.EndToEnd

/-!
# `run_model` under ω inaccessible cardinals

`ProvedCore.IndModel.run_model_of_setTheory` (proved-core, `ProvedCore/IndModel/EndToEnd.lean`)
restates `ProvedCore.run_model` for any `V` with con-leche's `ConLeche.SetTheory V`. Here that
hypothesis is met by con-leche's bridge to Mario Carneiro's lean4lean-model: for
`h : ConLecheBridge.OmegaInaccessibles.{u}` (*a strictly increasing `ℕ`-indexed sequence of
inaccessible cardinals*, Carneiro's hypothesis), `ConLecheBridge.setTheoryOfCarneiro h` is a
`ConLeche.SetTheory` instance on Mathlib's `ZFSet.{u}`, with the universe chain `V_ (κ n).ord`.

**Credit.** `ConLecheBridge.OmegaInaccessibles` and `ConLecheBridge.setTheoryOfCarneiro` are
con-leche's (<https://github.com/leanprover/con-leche>, file
`bridge/lean4lean-model/ConLecheBridge/Carneiro.lean` at commit
4d3983423b57b7aa127118e1677517e5b40b959e, Apache-2.0), required unchanged by this package's
lakefile; the hypothesis there is transcribed from Carneiro's lean4lean-model.

**This is a conditional theorem.** Its hypothesis is ω strongly inaccessible cardinals. A
written argument, not machine-checked (proved-core's README.md, "Why the assumption is not removed"),
says that Lean 4 cannot prove this hypothesis, assuming Lean 4 is consistent and satisfies the
bounded consistency comparison named there; the chain from this hypothesis to
`ConLeche.SetTheory` to `UnivLib` is machine-checked. Whether Lean can refute this hypothesis
is not argued. The result gives a model in
Mathlib's `ZFSet`, under ω inaccessible cardinals: it is not a result in ZF or ZFC alone, and
`run_model`'s hypothesis `[IndLib V]` is not proved here, only replaced by this one.

The `ConLeche.SetTheory ZFSet.{u}` instance used is exactly `setTheoryOfCarneiro h`: it is bound
by `letI` in the statement and passed explicitly in the proof. `Checks.lean` in this package
found no global instance on `ZFSet.{0}`.
-/

namespace ProvedCore.IndModel

open Fragment SetLib IndLib

universe u

section OfOmegaInaccessibles

attribute [local instance] univLibOfSetTheory

/-- **`run_model` under ω inaccessible cardinals** (conditional; see the module docstring): if
there are ω strongly inaccessible cardinals (Carneiro's `OmegaInaccessibles`, as transcribed in
con-leche's bridge), a run that accepts every declaration has a model in Mathlib's `ZFSet.{u}`
(membership Mathlib's, universes con-leche's tower `tg` over the bridge's chain `V_ (κ n).ord`),
and every inductive block's records agree with the generated block that is stored, the recursor up
to the consumed annotations (`BlockMatches`). The conclusion is
`run_model_of_setTheory`'s (so `run_model`'s), verbatim, with `V := ZFSet.{u}` and the set-theory
instance `ConLecheBridge.setTheoryOfCarneiro h`. -/
theorem run_model_of_omegaInaccessibles (h : ConLecheBridge.OmegaInaccessibles.{u})
    (decls : List Checker.Translate.FDecl) (budget : Nat)
    (hacc : ∀ it ∈ (ProvedCore.run decls budget).items, it.outcome = .accepted) :
    letI : ConLeche.SetTheory ZFSet.{u} := ConLecheBridge.setTheoryOfCarneiro h;
    (∃ M : Name → List Nat → ZFSet.{u},
        IsModel ZFSet.{u} M (constantsOf (decls.flatMap fun d => toDecls d .accepted))) ∧
      ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ decls →
        ∃ S, specOfE types ctors recs = .ok S ∧ BlockMatches types ctors recs S :=
  @run_model_of_setTheory ZFSet.{u} (ConLecheBridge.setTheoryOfCarneiro h) decls budget hacc

end OfOmegaInaccessibles

/--
info: 'ProvedCore.IndModel.run_model_of_omegaInaccessibles' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms run_model_of_omegaInaccessibles

end ProvedCore.IndModel
