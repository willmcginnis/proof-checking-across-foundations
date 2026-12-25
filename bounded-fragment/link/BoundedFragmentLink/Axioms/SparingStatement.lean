/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: it speaks of `Step` and `Finds`, which restate rules of con-leche's `Red` and `Infer`, whitepaper/Fragment/Rules.lean at con-leche 4d39834, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche, modified: without
their certificates, and in a context that keeps the values of `let` variables.)
Part of the link package bounded-fragment/link/. The statement; it is proved in another file.
(0.14.0 of the package: the definitions `Step`, `Finds`, `Sparing`, `SparingDecl` and `SparingFile` stand in proved-core/ProvedCore/SparingDefs.lean now, word for word and under the same names, since the program tests the last of them.)
-/
import BoundedFragment.Eta.ProjectorsBelow
import ProvedCore.SparingDefs
import BoundedFragmentLink.Axioms.BytesMeaning

/-!
# The bound of a yes, and how a projection is written

A yes speaks of the file's constants at a bound `N` and at the level values that are covered there (`CoveredA`). Both are counted on the checked declarations, and in these a projection `s.k` has parts that the file does not have: the
motive, the levels, the parameters and the binders' types. The specification leaves them open (`TermSays.proj`). A needlessly high sort in one of them costs level values, or the bound 4 where 3 would do. What the yes says stays true;
it says less than it could. That our reader writes no such sort was trusted (docs/what-a-yes-rests-on.md, row 6 of the first table).

**`SparingFile`** is a condition on the declarations, to be read beside the specification: each projection is written with the parts that `Struct.projectors` makes (Projectors.lean) from

* a type `S.{ls} ps` that is found for `s` where it stands, by going down `s` and reducing at the head (`Finds`, `Step`), and
* levels for the fields' sorts that are at most the structure's own, and all 0 unless its recursor goes into every sort.

**`BoundStatement`**: if one reading `recs₁` of a file is so written, then **no other reading covers more**: whatever level values any accepted reading `recs₂` of the same file covers at any bound, `recs₁` covers. So two accepted sparing
readings cover the same level values at every bound (`sparing_same`).

## `Finds` is not typing, and need not be

`Finds` never looks at an argument's type, so it finds types for terms that have none. All that is asked of it is that it names no sort and no level value that does not stand in `s`, in its context or in the declarations before; for this no test
matters. That a declared term is well typed is the check's business and is asked elsewhere (`FileOk`).

So it can follow what our reader does, clause by clause (`Rewrite.infer`, `Rewrite.whnf`, proved-core/ProvedCore/Rewrite.lean): a variable bound by `let x : A := v` has the type `A`, and is `v` where a term is reduced. The first version of this
file asked con-leche's typing of `s` with `v` put in for `x`. That fails for `let s : Two Prop := mk; s.0` with `mk : Two T`, `T := Prop`: the type found for `mk` is `Two T`, the reader writes the parameter `Prop`, and the file has a yes.

**What stays outside, as far as we can tell.** In three places the reader reads a recursor from the file's record, where `Step`, `Finds` and `projectors` read the one that the block makes. These differ by `outParam` and its like alone (`consumeRecAnn`):
in the type of a recursor applied to fewer arguments than it has; in a rule's induction hypothesis over a function; and in the binders written for a structure with a recursive field. A projection that rests on such a difference is not
sparing here. None is known.

`verifyBytes_means` is not touched. (0.14.0) The program tests the condition after a yes (`sparing?`, proved-core/ProvedCore/SparingTest.lean); what follows for a file is in Eta/BoundOfBytes.lean.
-/

namespace BoundedFragmentLink

open Fragment ProvedCore

/-- **No reading of a file covers more than one whose projections are written sparingly.** -/
def BoundStatement : Prop :=
  ∀ (f : ExportFile.File) (recs₁ recs₂ : List Rec), f.Says recs₁ → f.Says recs₂ → FileOk false Env.empty recs₁ → FileOk false Env.empty recs₂ →
    SparingFile f.tables Env.empty f.tables.decls.toList recs₁ →
    ∀ (N : Nat) (c : Name) (vs : List Nat), CoveredA recs₂ N c vs → CoveredA recs₁ N c vs

/-- Two sparing readings of a file cover the same at every bound. -/
theorem sparing_same (h : BoundStatement) {f : ExportFile.File} {recs₁ recs₂ : List Rec} (h₁ : f.Says recs₁) (h₂ : f.Says recs₂)
    (o₁ : FileOk false Env.empty recs₁) (o₂ : FileOk false Env.empty recs₂) (s₁ : SparingFile f.tables Env.empty f.tables.decls.toList recs₁)
    (s₂ : SparingFile f.tables Env.empty f.tables.decls.toList recs₂) (N : Nat) (c : Name) (vs : List Nat) : CoveredA recs₁ N c vs ↔ CoveredA recs₂ N c vs :=
  ⟨h f recs₂ recs₁ h₂ h₁ o₂ o₁ s₂ N c vs, h f recs₁ recs₂ h₁ h₂ o₁ o₂ s₁ N c vs⟩

/-- **Beside `verifyBytes_means`**: of the declarations that a yes was given for, if their projections are written sparingly, no other accepted reading of the same bytes covers more. -/
theorem yes_covers_most (h : BoundStatement) {bytes : ByteArray} {budget N : Nat} (hy : (verifyBytes bytes budget).bound? = some N) :
    ∃ (f : ExportFile.File) (recs : List Rec), f.bytes = bytes ∧ f.Says recs ∧ (checkDecls recs budget).bound? = some N ∧
      (SparingFile f.tables Env.empty f.tables.decls.toList recs → ∀ (g : ExportFile.File) (recs' : List Rec), g.bytes = bytes → g.Says recs' → FileOk false Env.empty recs' →
        ∀ (N' : Nat) (c : Name) (vs : List Nat), CoveredA recs' N' c vs → CoveredA recs N' c vs) := by
  obtain ⟨f, recs, hb, -, hs, -, hc⟩ := verifyBytes_found hy
  obtain ⟨-, hok, -⟩ := checkFileA_yes (checkFileA_of_checkDecls hc)
  refine ⟨f, recs, hb, hs, hc, fun hsp g recs' hb' hs' hok' N' c vs hcov => ?_⟩
  obtain rfl := ExportFile.File.bytes_injective (hb'.trans hb.symm)
  exact h g recs recs' hs hs' hok hok' hsp N' c vs hcov

end BoundedFragmentLink
