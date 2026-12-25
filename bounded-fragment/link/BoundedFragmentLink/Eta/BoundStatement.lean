/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: it speaks of the definitions of File.lean, which name con-leche's judgments in an adapted form; con-leche is Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche.)
Part of the link package bounded-fragment/link/. The statement; it is proved in another file.
-/
import BoundedFragmentLink.Eta.File
import BoundedFragmentLink.Axioms.SparingStatement

/-!
# The bound of a yes, for files checked with structure eta

`BoundStatement` (Axioms/SparingStatement.lean) with `Eta.FileOk` for `FileOk`, twice. The condition `SparingFile` is the old one: it speaks of terms, and of no check. Since con-leche's rules accept less (`FileOk.of_fragment`), this contains the old
statement, and says more of a file that they accept: not even a reading that needs structure eta covers more.
-/

namespace BoundedFragmentLink.Eta

open Fragment ProvedCore

/-- **No reading of a file that is accepted with structure eta covers more than one whose projections are written sparingly.** -/
def EtaBoundStatement : Prop :=
  ∀ (f : ExportFile.File) (recs₁ recs₂ : List Rec), f.Says recs₁ → f.Says recs₂ → FileOk false Env.empty recs₁ → FileOk false Env.empty recs₂ →
    SparingFile f.tables Env.empty f.tables.decls.toList recs₁ →
    ∀ (N : Nat) (c : Name) (vs : List Nat), CoveredA recs₂ N c vs → CoveredA recs₁ N c vs

/-- The old statement is the special case of two readings that con-leche's rules accept. -/
theorem EtaBoundStatement.old (h : EtaBoundStatement) : BoundStatement :=
  fun f recs₁ recs₂ h₁ h₂ o₁ o₂ => h f recs₁ recs₂ h₁ h₂ (.of_fragment o₁) (.of_fragment o₂)

end BoundedFragmentLink.Eta
