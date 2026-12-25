/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: it speaks of the definitions of File.lean, which name con-leche's judgments in an adapted form; con-leche is Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche.)
Part of the link package bounded-fragment/link/. The statement; it is proved in another file.
-/
import BoundedFragmentLink.Eta.File

/-!
# What a yes would say of a file checked with structure eta

`EtaMeaningStatement` is to `Eta.FileOk` what `goodWith_of_fileOk`, `fileOk_model` and `verifyBytes_means` are to `FileOk`. For a list of records each accepted with structure eta, whose levels pass the census at the bound `N`:

* all of `Eta.GoodWith` holds;
* and there is ONE model that is as `GoodWith` says, in which a term written for a projection is the field or a proof, under the conditions of `ProjectionsAreFields`; and if the records are what an export file says, whose constants with a name known to Lean's kernel are Lean's own (`KernelNamesOk`), then in
  the same model what stands for the file's own projections, numbers and strings is what Lean takes it for (`FileProjections`, `FileLiterals`: the old definitions, unchanged).

No program occurs. A checker that uses structure eta has to give `Eta.FileOk` of what it accepts, in place of `FileOk`; the rest of `verifyBytes_means` (that the bytes are the file's, and no other file's) is about the reader, and stays.
-/

namespace BoundedFragmentLink.Eta

open Fragment ProvedCore

universe w

/-- **What acceptance with structure eta means for a file.** -/
def EtaMeaningStatement : Prop :=
  ∀ (N : Nat) (V : Type w) [BoundedChain.IndLibB N V] (recs : List Rec) (A : List (Name × List Nat)),
    FileOk false Env.empty recs → BoundedFragment.levelCensus N A (fileDeclsA recs) = true → coversZero A (fileDeclsA recs) = true →
    GoodWith (givenNames recs) N V recs ∧
    ∃ M : Name → List Nat → V, ModelOf N V recs M ∧ ProjectionsAreFields N V recs M ∧
      ∀ f : ExportFile.File, f.Says recs → KernelNamesOk f recs → FileProjections N V f.tables recs M ∧ FileLiterals N V f.tables recs M

end BoundedFragmentLink.Eta
