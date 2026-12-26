/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the link package bounded-fragment/link/ 0.13.0. New: the theorem about the bytes of a file that got a yes with structure eta.
-/
import BoundedFragmentLink.Eta.Meaning
import ProvedCore.VerifyBytes

/-!
# What the bytes of a file mean that is accepted with structure eta

`verifyBytes` (proved-core 0.15.0) has two kinds of yes. `bound?` is the one there was: every declaration passes con-leche's rules, and `verifyBytes_means` says what it means. It is unchanged. `boundEta?` is the other: con-leche's rules did not
settle the file, and every declaration passes with structure eta beside them. `verifyBytes_means_eta` says what that means. It is `verifyBytes_means` line by line, with `Eta.GoodWith`, `Eta.ModelOf` and `Eta.ProjectionsAreFields` (Eta/File.lean, where
a table says how they differ from the old ones: the proofs are derivations by the rules with structure eta, and what is said of all well-typed terms is said of more terms). An inductive type passes con-leche's own rules in both.
-/

namespace BoundedFragmentLink

open Fragment ProvedCore

/-- What the program finds of the records is what `Eta.FileOk` says: the two definitions have the same text. -/
theorem Eta.fileOk_of {q : Bool} {E : Env} {fs : List Rec} (h : FileOkE q E fs) : Eta.FileOk q E fs := by
  induction h with
  | nil => exact .nil
  | @cons q E f fs h _ ih =>
    refine .cons ?_ ih
    cases f with
    | decl d => exact h
    | ax c => exact h
    | quot cs => exact h

/-- **What a yes with structure eta says about the bytes of a file, whole.** As `verifyBytes_means`, for `boundEta?`: the bytes are what the exporter writes for `f` and for nothing else, each record stands after those it speaks of, `f` says the
declarations `recs`, the constants that Lean's kernel knows by name are Lean's own, `Eta.GoodWith` holds of the declarations (each definition and each theorem passes con-leche's rules with structure eta, each inductive type con-leche's own), and in ONE
model, as `Eta.GoodWith` says of it, a term written for a projection is the field or a proof, under the conditions of `Eta.ProjectionsAreFields` and, for those of the file, of `FileProjections`; and every number and string is what Lean's kernel takes it for.

A constant that the file declares `opaque` stands in `recs` as a definition: that is what its value is in the model, and not that later proofs had it. That they did not is `verifyBytes_hides_eta` (OpaqueBytes.lean), which belongs beside this theorem for a file that has one. -/
theorem verifyBytes_means_eta (bytes : ByteArray) (budget N : Nat) (h : (verifyBytes bytes budget).boundEta? = some N) :
    ∃ (f : ExportFile.File) (recs : List Rec),
      f.bytes = bytes ∧ (∀ g : ExportFile.File, g.bytes = bytes → g = f) ∧
      f.inOrder = true ∧ f.Says recs ∧ (∀ n ∈ kernelNames, n ∈ recs.flatMap Rec.declares → LeansOwn recs n) ∧ (∀ n ∈ recs.flatMap Rec.declares, isNested n = false) ∧
      (N = 3 ∨ N = 4) ∧ ∃ hN : N ≤ 4, @Eta.GoodWith (givenNames recs) N ZFSet.{4} (classesUpTo4 N hN) recs ∧
        ∃ M : Name → List Nat → ZFSet.{4}, @Eta.ModelOf N ZFSet.{4} (classesUpTo4 N hN) recs M ∧ @Eta.ProjectionsAreFields N ZFSet.{4} (classesUpTo4 N hN) recs M ∧
          @FileProjections N ZFSet.{4} (classesUpTo4 N hN) f.tables recs M ∧ @FileLiterals N ZFSet.{4} (classesUpTo4 N hN) f.tables recs M := by
  obtain ⟨f, recs, hb, ho, hs, hlit, hN, hok, A, hlev, hcov⟩ := verifyBytes_foundEta h
  have h34 : N = 3 ∨ N = 4 := by simpa [verifyBounds] using hN
  have hN4 : N ≤ 4 := by omega
  obtain ⟨hg, M, hm, hp, hf⟩ := @Eta.etaMeaning N ZFSet.{4} (classesUpTo4 N hN4) recs A (Eta.fileOk_of hok) hlev hcov
  obtain ⟨h1, h2⟩ := hf f hs hlit
  exact ⟨f, recs, hb, fun g hg => ExportFile.File.bytes_injective (hg.trans hb.symm), ho, hs, hlit.names, hlit.nested, h34, hN4, hg, M, hm, hp, h1, h2⟩

end BoundedFragmentLink

/-- info: 'BoundedFragmentLink.verifyBytes_means_eta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BoundedFragmentLink.verifyBytes_means_eta
