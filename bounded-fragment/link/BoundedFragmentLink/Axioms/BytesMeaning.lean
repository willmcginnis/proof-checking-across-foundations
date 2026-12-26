/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the link package bounded-fragment/link/ 0.10.1 (0.12.0: the constants that Lean's kernel knows by name are Lean's own). New: the theorem about the bytes of a file, with one model for all that is said of the file.
-/
import BoundedFragmentLink.Bytes
import BoundedFragmentLink.Axioms.ProjectionsInFile
import BoundedFragmentLink.Axioms.LiteralsInFile

/-!
# What the bytes of an accepted file mean

`verifyBytes_yes` (Bytes.lean) says that the bytes are an export file, what declarations its records say, and that `GoodWith` holds of these. In the declarations a projection, a number and a string are written otherwise
than in the file. `verifyBytes_means` adds that this changes nothing: there is ONE model of the file's constants that is as `GoodWith` says (`ModelOf`), in which what stands for `s.k` is field `k` of `s`, or a proof (`FileProjections`), and
every number and every string is what Lean's kernel takes it for, over Lean's own constants (`FileLiterals`). So these may be used together: that `s.k` is a field, and that terms of different constructors differ. The yes is the only hypothesis.
(A yes here is one by con-leche's rules, `bound?`. For one with structure eta, `boundEta?`, see `Eta/BytesMeaning.lean`.)

**It does not say that Lean's kernel would accept the file.** The proofs are checked after projections, numbers and strings are written out, and two terms that Lean tells apart may then be one: a file is known with a true theorem that has
a yes and that Lean rejects (verify-tests/rs-rec-is-proj.ndjson; docs/what-a-yes-rests-on.md). What is accepted is true in the model as said.

**A file with opaque constants** (0.15.0): `opaque c : T := v` stands in the declarations as `def c : T := v`, which says that `c` has the value of `v` in the model. That nothing after it was checked with that value is another theorem about the same yes,
`verifyBytes_hides` (OpaqueBytes.lean), and of such a file neither should be told without the other.
-/

namespace BoundedFragmentLink

open Fragment ProvedCore

/-- A yes to declarations is a yes of `checkFileA`, whichever of the two checks was asked. -/
theorem checkFileA_of_checkDecls {recs : List Rec} {budget N : Nat} (h : (checkDecls recs budget).bound? = some N) : (checkFileA verifyBounds recs budget).bound? = some N := by
  unfold checkDecls at h
  split at h
  · rename_i hg
    obtain ⟨ds, rfl⟩ := eq_decls_of_givenNames hg
    rw [declsOf_map_decl] at h
    rw [checkFileA_bound_decls]
    exact h
  · exact h

/-- **What a yes says about the bytes of a file, whole.** As in `verifyBytes_yes`: the bytes are what the exporter writes for `f` and for nothing else, each record stands after those it speaks of, `f` says the
declarations `recs`, and `GoodWith` holds of these. Each constant of the file that Lean's kernel computes or compares by its name alone (`kernelNames`: `Nat.zero`, `Nat.succ`, `Nat.add` and thirteen more operations, and `Bool.true`) is Lean's own, with all it is made of (`LeansOwn`), whether
or not the file has a number; and no constant's name begins with `_nested`, which the kernel keeps for itself (`isNested`). And there is a model `M` of the file's constants, one for all that follows, such that

* `M` is as `GoodWith` says of its model (`ModelOf`);
* a well-typed term that is written as a projection is has the value of the field, or is a proof, if it and its context are within the bound and its variables have values of their types (`ProjectionsAreFields`);
* so it is with what stands in the file's declarations for each projection record of `f`, at the level values covered (`FileProjections`);
* for every number and every string of `f` the file declares Lean's own constants, and the term for it has the type `Nat` or `String` and the value of what Lean's kernel takes it for (`FileLiterals`).

A constant that the file declares `opaque` stands in `recs` as a definition: that is what its value is in the model, and not that later proofs had it. That they did not is `verifyBytes_hides` (OpaqueBytes.lean), which belongs beside this theorem for a file that has one. -/
theorem verifyBytes_means (bytes : ByteArray) (budget N : Nat) (h : (verifyBytes bytes budget).bound? = some N) :
    ∃ (f : ExportFile.File) (recs : List Rec),
      f.bytes = bytes ∧ (∀ g : ExportFile.File, g.bytes = bytes → g = f) ∧
      f.inOrder = true ∧ f.Says recs ∧ (∀ n ∈ kernelNames, n ∈ recs.flatMap Rec.declares → LeansOwn recs n) ∧ (∀ n ∈ recs.flatMap Rec.declares, isNested n = false) ∧
      (N = 3 ∨ N = 4) ∧ ∃ hN : N ≤ 4, @GoodWith (givenNames recs) N ZFSet.{4} (classesUpTo4 N hN) recs ∧
        ∃ M : Name → List Nat → ZFSet.{4}, @ModelOf N ZFSet.{4} (classesUpTo4 N hN) recs M ∧ @ProjectionsAreFields N ZFSet.{4} (classesUpTo4 N hN) recs M ∧
          @FileProjections N ZFSet.{4} (classesUpTo4 N hN) f.tables recs M ∧ @FileLiterals N ZFSet.{4} (classesUpTo4 N hN) f.tables recs M := by
  obtain ⟨f, recs, hb, ho, hs, hlit, hc⟩ := verifyBytes_found h
  obtain ⟨h34, hN, hg⟩ := accepted_yes recs N hc
  obtain ⟨-, hok, A, hlev, hcov⟩ := hc
  obtain ⟨m, hm, hsc, hE, hbelow, hfind⟩ := @fileOk_model N ZFSet.{4} (classesUpTo4 N hN) recs A hok hlev hcov
  exact ⟨f, recs, hb, fun g hg => ExportFile.File.bytes_injective (hg.trans hb.symm), ho, hs, hlit.names, hlit.nested, h34, hN, hg, _, hm,
    @projectionsAreFields N ZFSet.{4} (classesUpTo4 N hN) recs m hsc hE hfind,
    @fileProjections N ZFSet.{4} (classesUpTo4 N hN) f.tables recs hs.decls hok (@GoodWith.blocks _ _ _ (classesUpTo4 N hN) _ hg) m hsc hE hbelow hfind,
    @fileLiterals N ZFSet.{4} (classesUpTo4 N hN) f recs hlit (@GoodWith.covered _ _ _ (classesUpTo4 N hN) _ hg) m hE⟩

end BoundedFragmentLink

/-- info: 'BoundedFragmentLink.verifyBytes_means' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BoundedFragmentLink.verifyBytes_means
