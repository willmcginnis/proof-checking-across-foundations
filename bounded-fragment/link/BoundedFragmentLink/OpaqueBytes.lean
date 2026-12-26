/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the link package bounded-fragment/link/ 0.15.0. New: what a yes says of a file's opaque constants.
-/
import BoundedFragmentLink.Eta.BytesMeaning

/-!
# What a yes says of the opaque constants of a file

A record `opaque c : T := v` is the declaration `def c : T := v` in `verifyBytes_means` (`ExportFile.Tables.DeclSays`, clause `opaq`). There "def" means: `c` has the type `T`, and in the model the value of `v`. That is true of such a constant, but it is not all that the word says in Lean:
**nothing after it may use `v`**. `verifyBytes_hides` says that nothing did. For a file with opaque constants the two belong together, and neither should be told without the other: from `verifyBytes_means` alone a reader would believe that the file wrote `def c`, that
Lean takes `c = v` by unfolding `c`, and that later proofs may have used `v`.

The opaque constants are read off the file's own records (`Tables.IsOpaque`), not off the declarations.
-/

namespace BoundedFragmentLink

open Fragment ProvedCore

/-- **The opaque constants of the file `f`, whose declarations are `recs`, are opaque to the check.** `H` names them, and the parts are:

* `names`: `H` names those that the file's records declare `opaque`, and no others;
* `hidden`: every declaration is accepted (`RecOk`: a declaration passes con-leche's rules, an axiom is Lean's own) in the environment `hiddenEnv H before` of the declarations before it, **in which each constant that `H` names is a name with a type and has no value**;
* `any_value`: **which value it is does not matter to anything that follows.** Take an opaque constant `c` of the file, and in the place of its value `v` any `w` that is accepted there: `RecOk`, after the declarations before it, their hidden values
  hidden. That is more than its type: `def c : T := w` passes con-leche's rules; if `c` is `outParam`, `semiOutParam`, `optParam` or `autoParam`, `w` is the identity (`AnnOk`); and after the quotient constants `T` and `w` name none of the two constants that the check stores beside them (`auxFree`). Given that, every declaration passes the rules, with `w` in the place of `v`: with the values hidden (`FileOkH`), and also as `FileOk` says it, with every value there. **Of the universe levels this says nothing:** the bound `N` is counted with the file's own values, and with a `w` of higher
  levels the file may have a higher bound or none, and so no yes;
* `lean`: no constant that Lean's kernel computes or compares by its name alone, or writes numbers and strings with, and nothing that such a constant is made of in Lean's library, is among them (`LibraryShown`; `semiOutParam`, `optParam` and `autoParam`, which the kernel takes off binder types, are not meant). To the kernel these are what they are in the library, whatever the file calls opaque; so `verify` gives a file no yes in which one is. -/
structure Hides (f : ExportFile.File) (recs : List Rec) (H : Name → Bool) : Prop where
  names : ∀ n, H n = true ↔ f.tables.IsOpaque n
  hidden : ∀ before r after, recs = before ++ r :: after → RecOk (hasQuot before) (hiddenEnv H before) r
  any_value : ∀ before c v after, recs = before ++ Rec.decl (.defn c v) :: after → f.tables.IsOpaque c.name →
    ∀ w, RecOk (hasQuot before) (hiddenEnv H before) (.decl (.defn c w)) →
      FileOkH H false Env.empty (before ++ Rec.decl (.defn c w) :: after) ∧ FileOk false Env.empty (before ++ Rec.decl (.defn c w) :: after)
  lean : LibraryShown H

/-- `Hides` for a file accepted with structure eta: the same, by con-leche's rules and structure eta (`RecOkE`, `FileOkHE`, `FileOkE`). -/
structure HidesEta (f : ExportFile.File) (recs : List Rec) (H : Name → Bool) : Prop where
  names : ∀ n, H n = true ↔ f.tables.IsOpaque n
  hidden : ∀ before r after, recs = before ++ r :: after → RecOkE (hasQuot before) (hiddenEnv H before) r
  any_value : ∀ before c v after, recs = before ++ Rec.decl (.defn c v) :: after → f.tables.IsOpaque c.name →
    ∀ w, RecOkE (hasQuot before) (hiddenEnv H before) (.decl (.defn c w)) →
      FileOkHE H false Env.empty (before ++ Rec.decl (.defn c w) :: after) ∧ FileOkE false Env.empty (before ++ Rec.decl (.defn c w) :: after)
  lean : LibraryShown H

/-- What `verifyBytes_means` says of the file `f` and the declarations `recs`, word for word (`means_is`). -/
def Means (f : ExportFile.File) (recs : List Rec) (N : Nat) : Prop :=
      f.inOrder = true ∧ f.Says recs ∧ (∀ n ∈ kernelNames, n ∈ recs.flatMap Rec.declares → LeansOwn recs n) ∧ (∀ n ∈ recs.flatMap Rec.declares, isNested n = false) ∧
      (N = 3 ∨ N = 4) ∧ ∃ hN : N ≤ 4, @GoodWith (givenNames recs) N ZFSet.{4} (classesUpTo4 N hN) recs ∧
        ∃ M : Name → List Nat → ZFSet.{4}, @ModelOf N ZFSet.{4} (classesUpTo4 N hN) recs M ∧ @ProjectionsAreFields N ZFSet.{4} (classesUpTo4 N hN) recs M ∧
          @FileProjections N ZFSet.{4} (classesUpTo4 N hN) f.tables recs M ∧ @FileLiterals N ZFSet.{4} (classesUpTo4 N hN) f.tables recs M

theorem means_is (bytes : ByteArray) (budget N : Nat) (h : (verifyBytes bytes budget).bound? = some N) :
    ∃ (f : ExportFile.File) (recs : List Rec), f.bytes = bytes ∧ (∀ g : ExportFile.File, g.bytes = bytes → g = f) ∧ Means f recs N := verifyBytes_means bytes budget N h

/-- What `verifyBytes_means_eta` says of them. -/
def MeansEta (f : ExportFile.File) (recs : List Rec) (N : Nat) : Prop :=
      f.inOrder = true ∧ f.Says recs ∧ (∀ n ∈ kernelNames, n ∈ recs.flatMap Rec.declares → LeansOwn recs n) ∧ (∀ n ∈ recs.flatMap Rec.declares, isNested n = false) ∧
      (N = 3 ∨ N = 4) ∧ ∃ hN : N ≤ 4, @Eta.GoodWith (givenNames recs) N ZFSet.{4} (classesUpTo4 N hN) recs ∧
        ∃ M : Name → List Nat → ZFSet.{4}, @Eta.ModelOf N ZFSet.{4} (classesUpTo4 N hN) recs M ∧ @Eta.ProjectionsAreFields N ZFSet.{4} (classesUpTo4 N hN) recs M ∧
          @FileProjections N ZFSet.{4} (classesUpTo4 N hN) f.tables recs M ∧ @FileLiterals N ZFSet.{4} (classesUpTo4 N hN) f.tables recs M

theorem means_eta_is (bytes : ByteArray) (budget N : Nat) (h : (verifyBytes bytes budget).boundEta? = some N) :
    ∃ (f : ExportFile.File) (recs : List Rec), f.bytes = bytes ∧ (∀ g : ExportFile.File, g.bytes = bytes → g = f) ∧ MeansEta f recs N := verifyBytes_means_eta bytes budget N h

/-- **What a yes says of a file with opaque constants, whole.** The bytes are what the exporter writes for `f` and for nothing else, and of ONE list of declarations `recs` that `f` says both hold: what `verifyBytes_means` says (`Means`), and that
the values of the constants that `f` declares opaque were used by nothing after them (`Hides`). -/
theorem verifyBytes_hides (bytes : ByteArray) (budget N : Nat) (h : (verifyBytes bytes budget).bound? = some N) :
    ∃ (f : ExportFile.File) (recs : List Rec), f.bytes = bytes ∧ (∀ g : ExportFile.File, g.bytes = bytes → g = f) ∧ Means f recs N ∧ ∃ H : Name → Bool, Hides f recs H := by
  obtain ⟨r, recs, -, -, h1, ho, h2, h3⟩ := verifyBytes_read h
  obtain ⟨h4, h5⟩ := checkHiding_accepted h3
  refine ⟨r.file, recs.1, h1, fun g hg => ExportFile.File.bytes_injective (hg.trans h1.symm), ⟨ho, recs.2, h2.1.names, h2.1.nested, ?_⟩, fun n => r.hidden.1.contains n, r.hidden.2, ?_, ?_, h2.2⟩
  · obtain ⟨h34, hN, hg⟩ := accepted_yes recs.1 N h4
    obtain ⟨-, hok, A, hlev, hcov⟩ := h4
    obtain ⟨m, hm, hsc, hE, hbelow, hfind⟩ := @fileOk_model N ZFSet.{4} (classesUpTo4 N hN) recs.1 A hok hlev hcov
    exact ⟨h34, hN, hg, _, hm, @projectionsAreFields N ZFSet.{4} (classesUpTo4 N hN) recs.1 m hsc hE hfind,
      @fileProjections N ZFSet.{4} (classesUpTo4 N hN) r.file.tables recs.1 recs.2.decls hok (@GoodWith.blocks _ _ _ (classesUpTo4 N hN) _ hg) m hsc hE hbelow hfind,
      @fileLiterals N ZFSet.{4} (classesUpTo4 N hN) r.file recs.1 h2.1 (@GoodWith.covered _ _ _ (classesUpTo4 N hN) _ hg) m hE⟩
  · intro before x after hr
    rw [hr] at h5
    exact h5.record
  · intro before c v after hr hc w hw
    rw [hr] at h5
    have h6 := h5.other_value ((r.hidden.2 _).2 hc) hw
    exact ⟨h6, h6.fileOk .empty⟩

/-- **The same for a yes with structure eta**: `verifyBytes_means_eta` and the opaque constants. -/
theorem verifyBytes_hides_eta (bytes : ByteArray) (budget N : Nat) (h : (verifyBytes bytes budget).boundEta? = some N) :
    ∃ (f : ExportFile.File) (recs : List Rec), f.bytes = bytes ∧ (∀ g : ExportFile.File, g.bytes = bytes → g = f) ∧ MeansEta f recs N ∧ ∃ H : Name → Bool, HidesEta f recs H := by
  obtain ⟨r, recs, -, -, h1, ho, h2, hN, h5, A, hlev, hcov⟩ := verifyBytes_readHE h
  refine ⟨r.file, recs.1, h1, fun g hg => ExportFile.File.bytes_injective (hg.trans h1.symm), ⟨ho, recs.2, h2.1.names, h2.1.nested, ?_⟩, fun n => r.hidden.1.contains n, r.hidden.2, ?_, ?_, h2.2⟩
  · have h34 : N = 3 ∨ N = 4 := by simpa [verifyBounds] using hN
    have hN4 : N ≤ 4 := by omega
    obtain ⟨hg, M, hm, hp, hf⟩ := @Eta.etaMeaning N ZFSet.{4} (classesUpTo4 N hN4) recs.1 A (Eta.fileOk_of (h5.fileOkE .empty)) hlev hcov
    obtain ⟨h6, h7⟩ := hf r.file recs.2 h2.1
    exact ⟨h34, hN4, hg, M, hm, hp, h6, h7⟩
  · intro before x after hr
    rw [hr] at h5
    exact h5.record
  · intro before c v after hr hc w hw
    rw [hr] at h5
    have h6 := h5.other_value ((r.hidden.2 _).2 hc) hw
    exact ⟨h6, h6.fileOkE .empty⟩

end BoundedFragmentLink

/-- info: 'BoundedFragmentLink.verifyBytes_hides' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BoundedFragmentLink.verifyBytes_hides

/-- info: 'BoundedFragmentLink.verifyBytes_hides_eta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BoundedFragmentLink.verifyBytes_hides_eta
