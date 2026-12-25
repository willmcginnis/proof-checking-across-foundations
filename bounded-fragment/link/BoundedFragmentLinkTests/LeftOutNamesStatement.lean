/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the link package bounded-fragment/link/. The statement; it is proved in another file.
-/
import BoundedFragmentLinkTests.LeftOutFiles

/-!
# What a yes about bytes says is false without the clause about Lean's own constants

`verifyBytes_found` gives, for a yes: the bytes are those of a file `f`, in order; `f` says the declarations; **`KernelNamesOk f recs`**; and the check of the declarations says yes. `verifyBytes_means` concludes from these. Here
`KernelNamesOk` is left out, once whole and once in its first clause alone, and what `verifyBytes_means` concludes is false:

* `WithoutNumbers`: for `numbersFile`, whose zero and successor are its own, `FileLiterals` fails in every model. And this is no matter of words: in every model of the file its numbers 0 and 1 have one value (`zero_eq_one`), where Lean's kernel takes them
  for different ones; the file proves `∀ P, P 0 → P 1`.
* `WithoutNames`: `namesFile` has no number, so all of `KernelNamesOk` but the clause `names` holds of it, and its `Nat.add` is not Lean's. That rests on `NoTilde`,
  a fact about the two texts of Lean's library which is run and not proved; so it is a hypothesis here, in sight.

Each is about one file, written out in LeftOutFiles.lean; `without_numbers` and `without_names`, proved below, say the same as the older ones in Bytes.lean do: `¬ ∀ bytes f recs …`.
-/

namespace BoundedFragmentLinkTests.LeftOut

open Fragment ProvedCore ProvedCore.ExportFile BoundedFragmentLink

/-- The set theory of `verifyBytes_yes` at the bound 3. -/
noncomputable abbrev at3 : BoundedChain.IndLibB 3 ZFSet.{4} := classesUpTo4 3 (by omega)

/-- `KernelNamesOk` without its clause `names`. -/
structure AllButNames (f : File) (recs : List Rec) : Prop where
  nested : ∀ n ∈ recs.flatMap Rec.declares, isNested n = false
  number : ∀ i n : Nat, f.tables.terms[i]? = some (.natVal n) → n < numberMax ∧ LeansOwn recs "Nat" ∧ NatTypes (envOf recs)
  string : ∀ (i : Nat) (s : String), f.tables.terms[i]? = some (.strVal s) →
    s.toList.length ≤ stringMax ∧ LeansOwn recs "Nat" ∧ NatTypes (envOf recs) ∧ (∀ n ∈ stringNames, LeansOwn recs n) ∧ StringTypes (envOf recs)
  big : ∀ (i : Nat) (t : TermRec), f.tables.terms[i]? = some t → t.big = true → LeansArithmetic (envOf recs)

/-- With the clause `names` it is `KernelNamesOk`. -/
theorem allButNames_iff (f : File) (recs : List Rec) : KernelNamesOk f recs ↔ (∀ n ∈ kernelNames, n ∈ recs.flatMap Rec.declares → LeansOwn recs n) ∧ AllButNames f recs :=
  ⟨fun h => ⟨h.names, h.nested, h.number, h.string, h.big⟩, fun ⟨h, h'⟩ => ⟨h, h'.nested, h'.number, h'.string, h'.big⟩⟩

/-- **`numbersFile`: everything a yes asks but `KernelNamesOk`, and its numbers are not what Lean's kernel takes them for.** -/
structure WithoutNumbers : Prop where
  inOrder : numbersFile.inOrder = true
  reads : numbersFile.Says numbersRecs
  accepted : Accepted numbersRecs
  not_literals : ∀ M, @ModelOf 3 ZFSet.{4} at3 numbersRecs M → ¬ @FileLiterals 3 ZFSet.{4} at3 numbersFile.tables numbersRecs M
  zero_eq_one : ∀ M, @ModelOf 3 ZFSet.{4} at3 numbersRecs M → ∀ φ ρ,
    @BoundedFragment.interp _ (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{4} (I := at3)).toSetLib M φ ρ (natLitTerm 0) =
      @BoundedFragment.interp _ (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{4} (I := at3)).toSetLib M φ ρ (natLitTerm 1)

/-- **`namesFile`: everything a yes asks but that the constants Lean's kernel computes with are Lean's own, and its `Nat.add` is not.** -/
structure WithoutNames : Prop where
  inOrder : namesFile.inOrder = true
  reads : namesFile.Says namesRecs
  accepted : Accepted namesRecs
  rest : AllButNames namesFile namesRecs
  not_own : ¬ LeansOwn namesRecs "Nat.add"

/-- **Without the clause about Lean's own constants, what a yes says is false**: for numbers, and for the names alone. -/
def LeftOutNamesStatement : Prop := WithoutNumbers ∧ (NoTilde → WithoutNames)

/-- In the words of Bytes.lean: without `KernelNamesOk`, the last line of `verifyBytes_means` is false. -/
theorem without_numbers (h : LeftOutNamesStatement) :
    ¬ ∀ (bytes : ByteArray) (f : File) (recs : List Rec), f.bytes = bytes → f.inOrder = true → f.Says recs → Accepted recs →
      ∃ M, @ModelOf 3 ZFSet.{4} at3 recs M ∧ @FileLiterals 3 ZFSet.{4} at3 f.tables recs M := fun H =>
  let ⟨M, h1, h2⟩ := H _ numbersFile numbersRecs rfl h.1.inOrder h.1.reads h.1.accepted
  h.1.not_literals M h1 h2

/-- Without the clause `names` alone, the clause about `kernelNames` is false. -/
theorem without_names (h : LeftOutNamesStatement) (ht : NoTilde) :
    ¬ ∀ (bytes : ByteArray) (f : File) (recs : List Rec), f.bytes = bytes → f.inOrder = true → f.Says recs → AllButNames f recs → Accepted recs →
      ∀ n ∈ kernelNames, n ∈ recs.flatMap Rec.declares → LeansOwn recs n := fun H =>
  (h.2 ht).not_own (H _ namesFile namesRecs rfl (h.2 ht).inOrder (h.2 ht).reads (h.2 ht).rest (h.2 ht).accepted "Nat.add" (by simp [kernelNames]) (by simp [namesRecs, Rec.declares]))

end BoundedFragmentLinkTests.LeftOut
