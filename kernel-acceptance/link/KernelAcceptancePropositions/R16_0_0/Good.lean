/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link. Written by a program of this project (not published): do not edit.
-/
import KernelAcceptancePropositions.R16_0_0.Accepted
import KernelAcceptancePropositions.R16_0_0.Levels
import KernelAcceptancePropositions.R16_0_0.Names
import KernelAcceptancePropositions.Distinct
import KernelAcceptanceLink.PStar2Good

/-!
# The numbered propositions of the Principia formalization, release 16.0.0, in one file, with no program under the check

`File.decls` is one file: the 3,090 numbered propositions of volume I that the release proves (commit b5cada2), and every record of its export that they use: 6,646
records, 5,757 of them theorems. No axiom and no quotient constant is among them; the list `[]` says so.

**What kind of statements these are.** Each says that a formula is derivable in a calculus that the formalization defines as an inductive type: `PM.Thm` (✱2 to ✱5) or `PM.QThm`, for every system `S`. Many have premises before that:
`PM.Reducibility S`, and others. They are counted in subjects/principia-16.0.0-b5cada2/premises.txt. The premises stand in the statements; whether they are the book's is
the formalization's matter (its file FIDELITY.md).

`propositions_good`: all of `GoodWith []` at the bound 4, in every set theory `V` with bounded-chain's classes up to 4, for that file. It is what `everyFileWith` (bounded-fragment/link, GoodWith.lean) gives for a list of records that the check
says yes to; here it has no hypothesis: that the file is accepted is itself proved, record by record, by derivations that Lean's kernel checks (`Part001` to `Part077`), and the level check is evaluated by Lean's kernel
(`Levels01` to `Levels13`). (A yes of today's `proved-core verify` says more, since it is about the bytes of a file: `verifyBytes_means`. None of that is here.) `propositions_good_zf`: the same with the model in
Mathlib's `ZFSet.{4}`, where nothing is assumed about `V`: what `verifyWith_yes` gives, with the bound named.

`propositions_are_theorems`: the 3,091 names of these propositions are different, and each is the name of a theorem of the file.

**Limits**, as for the two chapters (`KernelAcceptanceLink/PStar54Good.lean`). The theorems speak of the list `File.decls` of declarations in Lean: that the list is what the export's bytes say, and the
export the formalization's, is checked outside Lean. The propositions are named only: what they mean, or that a statement is the book's, is not spoken of. The model is one of the declarations, not of the formulas of the
calculus. The bound is 4: level values that reach a sort from 4 up are not spoken of. Lean's own universes supply the model's.
-/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace KernelAcceptancePropositions.R16_0_0

open BoundedFragmentLink ProvedCore KernelAcceptanceLink

universe w

/-- **The file is accepted, record after record**: by `Part001` and the others, each record's derivation checked by Lean's kernel. -/
theorem propositions_fileOk : FileOk false Fragment.Env.empty (File.decls.map Rec.decl) := File.recs_eq ▸ File.fileOk0

/-- **The file's universe levels stay below 4**, and every constant is listed at level values 0. -/
theorem propositions_levels : KernelAcceptance.Levels 4 File.T (File.decls.map Rec.decl) := File.recs_eq ▸ File.levels

/-- **The file: what a yes says of it, with no hypothesis.** -/
theorem propositions_good (V : Type w) [BoundedChain.IndLibB 4 V] : GoodWith [] 4 V (File.decls.map Rec.decl) :=
  givenNames_decls File.decls ▸ goodWith_of_fileOk 4 V _ File.A propositions_fileOk
    (KernelAcceptance.Levels.census File.trie propositions_levels).1 (KernelAcceptance.Levels.census File.trie propositions_levels).2

/-- The same with the model in Mathlib's `ZFSet.{4}`: nothing is left to assume. -/
theorem propositions_good_zf : GoodWith [] 4 ZFSet.{4} (File.decls.map Rec.decl) := propositions_good ZFSet.{4}

/-- The same in the form for a file of declarations alone. -/
theorem propositions_good_decls : Good 4 ZFSet.{4} File.decls := (goodWith_nil_iff 4 ZFSet.{4} File.decls).1 propositions_good_zf

/-- The names stand among the names of the file's theorems, in the same order, by kernel evaluation. -/
theorem propositions_in_order : propositionNames.isSublist (fileTheorems File.decls) = true := by
  decide +kernel

#characters_of propositionNames into propositionChars

/-- No name twice, by kernel evaluation (`Distinct.lean`). -/
theorem propositions_distinct : propositionNames.Nodup :=
  names_nodup 61 131 2305843009213693951 _ _ propositionChars_eq (by decide +kernel)

/-- **3,091 names, no two the same, and each is the name of a theorem of the file.** -/
theorem propositions_are_theorems :
    propositionNames.length = 3091 ∧ propositionNames.Nodup ∧ ∀ n ∈ propositionNames, n ∈ fileTheorems File.decls :=
  ⟨by decide +kernel, propositions_distinct, fun _ h => (List.isSublist_iff_sublist.1 propositions_in_order).subset h⟩

end KernelAcceptancePropositions.R16_0_0
