/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptanceLink.PStar54.Accepted
import KernelAcceptanceLink.PStar2Good
import KernelAcceptanceLink.PStar54.Levels

/-!
# The chapter ✱54 of the Principia formalization, in full, with no program under the check

As `PStar2Good.lean`, for the file of ✱54 with all it uses (release 11.0.0, commit 8d0f35b): 1,236 records, no axiom and no quotient constant among them. The bound is 4, the smallest
that proved-core's search finds for this file (`PStar54/Levels.lean`), so the model is in `ZFSet.{4}`, the set theory `proved-core verify` speaks of at every bound.
✱54 is the chapter on cardinal couples; its ✱54·43 is the proposition from which, "when arithmetical addition has been defined", 1 + 1 = 2 will follow.
Each of the 32 propositions is stated under the formalization's hypothesis `PM.Reducibility`; a model is not a derivation in the book's calculus.
-/

namespace KernelAcceptanceLink

open BoundedFragmentLink ProvedCore

universe w

/-- **✱54 with all it uses: what a yes says of the file, with no hypothesis.** -/
theorem pstar54_good (V : Type w) [BoundedChain.IndLibB 4 V] : GoodWith [] 4 V (PStar54.decls.map Rec.decl) :=
  givenNames_decls PStar54.decls ▸ goodWith_of_fileOk 4 V _ KernelAcceptance.OutPStar54.A pstar54_fileOk
    (KernelAcceptance.Levels.census KernelAcceptance.OutPStar54.trie pstar54_levels).1 (KernelAcceptance.Levels.census KernelAcceptance.OutPStar54.trie pstar54_levels).2

/-- The same with the model in Mathlib's `ZFSet.{4}`: nothing is left to assume. -/
theorem pstar54_good_zf : GoodWith [] 4 ZFSet.{4} (PStar54.decls.map Rec.decl) := pstar54_good ZFSet.{4}

/-- The same in the form for a file of declarations alone. -/
theorem pstar54_good_decls : Good 4 ZFSet.{4} PStar54.decls := (goodWith_nil_iff 4 ZFSet.{4} PStar54.decls).1 pstar54_good_zf

/-- The names of the propositions of ✱54 that the formalization proves (`subjects/principia-11.0.0-8d0f35b/star54.roots`): ✱54·43 is `PM.q54_43`, and so on. -/
def pstar54Names : List String := [
  "PM.q54_1", "PM.q54_101", "PM.q54_102", "PM.q54_21", "PM.q54_22", "PM.q54_25", "PM.q54_26", "PM.q54_27", "PM.q54_271", "PM.q54_3", "PM.q54_4",
  "PM.q54_41", "PM.q54_411", "PM.q54_42", "PM.q54_43", "PM.q54_44", "PM.q54_441", "PM.q54_442", "PM.q54_443", "PM.q54_45", "PM.q54_451", "PM.q54_452",
  "PM.q54_46", "PM.q54_5", "PM.q54_51", "PM.q54_52", "PM.q54_53", "PM.q54_531", "PM.q54_54", "PM.q54_55", "PM.q54_56", "PM.q54_6"]

set_option maxHeartbeats 0 in
/-- **All 32 propositions are theorems of the file**, by kernel evaluation. -/
theorem pstar54_propositions : pstar54Names.length = 32 ∧ ∀ n ∈ pstar54Names, n ∈ fileTheorems PStar54.decls := by
  decide +kernel

end KernelAcceptanceLink
