/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the link package bounded-fragment/link/: negative controls for the census of ✱9 with ✱9·31
(as Star9Controls.lean's for the subject without it), beside their passing twin, by kernel evaluation (`decide +kernel`, never
`native_decide`):

* twin: `levelCensus 3 Star9Full.A ds = true` (`star9Full_census`);
* at `N = 2` the census is `false`, so 3 is the least bound and `ZFSet.{3}` the instance;
* with one needed pair removed (`("Nat", [])`) the census is `false`; exactly one pair was removed;
* the counts the texts give: 657 constants, 785 admitted pairs; and the lemma `PM.F9.Star9_31Printed.tautF_thm` and ✱9·31
  itself are theorem records of the list, so their proofs are among what is checked.
-/
import BoundedFragmentLink.Star9FullCensus

set_option maxHeartbeats 0

namespace BoundedFragmentLinkTests.Star9FullControls

open BoundedFragmentLink

/-- The fragment declarations of ✱9 with ✱9·31. -/
abbrev ds : List Fragment.Decl := Star9Full.decls.flatMap fun d => ProvedCore.toDecls d .accepted

/-- The twin: the census at 3 with the full admissible set passes (`star9Full_census`). -/
theorem twin : BoundedFragment.levelCensus 3 Star9Full.A ds = true := star9Full_census

/-- Control: at 2 the same census fails. -/
theorem at2 : BoundedFragment.levelCensus 2 Star9Full.A ds = false := by
  decide +kernel

/-- `Star9Full.A` with the pair `("Nat", [])` removed (equality decided, no `BEq`). -/
abbrev AnoNat : List (String × List Nat) :=
  Star9Full.A.filter fun p => !decide (p = (("Nat", []) : String × List Nat))

/-- Exactly one pair was removed. -/
theorem AnoNat_length : AnoNat.length + 1 = Star9Full.A.length := by
  decide +kernel

/-- Control: with `("Nat", [])` removed (one change from the twin) the census fails. -/
theorem natPair_removed : BoundedFragment.levelCensus 3 AnoNat ds = false := by
  decide +kernel

/-- The number of constants the subject's fragment declarations store. -/
theorem stores_length : (Fragment.storesAll ds).length = 657 := by
  decide +kernel

/-- The number of admitted (constant, valuation) pairs. -/
theorem A_length : Star9Full.A.length = 785 := by
  decide +kernel

/-- Exactly two theorem records of the list have one of these two names. That each of the names is stored is
`star9Full_stores_9_31`; so the proofs of the lemma and of ✱9·31 are among what is checked. -/
theorem theorem_records : (Star9Full.decls.filter fun d => match d with
    | .thm c _ => c.name == "PM.F9.f9_31_printed" || c.name == "PM.F9.Star9_31Printed.tautF_thm"
    | _ => false).length = 2 := by
  decide +kernel

end BoundedFragmentLinkTests.Star9FullControls
