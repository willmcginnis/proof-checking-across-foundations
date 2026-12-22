/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
New in link 0.3.0. Negative controls for the String-kept subject's census
(as EndToEndControls.lean's for the first subject), beside their passing twin, as compiling theorems by
kernel evaluation (`decide +kernel`, never `native_decide`):

* twin: `levelCensus 3 StringKept.A ds = true` (the census `stringKept_model` uses: `stringKept_census`);
* at `N = 2` the census is `false` (a sort at level 2 is reached at the admitted valuations, and `2 < 2`
  fails), so 3 is the least bound and `ZFSet.{3}` the instance;
* with one needed pair removed (`("Nat", [])`: `Nat` occurs at `[]` in the stored syntax of admitted
  constants such as `Nat.rec`) the census is `false` (closure), one change from the twin; that the pair was
  in `StringKept.A` exactly once is checked too, so the removal is a real change.
-/
import BoundedFragmentLink.StringKeptCensus

set_option maxHeartbeats 0

namespace BoundedFragmentLinkTests.StringKeptControls

open BoundedFragmentLink

/-- The String-kept subject's fragment declarations (each declaration accepted). -/
abbrev ds : List Fragment.Decl := StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted

/-- The twin: the census at 3 with the full admissible set passes (`stringKept_census`). -/
theorem twin : BoundedFragment.levelCensus 3 StringKept.A ds = true := stringKept_census

/-- Control: at 2 the same census fails. -/
theorem at2 : BoundedFragment.levelCensus 2 StringKept.A ds = false := by
  decide +kernel

/-- `StringKept.A` with the pair `("Nat", [])` removed (equality decided, no `BEq`). -/
abbrev AnoNat : List (String × List Nat) :=
  StringKept.A.filter fun p => !decide (p = (("Nat", []) : String × List Nat))

/-- Exactly one pair was removed (so the removal is a real change, and only one). -/
theorem AnoNat_length : AnoNat.length + 1 = StringKept.A.length := by
  decide +kernel

/-- Control: with `("Nat", [])` removed (one change from the twin) the census fails. -/
theorem natPair_removed : BoundedFragment.levelCensus 3 AnoNat ds = false := by
  decide +kernel

/-- The number of constants the subject's fragment declarations store (0.4.2; the README's figure). -/
theorem stores_length : (Fragment.storesAll ds).length = 726 := by
  decide +kernel

/-- The number of admitted (constant, valuation) pairs (0.4.2; the README's figure). -/
theorem A_length : StringKept.A.length = 805 := by
  decide +kernel

end BoundedFragmentLinkTests.StringKeptControls
