/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
Negative controls for the first subject's census, beside their passing twin,
as compiling theorems by kernel evaluation (`decide +kernel`, never `native_decide`):

* twin: `levelCensus 3 FirstSubject.A ds = true` (the census `firstSubject_model` uses);
* (2) at `N = 2` the census is `false` (a sort at level 2 is reached, and `2 < 2` fails);
* (3) with one needed pair removed (`("Nat", [])`: `Nat` occurs at `[]` in the stored syntax of
  admitted constants such as `Nat.rec`) the census is `false` (closure), one change from the twin.
  That the pair was in `FirstSubject.A`, exactly once, is checked too, so the removal is a real change.
-/
import BoundedFragmentLink.EndToEnd

set_option maxHeartbeats 0

namespace BoundedFragmentLinkTests.EndToEndControls

open BoundedFragmentLink

/-- The first subject's fragment declarations (each declaration accepted). -/
abbrev ds : List Fragment.Decl := FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted

/-- The twin: the census at 3 with the full admissible set passes (re-evaluated here). -/
theorem twin : BoundedFragment.levelCensus 3 FirstSubject.A ds = true := by
  decide +kernel

/-- Control (2): at 2 the same census fails. -/
theorem at2 : BoundedFragment.levelCensus 2 FirstSubject.A ds = false := by
  decide +kernel

/-- `FirstSubject.A` with the pair `("Nat", [])` removed (equality decided, no `BEq`). -/
abbrev AnoNat : List (String × List Nat) :=
  FirstSubject.A.filter fun p => !decide (p = (("Nat", []) : String × List Nat))

/-- Exactly one pair was removed (so the removal is a real change, and only one). -/
theorem AnoNat_length : AnoNat.length + 1 = FirstSubject.A.length := by
  decide +kernel

/-- Control (3): with `("Nat", [])` removed (one change from the twin) the census fails. -/
theorem natPair_removed : BoundedFragment.levelCensus 3 AnoNat ds = false := by
  decide +kernel

/-- The twin is the very census `firstSubject_model` uses. -/
example : BoundedFragment.levelCensus 3 FirstSubject.A ds = true := firstSubject_census

end BoundedFragmentLinkTests.EndToEndControls
