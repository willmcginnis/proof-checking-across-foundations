/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
New in link 0.4.0. The census of the small file with reflexive fields (`QF.decls`,
`BoundedFragmentLink/QFCensus.lean`) at the bounds around the one its theorems use, as compiling theorems by
kernel evaluation (`decide +kernel`, never `native_decide`):

* twin: `levelCensus 3 QF.A ds = true` (the census `qf_model` uses: `qf_census`; 3 because bounded-chain's
  hypothesis-free instances are at 3 and 4);
* at `N = 2` it passes too, and at `N = 1` it fails (a `Type` is written in the stored syntax, as in
  `PM.Ty : Type`, and `1 < 1` fails), so the least bound is 2 and the census is not vacuous on this subject;
* with one needed pair removed (`("PM.Ty", [])`: `PM.Ty` occurs at `[]` in the stored syntax of admitted
  constants such as `PM.QF` and `PM.QF.all`) the census at 3 is `false` (closure), one change from the twin;
  that the pair was in `QF.A` exactly once is checked too.
-/
import BoundedFragmentLink.QFCensus

set_option maxHeartbeats 0

namespace BoundedFragmentLinkTests.QFControls

open BoundedFragmentLink

/-- `QF`'s fragment declarations (each declaration accepted). -/
abbrev ds : List Fragment.Decl := QF.decls.flatMap fun d => ProvedCore.toDecls d .accepted

/-- The twin: the census at 3 with the full admissible set passes (`qf_census`). -/
theorem twin : BoundedFragment.levelCensus 3 QF.A ds = true := qf_census

/-- At 2 the census still passes (the least bound). -/
theorem at2 : BoundedFragment.levelCensus 2 QF.A ds = true := by
  decide +kernel

/-- Control: at 1 the census fails. -/
theorem at1 : BoundedFragment.levelCensus 1 QF.A ds = false := by
  decide +kernel

/-- `QF.A` with the pair `("PM.Ty", [])` removed (equality decided, no `BEq`). -/
abbrev AnoTy : List (String × List Nat) :=
  QF.A.filter fun p => !decide (p = (("PM.Ty", []) : String × List Nat))

/-- Exactly one pair was removed (so the removal is a real change, and only one). -/
theorem AnoTy_length : AnoTy.length + 1 = QF.A.length := by
  decide +kernel

/-- Control: with `("PM.Ty", [])` removed (one change from the twin) the census fails. -/
theorem tyPair_removed : BoundedFragment.levelCensus 3 AnoTy ds = false := by
  decide +kernel

/-- The number of constants the subject's fragment declarations store (0.4.2; the README's figure). -/
theorem stores_length : (Fragment.storesAll ds).length = 21 := by
  decide +kernel

/-- The number of admitted (constant, valuation) pairs (0.4.2; the README's figure). -/
theorem A_length : QF.A.length = 21 := by
  decide +kernel

/-- The block is stored, and its reflexive field is read as one (0.4.2): of the specification of `PM.QF`, the
fields of `PM.QF.all`, innermost first, each with the length of its telescope when it is a field into the block.
The last field, `V t → PM.QF V`, is one with one binder; the field `t : PM.Ty` is ordinary. A block that did not
read (`toDecls` gives nothing for it) would make this list empty. -/
theorem all_reflexive : (ds.filterMap fun d => match d with
    | .ind S => (S.ctors.find? fun c => decide (c.name = "PM.QF.all")).map fun c => c.fields.map fun f =>
        match f with
        | .reflexive tele _ => some tele.length
        | _ => none
    | _ => none) = [[some 1, none]] := by
  decide +kernel

end BoundedFragmentLinkTests.QFControls
