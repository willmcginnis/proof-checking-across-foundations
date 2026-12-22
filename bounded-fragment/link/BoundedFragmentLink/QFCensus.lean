/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
New in link 0.4.0: the facts of the small file with reflexive fields (`QF`), proved by kernel
evaluation (no Mathlib here).
-/
import BoundedFragmentLink.QF.Decls
import BoundedFragmentLink.QF.A
import ProvedCore.Check
import BoundedFragment.Census

/-!
# `QF`, a small file with reflexive fields: census and coverage

Reflexive fields are tested on the bounded side **by building**: an end theorem
over a subject with a reflexive block, generated, census-checked and proved here. The subject is a
small file of this project, `d-qf.ndjson` (the
Principia formalization's `PM.QF`, whose constructor `PM.QF.all : (V : PM.Ty → Type) → (t : PM.Ty) →
(V t → PM.QF V) → PM.QF V` has a field that is a function into `PM.QF`: a reflexive field), 4 records, 21
declarations (the blocks `List`, `Nat`, `PM.Ty`, `PM.QF`; no definition or theorem).
`QF.decls` is that file read by `subject-gen` (`QF/Decls.lean`, generated); `QF.A` its admissible
(constant, valuation) pairs (`QF/A.lean`, generated from `censusClosure`). Each fact below is closed by
kernel evaluation (`decide +kernel`, never `native_decide`), or follows from one:

* `qf_census`: the level census at `N = 3` passes (the bound of bounded-chain's instance
  `IndLibB 3 ZFSet.{3}`; the least bound at which it passes is in
  `BoundedFragmentLinkTests/QFControls.lean`);
* `qf_covers`, `qf_every_constant_admitted`: every stored constant has an admitted valuation of its
  parameter count.
-/

namespace BoundedFragmentLink

set_option maxHeartbeats 0 in
/-- **The census of `QF` at `N = 3`**, by kernel evaluation. -/
theorem qf_census : BoundedFragment.levelCensus 3 QF.A
    (QF.decls.flatMap fun d => ProvedCore.toDecls d .accepted) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- **Coverage of `QF`**, by kernel evaluation: every stored constant has an entry of
its parameter count in `QF.A`. -/
theorem qf_covers : BoundedFragment.censusCovers QF.A
    (QF.decls.flatMap fun d => ProvedCore.toDecls d .accepted) = true := by
  decide +kernel

/-- **No clause of `qf_model` is vacuous for lack of an admissible valuation**: every constant
`QF` stores has a valuation of its parameter count in `QF.A`. -/
theorem qf_every_constant_admitted :
    ∀ c ci, Fragment.constantsOf
        (QF.decls.flatMap fun d => ProvedCore.toDecls d .accepted) c ci →
      ∃ vs : List Nat, vs.length = ci.lparams.length ∧ (c, vs) ∈ QF.A := by
  intro c ci hc
  obtain ⟨d, hd, hm⟩ := hc
  exact BoundedFragment.censusCovers_sound qf_covers d hd (c, ci) hm

end BoundedFragmentLink
