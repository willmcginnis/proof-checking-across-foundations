/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
New in link 0.4.0: ✱9 without ✱9·31, its facts proved by kernel
evaluation (no Mathlib here).
-/
import BoundedFragmentLink.Star9.Decls
import BoundedFragmentLink.Star9.A
import BoundedFragmentLink.BlockAnns
import BoundedFragmentLink.NoProofOfFalseConstant
import ProvedCore.Check
import BoundedFragment.Census

/-!
# ✱9 without ✱9·31: census, coverage and consumed annotations

The subject is `star9-27.string-as-nat.ndjson`: the closure of 27 of ✱9's
28 roots (all but `PM.F9.f9_31_printed`, whose closure reaches `PM.F9.Star9_31Printed.tautF_thm`, a
declaration the core did not finish at the budgets tried), with `String` swapped for `Nat` by the slicer
1.2.0; 237 records, 361 declarations. That is 27 of ✱9's 28 propositions, each for every reading; ✱9·31 is
not in it in any form, under no reading (`Star9End.lean`). `Star9.decls` is that file read by `subject-gen`
(`Star9/Decls.lean`, generated); `Star9.A` its admissible (constant, valuation) pairs (`Star9/A.lean`,
generated from `censusClosure`). Each fact below is closed by kernel evaluation (`decide +kernel`, never
`native_decide`), or follows from one:

* `star9_census`: the level census at `N = 3` passes (at `N = 2` it fails,
  `BoundedFragmentLinkTests/Star9Controls.lean`);
* `star9_covers`, `star9_every_constant_admitted`: every stored constant has an admitted valuation of its
  parameter count; `star9_closed_admitted`: every stored constant with no level parameter is admitted at
  `[]`;
* `star9_blocks_annotations` (information): for each of the subject's inductive blocks, in file order, the
  annotation names proved-core's recursor comparison consumes from it (`ProvedCore.annConsumedRec`).

-/

namespace BoundedFragmentLink

set_option maxHeartbeats 0 in
/-- **The census of ✱9 without ✱9·31 at `N = 3`**, by kernel evaluation. -/
theorem star9_census : BoundedFragment.levelCensus 3 Star9.A
    (Star9.decls.flatMap fun d => ProvedCore.toDecls d .accepted) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- **Coverage of ✱9 without ✱9·31**, by kernel evaluation: every stored constant has an entry of
its parameter count in `Star9.A`. -/
theorem star9_covers : BoundedFragment.censusCovers Star9.A
    (Star9.decls.flatMap fun d => ProvedCore.toDecls d .accepted) = true := by
  decide +kernel

/-- **No clause of `star9_model` is vacuous for lack of an admissible valuation**: every constant ✱9
without ✱9·31 stores has a valuation of its parameter count in `Star9.A`. -/
theorem star9_every_constant_admitted :
    ∀ c ci, Fragment.constantsOf
        (Star9.decls.flatMap fun d => ProvedCore.toDecls d .accepted) c ci →
      ∃ vs : List Nat, vs.length = ci.lparams.length ∧ (c, vs) ∈ Star9.A := by
  intro c ci hc
  obtain ⟨d, hd, hm⟩ := hc
  exact BoundedFragment.censusCovers_sound star9_covers d hd (c, ci) hm

/-- Every stored constant of ✱9 without ✱9·31 with no level parameter is admitted at `[]`. -/
theorem star9_closed_admitted :
    ∀ c ci, Fragment.constantsOf
        (Star9.decls.flatMap fun d => ProvedCore.toDecls d .accepted) c ci →
      ci.lparams = [] → (c, ([] : List Nat)) ∈ Star9.A := by
  intro c ci hc hps
  obtain ⟨vs, hlen, hmem⟩ := star9_every_constant_admitted c ci hc
  have hv : vs = [] := List.eq_nil_of_length_eq_zero (by simp [hlen, hps])
  subst hv
  exact hmem

set_option maxHeartbeats 0 in
/-- **The annotation names consumed from each block of ✱9 without ✱9·31** (information), by kernel
evaluation: all 32 blocks' specifications read, and the list gives, in file order, each block's name and
`ProvedCore.annConsumedRec` of its specification. Every block of this subject is listed (`mem_blockAnns`).
No block consumes an annotation, so on every block of this subject `BlockMatches` is 0.4.1's
`BlockMatchesExact` (`annConsumedRec_nil_of_blockAnns`, `ProvedCore.BlockMatches_iff_exact`). -/
theorem star9_blocks_annotations : blockAnns Star9.decls =
    ([("PUnit", []), ("List", []), ("Nat", []), ("PProd", []), ("OfNat", []), ("And", []), ("Eq", []),
      ("False", []), ("Decidable", []), ("Bool", []), ("HEq", []), ("True", []), ("PULift", []),
      ("PM.F", []), ("PM.Thm", []), ("PM.Ty", []), ("PM.F9.EF", []), ("PM.QF", []), ("PM.Style", []),
      ("PM.Sys", []), ("PM.F9.Rule", []), ("PM.F9.PF", []), ("PM.F9.Defs", []), ("PM.F9.Reading", []),
      ("PM.F9.Merge", []), ("PM.F9.Sep", []), ("PM.F9.ExchStep", []), ("PM.F9.SwitchStep", []),
      ("PM.F9.PE", []), ("PM.F9.Prenex", []), ("PM.F9.Thm9", []), ("PM.F9.AllInst", [])] :
      List (Fragment.Name × List Fragment.Name)) := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- **The environment of ✱9 without ✱9·31 stores its own `False`** (0.4.2), by kernel evaluation: the
environment its accepted declarations end in finds `False : Prop` and `False.rec` at the types
`FalseStored` names. -/
theorem star9_False_stored : FalseStored (Fragment.applyAll
    (Star9.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) := by
  decide +kernel

/-- `Star9.A` admits `False` at `[]` and `False.rec` at `[0]` (0.4.2). -/
theorem star9_False_admitted :
    ("False", ([] : List Nat)) ∈ Star9.A ∧ ("False.rec", [0]) ∈ Star9.A := by
  decide +kernel

end BoundedFragmentLink
