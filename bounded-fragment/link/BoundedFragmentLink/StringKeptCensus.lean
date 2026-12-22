/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
New in link 0.3.0: the String-kept subject's facts proved by kernel
evaluation (no Mathlib here).
-/
import BoundedFragmentLink.StringKept.Decls
import BoundedFragmentLink.StringKept.A
import BoundedFragmentLink.BlockAnns
import BoundedFragmentLink.NoProofOfFalseConstant
import ProvedCore.Check
import BoundedFragment.Census

/-!
# The first subject with String kept: census, coverage and consumed annotations

`StringKept.decls` is the String-kept export read by `subject-gen` (`StringKept/Decls.lean`, generated);
`StringKept.A` its admissible (constant, valuation) pairs (`StringKept/A.lean`, generated from
`censusClosure`). Each fact below is closed by kernel evaluation (`decide +kernel`, never
`native_decide`), or follows from one:

* `stringKept_census`: the level census at `N = 3` passes (the highest sort level reached at the
  admitted valuations is 2: at `N = 2` it fails, `BoundedFragmentLinkTests/StringKeptControls.lean`);
* `stringKept_covers`, `stringKept_every_constant_admitted`: every stored constant has an admitted
  valuation of its parameter count; `stringKept_closed_admitted`: every stored constant with no level
  parameter is admitted at `[]`;
* `stringKept_blocks_annotations` (information): for each of the subject's inductive blocks, in file
  order, the annotation names proved-core 0.5.0's recursor comparison consumes from it
  (`ProvedCore.annConsumedRec`). On a block with an empty list `BlockMatches` is 0.4.1's
  `BlockMatchesExact` (`ProvedCore.BlockMatches_iff_exact`); on the others it compares the recursor up to
  those consumed annotations.
-/

namespace BoundedFragmentLink

set_option maxHeartbeats 0 in
/-- **The census of the String-kept subject at `N = 3`**, by kernel evaluation. -/
theorem stringKept_census : BoundedFragment.levelCensus 3 StringKept.A
    (StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- **Coverage of the String-kept subject**, by kernel evaluation: every stored constant has an entry of
its parameter count in `StringKept.A`. -/
theorem stringKept_covers : BoundedFragment.censusCovers StringKept.A
    (StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted) = true := by
  decide +kernel

/-- **No clause of `stringKept_model` is vacuous for lack of an admissible valuation**: every constant
the String-kept subject stores has a valuation of its parameter count in `StringKept.A`. -/
theorem stringKept_every_constant_admitted :
    ∀ c ci, Fragment.constantsOf
        (StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted) c ci →
      ∃ vs : List Nat, vs.length = ci.lparams.length ∧ (c, vs) ∈ StringKept.A := by
  intro c ci hc
  obtain ⟨d, hd, hm⟩ := hc
  exact BoundedFragment.censusCovers_sound stringKept_covers d hd (c, ci) hm

/-- Every stored constant of the String-kept subject with no level parameter is admitted at `[]`. -/
theorem stringKept_closed_admitted :
    ∀ c ci, Fragment.constantsOf
        (StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted) c ci →
      ci.lparams = [] → (c, ([] : List Nat)) ∈ StringKept.A := by
  intro c ci hc hps
  obtain ⟨vs, hlen, hmem⟩ := stringKept_every_constant_admitted c ci hc
  have hv : vs = [] := List.eq_nil_of_length_eq_zero (by simp [hlen, hps])
  subst hv
  exact hmem

set_option maxHeartbeats 0 in
/-- **The annotation names consumed from each block of the String-kept subject** (information),
by kernel evaluation: all 41 blocks' specifications read, and the list gives, in file order, each
block's name and `ProvedCore.annConsumedRec` of its specification (the names consumed from the generated
recursor's type, then from each rule's right-hand side). Every block of this subject is listed
(`mem_blockAnns`). Six blocks consume an annotation: `HPow`, `HAdd`, `HMod`, `HSub`, `HMul` and `HDiv`,
each `outParam` twice (the third parameter's domain `outParam (Type w)`, once in the recursor's type and
once in its one rule); on them `BlockMatches` compares the recursor up to that `outParam`. The other 35
consume nothing, so on them `BlockMatches` is 0.4.1's `BlockMatchesExact`
(`ProvedCore.BlockMatches_iff_exact`). -/
theorem stringKept_blocks_annotations : blockAnns StringKept.decls =
    ([("List", []), ("Array", []), ("Nat", []), ("LT", []), ("Nat.le", []), ("Fin", []),
      ("HPow", ["outParam", "outParam"]), ("Pow", []), ("NatPow", []), ("PUnit", []), ("PProd", []),
      ("OfNat", []), ("BitVec", []), ("UInt8", []), ("ByteArray", []), ("LE", []),
      ("HAdd", ["outParam", "outParam"]), ("Add", []), ("Bool", []), ("Eq", []), ("UInt32", []),
      ("Or", []), ("And", []), ("Char", []), ("False", []), ("Decidable", []), ("HEq", []), ("True", []),
      ("Nat.le.below", []), ("HMod", ["outParam", "outParam"]), ("Mod", []),
      ("HSub", ["outParam", "outParam"]), ("Sub", []), ("HMul", ["outParam", "outParam"]), ("Mul", []),
      ("HDiv", ["outParam", "outParam"]), ("Div", []), ("ByteArray.IsValidUTF8", []), ("String", []),
      ("PM.F", []), ("PM.Thm", [])] : List (Fragment.Name × List Fragment.Name)) := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- **The environment of the String-kept subject stores its own `False`** (0.4.2), by kernel evaluation: the
environment its accepted declarations end in finds `False : Prop` and `False.rec` at the types
`FalseStored` names. -/
theorem stringKept_False_stored : FalseStored (Fragment.applyAll
    (StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) := by
  decide +kernel

/-- `StringKept.A` admits `False` at `[]` and `False.rec` at `[0]` (0.4.2). -/
theorem stringKept_False_admitted :
    ("False", ([] : List Nat)) ∈ StringKept.A ∧ ("False.rec", [0]) ∈ StringKept.A := by
  decide +kernel

end BoundedFragmentLink
