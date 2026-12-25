/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptanceLink.PStar2Accepted
import KernelAcceptanceLink.Annotations
import BoundedFragmentLink.PStar2.A
import BoundedFragmentLink.Axioms.GoodWith

/-!
# The chapter ✱2 of the Principia formalization, in full, with no program under the check

`pstar2_good`: all of `GoodWith []` at the bound 3, in every set theory `V` with bounded-chain's classes up to 3, for the file of ✱2 with all it uses
(release 11.0.0, commit 8d0f35b). This is the statement that a yes of `proved-core verify` by con-leche's rules gives for a file (`verifyWith_yes`); here it has no hypothesis: that the
file is accepted is itself proved, by derivations that Lean's kernel checks (`PStar2Accepted.lean`), and the level check is evaluated by Lean's kernel.
`pstar2_good_zf`: the same with the model in Mathlib's `ZFSet.{3}`, where nothing is assumed about `V`.

The list `[]` says that the file has no axiom and no quotient constant.

`pstar2_propositions`: which theorems this is about: all 67 propositions of ✱2 that the formalization has are theorems of the file.

**Limits**, as for the older files (`Star9Good.lean`): the bound is 3; a model, not a derivation in the book's calculus; Lean's own universes supply the
model's; that the list is the reading of the export, and the export the formalization's, are checked outside Lean.
-/

namespace KernelAcceptanceLink

open BoundedFragmentLink ProvedCore

universe w

set_option maxHeartbeats 0 in
/-- The list of level values is closed and every sort met is below 3, by kernel evaluation. -/
theorem pstar2_census : BoundedFragment.levelCensus 3 PStar2.A (fileDecls PStar2.decls) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- Every stored constant is in the list at level values 0, by kernel evaluation. -/
theorem pstar2_coversZero : coversZero PStar2.A (fileDecls PStar2.decls) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- Every annotation a block consumes is stored as the identity before the block, by kernel evaluation. -/
theorem pstar2_annotationsIdentB : annotationsIdentB Fragment.Env.empty PStar2.decls = true := by
  decide +kernel

/-- **✱2 with all it uses: what a yes says of the file, with no hypothesis.** -/
theorem pstar2_good (V : Type w) [BoundedChain.IndLibB 3 V] : GoodWith [] 3 V (PStar2.decls.map Rec.decl) :=
  (goodWith_nil_iff 3 V PStar2.decls).2 <|
    good_of_checks 3 V PStar2.decls PStar2.A pstar2_checks pstar2_blocks
      (annotations_identity_of _ pstar2_annotationsIdentB) pstar2_census pstar2_coversZero

/-- The same with the model in Mathlib's `ZFSet.{3}`: nothing is left to assume. -/
theorem pstar2_good_zf : GoodWith [] 3 ZFSet.{3} (PStar2.decls.map Rec.decl) := pstar2_good ZFSet.{3}

/-- The same in the form for a file of declarations alone. -/
theorem pstar2_good_decls : Good 3 ZFSet.{3} PStar2.decls := (goodWith_nil_iff 3 ZFSet.{3} PStar2.decls).1 pstar2_good_zf

/-- The names of the propositions of ✱2 that the formalization proves (`subjects/principia-11.0.0-8d0f35b/star2.roots`): ✱2·01 is `PM.t2_01`, and so on. -/
def pstar2Names : List String := [
  "PM.t2_01", "PM.t2_02", "PM.t2_03", "PM.t2_04", "PM.t2_05", "PM.t2_06", "PM.t2_07", "PM.t2_08", "PM.t2_1", "PM.t2_11", "PM.t2_12", "PM.t2_13",
  "PM.t2_14", "PM.t2_15", "PM.t2_16", "PM.t2_17", "PM.t2_18", "PM.t2_2", "PM.t2_21", "PM.t2_24", "PM.t2_25", "PM.t2_26", "PM.t2_27", "PM.t2_3",
  "PM.t2_31", "PM.t2_32", "PM.t2_36", "PM.t2_37", "PM.t2_38", "PM.t2_4", "PM.t2_41", "PM.t2_42", "PM.t2_43", "PM.t2_45", "PM.t2_46", "PM.t2_47",
  "PM.t2_48", "PM.t2_49", "PM.t2_5", "PM.t2_51", "PM.t2_52", "PM.t2_521", "PM.t2_53", "PM.t2_54", "PM.t2_55", "PM.t2_56", "PM.t2_6", "PM.t2_61",
  "PM.t2_62", "PM.t2_621", "PM.t2_63", "PM.t2_64", "PM.t2_65", "PM.t2_67", "PM.t2_68", "PM.t2_69", "PM.t2_73", "PM.t2_74", "PM.t2_75", "PM.t2_76",
  "PM.t2_77", "PM.t2_8", "PM.t2_81", "PM.t2_82", "PM.t2_83", "PM.t2_85", "PM.t2_86"]

/-- The names of the file's theorems. -/
def fileTheorems (ds : List Checker.Translate.FDecl) : List String :=
  ds.filterMap fun d => match d with
    | .thm c _ => some c.name
    | _ => none

set_option maxHeartbeats 0 in
/-- **All 67 propositions are theorems of the file**, by kernel evaluation. -/
theorem pstar2_propositions : pstar2Names.length = 67 ∧ ∀ n ∈ pstar2Names, n ∈ fileTheorems PStar2.decls := by
  decide +kernel

end KernelAcceptanceLink
