/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of zf-wider 0.4.0, the package zf-wider/subject/ 0.1.0.
-/
import ZfWiderSubject.Accepted
import ZfWiderSubject.Condition
import ZfWiderSubject.Meaning

/-!
# The 188 propositions of ✱2 to ✱5 have a model over the stages, with no hypothesis but the 28 laws

`star2_5` is one file: the 188 theorems of release 16.0.0 of the Principia formalization that are numbered propositions of ✱2 to ✱5, with everything they use, 659
records, **strings kept and nothing of the formalization changed**. For every `V` with zf-stages' laws (`ZfStages.IndLib`: 28 ZF-style axioms stated in Lean, with
no inaccessible cardinal and no replacement):

* `star2_5_types_have_values`: one assignment is a model of the file, at every list of level values; under it every constant's declared type has a value with the
  constant in it, every definition's value and every theorem's proof has a value in its type, and every sort denotes a set of `V` in the next one;
* `star2_5_consistent_constant`, `star2_5_consistent`: no constant of the file has the type `∀ p : Prop, p`, and no closed term over it that may stand as a value has a type
  that con-leche's rules make equal to that;
* `propositions_are_theorems`: the 188 names are different, and each is the name of a theorem of the file.

**Beside zf-stages' theorems for the first subject**: the statements about the model and about consistency are like those there, for another file, with the
wider `Val` in `star2_5_consistent`. Nothing is a premise that was proved there: that the file passes con-leche's rules is `star2_5_checks`, that it has the condition is `star2_5_condition`, and what
the condition asks of the lists of constants and of the model (`HeadsOk`, `OneLaw`) is proved inside `ZfStages.Wider.Checks.blockModel`, along the file.

**What is not said**: that `File.decls` is the reading of the export's bytes (checked outside Lean); anything about Lean in general; what the propositions mean; and nothing of "plain ZF": the laws are
ZF-style axioms stated in Lean, and that ZF proves them is argued on paper (docs/zf-laws.md).
-/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace ZfWiderSubject

open Fragment ZfStagesSubject

universe w

/-- **The 188 propositions, with all they use, have a model over the stages, in which every declared type, every definition's value and every theorem's proof has its value.** -/
theorem star2_5_types_have_values (V : Type w) [ZfStages.IndLib V] :
    (∃ M : Name → List Nat → V, ZfStages.IsModel V M (constantsOf star2_5) ∧ TypesHaveValues V M (constantsOf star2_5) ∧ BodiesHaveValues V M star2_5) ∧
      SortsHaveValues V := by
  letI : LevelOracle := ProvedCore.classicalOracle
  exact ⟨model_exists_types V (star2_5_checks _) star2_5_condition, sorts_have_values V⟩

/-- **Every inductive block of the file agrees with its records on the fields that `BlockMatches` compares.** -/
theorem star2_5_blocks : ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ File.decls →
    ∃ S, ProvedCore.specOfE types ctors recs = .ok S ∧ ProvedCore.BlockMatches types ctors recs S :=
  blocks_of_fileOk star2_5_fileOk

/-- **No constant of the file has the type `∀ p : Prop, p`.** -/
theorem star2_5_consistent_constant (V : Type w) [ZfStages.IndLib V] :
    ∀ c ci, constantsOf star2_5 c ci → ci.type ≠ .pi (.sort .zero) (.bvar 0) := by
  letI : LevelOracle := ProvedCore.classicalOracle
  exact no_constant_false V (star2_5_checks _) star2_5_condition

/-- **No closed term over the file that may stand as a value is a proof of `∀ p : Prop, p`**, at every level oracle: a value by the lists that the file ends with; what
stands on them says `lists_complete`. -/
theorem star2_5_consistent [o : LevelOracle] (V : Type w) [ZfStages.IndLib V] (t T : Expr) (hv : ZfStages.Wider.Val endLists t)
    (ht : Infer (applyAll star2_5 Env.empty) [] t T) (hd : DefEq (applyAll star2_5 Env.empty) [] T (.pi (.sort .zero) (.bvar 0))) : False :=
  no_proof_of_false V (star2_5_checks o) star2_5_condition t T hv ht hd

/-- The propositions of ✱2 to ✱5, in the order of the file. -/
def propositionNames : List Name := [
  "PM.t2_03", "PM.t2_05", "PM.t2_07", "PM.t2_08", "PM.t2_1", "PM.t2_11", "PM.t2_12", "PM.t2_04", "PM.t2_06", "PM.t2_16", "PM.t3_1", "PM.t2_13",
  "PM.t2_14", "PM.t2_15", "PM.t2_17", "PM.t3_14", "PM.t3_11", "PM.t3_13", "PM.t3_22", "PM.t2_02", "PM.t2_3", "PM.t2_31", "PM.t2_38", "PM.t2_53",
  "PM.t3_26", "PM.t3_27", "PM.t3_12", "PM.t2_32", "PM.t3_2", "PM.t3_45", "PM.t2_8", "PM.t2_6", "PM.t2_62", "PM.t2_621", "PM.t2_73", "PM.t2_74",
  "PM.t2_75", "PM.t2_76", "PM.t2_81", "PM.t2_82", "PM.t2_83", "PM.t3_47", "PM.t2_25", "PM.t2_26", "PM.t2_27", "PM.t3_31", "PM.t3_35", "PM.t3_3",
  "PM.t2_77", "PM.t3_43", "PM.t4_22", "PM.t2_54", "PM.t4_41", "PM.t4_76", "PM.t5_3", "PM.t3_37", "PM.t4_13", "PM.t4_14", "PM.t4_11", "PM.t4_15",
  "PM.t4_32", "PM.t4_38", "PM.t5_32", "PM.t4_3", "PM.t4_36", "PM.t4_2", "PM.t3_21", "PM.t4_84", "PM.t4_85", "PM.t4_21", "PM.t4_86", "PM.t3_33",
  "PM.t2_01", "PM.t2_18", "PM.t4_7", "PM.t4_71", "PM.t4_73", "PM.t3_48", "PM.t4_39", "PM.t3_44", "PM.t2_2", "PM.t4_77", "PM.t4_1", "PM.t4_12",
  "PM.t4_54", "PM.t4_56", "PM.t4_57", "PM.t4_31", "PM.t4_72", "PM.t2_21", "PM.t2_24", "PM.t2_67", "PM.t2_68", "PM.t5_62", "PM.t5_63", "PM.t4_6",
  "PM.t4_62", "PM.t4_51", "PM.t2_46", "PM.t2_48", "PM.t2_51", "PM.t3_4", "PM.t5_1", "PM.t5_21", "PM.t4_5", "PM.t4_52", "PM.t4_61", "PM.t4_4",
  "PM.t4_74", "PM.t5_61", "PM.t4_87", "PM.t2_55", "PM.t2_85", "PM.t2_86", "PM.t5_41", "PM.t5_74", "PM.t2_61", "PM.t4_83", "PM.t4_64", "PM.t5_6",
  "PM.t5_5", "PM.t2_4", "PM.t2_42", "PM.t2_43", "PM.t4_24", "PM.t4_33", "PM.t4_25", "PM.t4_42", "PM.t5_71", "PM.t5_501", "PM.t4_37", "PM.t4_53",
  "PM.t5_22", "PM.t4_8", "PM.t5_44", "PM.t5_35", "PM.t3_24", "PM.t5_12", "PM.t5_33", "PM.t5_15", "PM.t2_63", "PM.t2_64", "PM.t2_65", "PM.t4_82",
  "PM.t4_65", "PM.t5_16", "PM.t4_63", "PM.t5_17", "PM.t5_18", "PM.t5_19", "PM.t3_42", "PM.t4_81", "PM.t5_75", "PM.t2_45", "PM.t2_49", "PM.t2_52",
  "PM.t2_47", "PM.t2_5", "PM.t5_11", "PM.t4_78", "PM.t4_79", "PM.t4_55", "PM.t2_521", "PM.t5_13", "PM.t4_43", "PM.t5_31", "PM.t2_56", "PM.t4_44",
  "PM.t5_54", "PM.t5_36", "PM.t4_67", "PM.t2_37", "PM.t3_41", "PM.t5_53", "PM.t5_23", "PM.t5_42", "PM.t3_34", "PM.t5_24", "PM.t4_45", "PM.t2_36",
  "PM.t2_41", "PM.t5_7", "PM.t5_55", "PM.t5_14", "PM.t5_25", "PM.t5_4", "PM.t4_66", "PM.t2_69"]

/-- The names of the file's theorems, in its order. -/
noncomputable def fileTheorems : List Name := star2_5.filterMap fun
  | .thm c _ _ => some c
  | _ => none

/-- **188 names, no two the same, and each is the name of a theorem of the file.** -/
theorem propositions_are_theorems : propositionNames.length = 188 ∧ propositionNames.Nodup ∧ ∀ n ∈ propositionNames, n ∈ fileTheorems := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  have h : propositionNames.isSublist fileTheorems = true := by decide +kernel
  exact fun _ hn => (List.isSublist_iff_sublist.1 h).subset hn

end ZfWiderSubject
