-- SPDX-License-Identifier: MIT OR Apache-2.0
-- bounded-fragment link negative control EveryFileNoAccept: the twin (…Twin.lean) compiles; the must-fail file fails.
-- New (not a copy); part of the link package bounded-fragment/link/, run by this project's unpublished build script.
-- The theorem for every file with acceptance taken out of the check: "the file's levels stay below 3, so `Good` at 3".
-- Outside the marked span both files prove that this statement is FALSE (`without_acceptance_false`): `theorem lie :
-- ∀ p : Prop, p := Prop`, which the proved core rejects, passes the level check. In the span, `cand` applies
-- `every_file_3`. The twin's `Yes` is the check's yes, and compiles; the must-fail file differs in that one line, where
-- the level check alone stands for it.
-- What the span shows: that `every_file_3` does not take the level check for its hypothesis. The two are equations of different types (a
-- `Bool`, an `Option Nat`), so it would fail whatever `checkFile` does, and also if the changed statement were true. What carries the
-- weight is `without_acceptance_false`, a theorem in both files.
-- EXPECT: mismatch
-- EXPECT: every_file_3
import BoundedFragmentLink.EveryFile

namespace BoundedFragmentLinkMustFail.EveryFileNoAccept

open Fragment Checker.Translate ProvedCore BoundedFragmentLink

/-- `lie : ∀ p : Prop, p`. -/
def lie : FConst := ⟨"lie", [], falsehood⟩

/-- The file `theorem lie : ∀ p : Prop, p := Prop`. -/
def lieFile : List FDecl := [.thm lie (.sort .zero)]

/-- Its levels stay below 3. -/
theorem lie_levels : levelsBelow 3 (levelPairs lieFile 1000) (fileDecls lieFile) = true := by decide +kernel

/-- **Without acceptance the statement is false.** -/
theorem without_acceptance_false :
    ¬ ∀ (decls : List FDecl) (levelBudget : Nat),
      levelsBelow 3 (levelPairs decls levelBudget) (fileDecls decls) = true → Good 3 ZFSet.{3} decls :=
  fun H => (H lieFile 1000 lie_levels).no_false lie (.sort .zero) (.inl (by simp [lieFile])) .all

-- MUST-FAIL-BEGIN
abbrev Yes (decls : List FDecl) (_budget levelBudget : Nat) : Prop := levelsBelow 3 (levelPairs decls levelBudget) (fileDecls decls) = true
theorem cand (decls : List FDecl) (budget levelBudget : Nat) (h : Yes decls budget levelBudget) :
    Good 3 ZFSet.{3} decls := every_file_3 [3] decls budget levelBudget h
-- MUST-FAIL-END

end BoundedFragmentLinkMustFail.EveryFileNoAccept
