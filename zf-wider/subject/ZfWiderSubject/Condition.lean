/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of zf-wider 0.4.0, the package zf-wider/subject/ 0.1.0.
-/
import ZfWiderSubject.Accepted
import ZfWider.Decide

/-!
# The file has the wider condition, by kernel evaluation

`declsShapeB` (`ZfWider/Decide.lean`) evaluated by Lean's kernel on the file's declarations. On the lists stand every constant of the file whose
type ends in `Prop`, and, each after its block, every family whose sort is not literally `Prop` and whose fields all pass the test for proofs (`lists_complete`). Shorter lists
would do for the file (nine propositions and `Decidable`); with these the last theorem about it (`star2_5_consistent`) speaks of more terms.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace ZfWiderSubject

open Fragment ZfStages.Wider

/-- The propositions of the file: the constants whose type ends in `Prop`, with the number of their arguments. -/
def propositions : List (Name × Nat) := [("LT.lt", 4), ("Nat.le", 2), ("Nat.lt", 2), ("LE.le", 4), ("Eq", 3), ("Or", 2), ("And", 2), ("Nat.isValidChar", 1),
  ("UInt32.isValidChar", 1), ("False", 0), ("Not", 1), ("HEq", 4), ("True", 0), ("Nat.le.below", 4), ("GE.ge", 4), ("ByteArray.IsValidUTF8", 1), ("PM.Thm", 1)]

/-- The families whose sort is not literally `Prop` (`PUnit.{u}` is in `Sort u`) and whose fields all pass the test for proofs, with the number of their arguments: each has one bound for all of these. -/
def families : List (Name × Nat) := [("Decidable", 1), ("Bool", 0), ("PUnit", 0)]

/-- The lists the file begins with: the propositions, and no family. -/
def lists : Heads := Heads.of propositions []

/-- The lists it ends with. -/
def endLists : Heads := Heads.of propositions families

theorem families_grown : endFamilies propositions (families.map (·.1)) [] star2_5 = families := by decide +kernel

/-- **The file has the condition**, and its lists end as `endLists`. -/
theorem star2_5_condition : DeclsShape lists star2_5 endLists := by
  have h : DeclsShape (Heads.of propositions []) star2_5 (Heads.of propositions (endFamilies propositions (families.map (·.1)) [] star2_5)) :=
    declsShapeB_sound (by decide +kernel)
  rw [families_grown] at h
  exact h

/-- Nothing is left out: every constant that the file stores and whose type ends in `Prop` is on the list, and every block whose sort is not literally `Prop` and whose fields all pass the test for proofs. -/
theorem lists_complete : ((star2_5.flatMap Decl.stores).all fun p => !isZeroSort p.2.type.piConcl || onList propositions p.1 p.2.type.piCount) = true ∧
    (star2_5.all fun d => match d with
      | .ind S => decide (S.sort = .zero) || !(S.ctors.all fun c => proofFieldsB endLists S c.fields) || onList families S.name (S.nP + S.nI)
      | _ => true) = true := by
  constructor <;> decide +kernel

end ZfWiderSubject
