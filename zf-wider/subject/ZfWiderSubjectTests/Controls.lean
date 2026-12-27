/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of zf-wider 0.4.0, the package zf-wider/subject/ 0.1.0.
-/
import ZfWiderSubject.Closed

/-!
# The theorems are about this file, and their hypotheses can fail

All by kernel evaluation: zf-stages' condition refuses the file; so does the wider one with one proposition left out, without the growth, and with a declaration after the
file that passes a dependent product; the file holds what it is said to hold, strings among it. And which terms the last theorem speaks of.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace ZfWiderSubjectTests

open Fragment ZfStages.Wider ZfWiderSubject

example : ZfStages.declsShapeB star2_5 = false := by decide +kernel
example : declsShapeB (propositions.filter fun p => p.1 != "LT.lt") ["Decidable"] [] star2_5 = false := by decide +kernel
/-- Nine propositions and `Decidable` are enough. -/
example : declsShapeB [("LT.lt", 4), ("Nat.le", 2), ("LE.le", 4), ("Eq", 3), ("Or", 2), ("UInt32.isValidChar", 1), ("Not", 1), ("Nat.le.below", 4), ("ByteArray.IsValidUTF8", 1)]
    ["Decidable"] [] star2_5 = true := by decide +kernel
/-- With all 17 and `Decidable` alone the file passes; without `LT.lt` it does not, nor without `Decidable`. -/
example : declsShapeB propositions ["Decidable"] [] star2_5 = true := by decide +kernel
example : declsShapeB propositions [] [] star2_5 = false := by decide +kernel
/-- `fun (A : Type) (B : A → Type) => (a : A) → B a`. -/
def products : Decl := .defn "products" ⟨[], .pi (.sort (.succ .zero)) (.pi (.pi (.bvar 0) (.sort (.succ .zero))) (.sort (.succ .zero))),
    .defn (.lam (.sort (.succ .zero)) (.lam (.pi (.bvar 0) (.sort (.succ .zero))) (.pi (.bvar 1) (.app (.bvar 1) (.bvar 0)))))⟩
example : declsShapeB propositions ["Decidable"] [] (star2_5 ++ [products]) = false := by decide +kernel
example : star2_5.length = 659 := by decide +kernel
/-- Lean's strings are in it, as Lean has them: a `String` is its bytes with a proof that they are valid; and the formalization's variables take one for a name. -/
example : (star2_5.any fun
    | .ind S => S.name == "String" && S.ctors.any fun k => match k.fields with
      | [.ordinary (.app (.const "ByteArray.IsValidUTF8" []) (.bvar 0)), .ordinary (.const "ByteArray" [])] => true
      | _ => false
    | _ => false) = true := by decide +kernel
example : (star2_5.any fun
    | .ind S => S.name == "PM.F" && S.ctors.any fun k => k.name == "PM.F.var" && match k.fields with
      | [.ordinary (.const "String" [])] => true
      | _ => false
    | _ => false) = true := by decide +kernel

/-! ## The terms that `star2_5_consistent` speaks of -/

/-- `fun (a : N) => (b : N) → Decidable (a = b)`: with the lists the file ends with a value, with those it begins with not. -/
def decEq : Expr := .lam (.const "Nat" []) (.pi (.const "Nat" []) (.app (.const "Decidable" []) (.app (.app (.app (.const "Eq" [.succ .zero]) (.const "Nat" [])) (.bvar 1)) (.bvar 0))))
example : shapeB endLists decEq false = true := by decide +kernel
example : shapeB lists decEq false = false := by decide +kernel
/-- `(x : N) → x = x ∧ x = x`, passed as a value. -/
def eqAnd : Expr :=
  let e : Expr := .app (.app (.app (.const "Eq" [.succ .zero]) (.const "Nat" [])) (.bvar 0)) (.bvar 0)
  .pi (.const "Nat" []) (.app (.app (.const "And" []) e) e)
example : shapeB endLists eqAnd false = true := by decide +kernel
/-- A dependent product is outside. -/
example : shapeB endLists (.lam (.pi (.const "Nat" []) (.sort (.succ .zero))) (.pi (.const "Nat" []) (.app (.bvar 1) (.bvar 0)))) false = false := by decide +kernel

end ZfWiderSubjectTests
