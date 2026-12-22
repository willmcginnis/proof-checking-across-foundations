/- SPDX-License-Identifier: MIT OR Apache-2.0
Part of zf-stages 0.1.0, the package zf-stages/subject/ 0.1.0. The axioms of the end theorems with no
acceptance hypothesis, printed; allowed: `propext`, `Classical.choice`, `Quot.sound`. -/
import ZfStagesSubject.Closed

#print axioms ZfStagesSubject.model_exists_types
#print axioms ZfStagesSubject.firstSubject_checks
#print axioms ZfStagesSubject.firstSubject_blocks
#print axioms ZfStagesSubject.firstSubject_has_model
#print axioms ZfStagesSubject.firstSubject_types_have_values
#print axioms ZfStagesSubject.firstSubject_consistent_constant
#print axioms ZfStagesSubject.firstSubject_consistent

/-! What `firstSubject_types_have_values` gives of the subject's own constants. The names are looked up in the subject's
list by kernel evaluation, so the statement above is not about an empty list. -/

open BoundedFragmentLink in
/-- `Nat` is among the stored constants. -/
example : ∃ ci, Fragment.constantsOf
    (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) "Nat" ci := by
  have h : (((FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted).flatMap
      Fragment.Decl.stores).any fun p => p.1 == "Nat") = true := by decide +kernel
  obtain ⟨⟨c, ci⟩, hm, hc⟩ := List.any_eq_true.1 h
  obtain ⟨d, hd, hs⟩ := List.mem_flatMap.1 hm
  have hc' : c = "Nat" := by simpa using hc
  subst hc'
  exact ⟨ci, d, hd, hs⟩

open BoundedFragmentLink in
set_option maxHeartbeats 0 in
/-- `BodiesHaveValues` is not about an empty list: the subject's list holds 195 theorems, each with its proof. -/
example : ((FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted).filter fun d =>
    match d with
    | .thm _ _ _ => true
    | _ => false).length = 195 := by decide +kernel
