/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptanceLinkTests.Compare
import KernelAcceptanceLink.StringKept

/-!
# The seven String-kept statements are the link package's without `budget` and `h`

1. By term: each old theorem's own type (`type_of%`) is proved from the new theorem, the acceptance
   hypothesis unused.
2. On the elaborated statements, with controls: `Compare.lean`.

They are all the theorems of `bounded-fragment/link/` about this subject that have `h`.
-/

open BoundedFragmentLink KernelAcceptanceLink

set_option linter.unusedVariables false

example : type_of% @stringKept_model :=
  fun _budget _h => stringKept_model_proved
example : type_of% @stringKept_annotations_identity :=
  fun _budget _h => stringKept_annotations_identity_proved
example : type_of% @stringKept_model_closed :=
  fun _budget _h => stringKept_model_closed_proved
example : type_of% @stringKept_no_proof_of_false :=
  fun _budget _h => stringKept_no_proof_of_false_proved
example : type_of% @stringKept_not_infer_forallProp :=
  fun _budget _h => stringKept_not_infer_forallProp_proved
example : type_of% @stringKept_no_theorem_of_false :=
  fun _budget _h => stringKept_no_theorem_of_false_proved
example : type_of% @stringKept_no_proof_of_False_constant :=
  fun _budget _h => stringKept_no_proof_of_False_constant_proved

run_cmd do
  KernelAcceptanceLinkTests.Compare.checkPairs
    [(``stringKept_model, ``stringKept_model_proved),
     (``stringKept_annotations_identity, ``stringKept_annotations_identity_proved),
     (``stringKept_model_closed, ``stringKept_model_closed_proved),
     (``stringKept_no_proof_of_false, ``stringKept_no_proof_of_false_proved),
     (``stringKept_not_infer_forallProp, ``stringKept_not_infer_forallProp_proved),
     (``stringKept_no_theorem_of_false, ``stringKept_no_theorem_of_false_proved),
     (``stringKept_no_proof_of_False_constant, ``stringKept_no_proof_of_False_constant_proved)] 6
