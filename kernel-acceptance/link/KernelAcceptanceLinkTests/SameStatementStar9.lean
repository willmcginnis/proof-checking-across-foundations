/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptanceLinkTests.Compare
import KernelAcceptanceLink.Star9

/-!
# The six ✱9 statements are the link package's without `budget` and `h`

1. By term: each old theorem's own type (`type_of%`) is proved from the new theorem, the acceptance
   hypothesis unused.
2. On the elaborated statements, with controls: `Compare.lean`.

They are all the theorems of `bounded-fragment/link/` about this subject that have `h`.
-/

open BoundedFragmentLink KernelAcceptanceLink

set_option linter.unusedVariables false

example : type_of% @star9_model :=
  fun _budget _h => star9_model_proved
example : type_of% @star9_model_closed :=
  fun _budget _h => star9_model_closed_proved
example : type_of% @star9_no_proof_of_false :=
  fun _budget _h => star9_no_proof_of_false_proved
example : type_of% @star9_not_infer_forallProp :=
  fun _budget _h => star9_not_infer_forallProp_proved
example : type_of% @star9_no_theorem_of_false :=
  fun _budget _h => star9_no_theorem_of_false_proved
example : type_of% @star9_no_proof_of_False_constant :=
  fun _budget _h => star9_no_proof_of_False_constant_proved

run_cmd do
  KernelAcceptanceLinkTests.Compare.checkPairs
    [(``star9_model, ``star9_model_proved),
     (``star9_model_closed, ``star9_model_closed_proved),
     (``star9_no_proof_of_false, ``star9_no_proof_of_false_proved),
     (``star9_not_infer_forallProp, ``star9_not_infer_forallProp_proved),
     (``star9_no_theorem_of_false, ``star9_no_theorem_of_false_proved),
     (``star9_no_proof_of_False_constant, ``star9_no_proof_of_False_constant_proved)] 6
