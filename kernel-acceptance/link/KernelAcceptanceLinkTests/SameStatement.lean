/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptanceLinkTests.Compare
import KernelAcceptanceLink.FirstSubject

/-!
# The six statements are the link package's without `budget` and `h`

1. By term: each old theorem's own type (`type_of%`) is proved from the new theorem, the acceptance
   hypothesis unused.
2. On the elaborated statements, with controls: `Compare.lean`.

They are all the theorems of `bounded-fragment/link/` about this subject that have `h`.
-/

open BoundedFragmentLink KernelAcceptanceLink

set_option linter.unusedVariables false

example : type_of% @firstSubject_model :=
  fun _budget _h => firstSubject_model_proved
example : type_of% @firstSubject_model_closed :=
  fun _budget _h => firstSubject_model_closed_proved
example : type_of% @firstSubject_blocks_faithful_exact :=
  fun _budget _h => firstSubject_blocks_faithful_exact_proved
example : type_of% @firstSubject_no_proof_of_false :=
  fun _budget _h => firstSubject_no_proof_of_false_proved
example : type_of% @firstSubject_not_infer_forallProp :=
  fun _budget _h => firstSubject_not_infer_forallProp_proved
example : type_of% @firstSubject_no_theorem_of_false :=
  fun _budget _h => firstSubject_no_theorem_of_false_proved

run_cmd do
  KernelAcceptanceLinkTests.Compare.checkPairs
    [(``firstSubject_model, ``firstSubject_model_proved),
     (``firstSubject_model_closed, ``firstSubject_model_closed_proved),
     (``firstSubject_blocks_faithful_exact, ``firstSubject_blocks_faithful_exact_proved),
     (``firstSubject_no_proof_of_false, ``firstSubject_no_proof_of_false_proved),
     (``firstSubject_not_infer_forallProp, ``firstSubject_not_infer_forallProp_proved),
     (``firstSubject_no_theorem_of_false, ``firstSubject_no_theorem_of_false_proved)] 5
