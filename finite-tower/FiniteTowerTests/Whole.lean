/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of finite-tower 0.4.0. A check, not part of the library: the axioms under the whole theorem. Run with `lake env lean` after the build. `sorryAx` in any list means a statement under it is open.
-/
import FiniteTower.Main
import FiniteTower.ExampleInductive
import FiniteTower.ExampleWider

open FiniteTower

#print axioms towerIndLib
#print axioms model_exists
#print axioms tower_model
#print axioms no_proof_of_empty
#print axioms not_every_proposition
#print axioms no_proof_of_empty_of_relabels
#print axioms not_every_proposition_of_relabels
#print axioms no_definition_of_empty
#print axioms no_definition_of_every_proposition
#print axioms num_checks
#print axioms num_towerChecks
#print axioms num_model
#print axioms num_no_proof_of_nothing
#print axioms Wider.wider_checks
#print axioms Wider.wider_model
