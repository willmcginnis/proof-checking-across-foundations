/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of finite-tower 0.4.0. A check, not part of the library: the axioms under the first cut, and that its theorem applies to the
small file. Run with `lake env lean` after the build. `sorryAx` in any list means a statement under it is open.
-/
import FiniteTower.ExampleFirst

open FiniteTower Fragment

/-- The hypotheses of the first cut's theorem hold of the small file: the theorem, not only the direct proof of `small_model`, gives it a model. -/
example :
    letI := towerIndLib 3 (by decide)
    ∃ M : Name → List Nat → Tower.V 3, IsModel (Tower.V 3) (admits fun _ _ => False) M (constantsOf (smallFile (num 2))) :=
  let ⟨o⟩ := levelOracle_exists
  letI := o
  tower_model_first (by decide) (by simp [smallFile]) small_towerChecks

#print axioms towerIndLib
#print axioms tower_model_first
#print axioms not_every_proposition_first
#print axioms small_checks
#print axioms small_relabels
#print axioms small_towerChecks
#print axioms levelOracle_exists
#print axioms small_model
#print axioms high_checks
#print axioms high_refused
#print axioms high_towerChecks
