/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of finite-tower-acceptance 0.3.1. The derivations are written by `#tower_accept` while Lean builds.
-/
import KernelAcceptance.ReadFile
import FiniteTowerAcceptance.Run
import FiniteTower.Main
import ProvedCore.EndToEnd

/-!
# 192 of the 195 theorems of the first subject, within two levels

The file is `files/star1-5-192.ndjson` (364 declarations; sha256 60951dbb78c132d31a2daab2ed816adb5d3b877ccd44b6519719cc1aea03e4be): a slice of
the Principia formalization's ✱1 to ✱5 at its commit 6b95af9, strings read as numbers, with **Lean's own numbers** in its sorts; no height was changed. Left out are `PM.ofPf`,
`PM.Pf.dist` and `PM.Pf.self_ctx`, which use lists, a type with a level parameter.

`accepted`: the file is accepted by the rules with heights within 2 levels, its recursors that eliminate into any sort checked for
propositions only; the file uses none of them. `model`: so it has a model in the tower of three levels of sets over the natural numbers. The statements are about the list `File.decls`; that it is what the file says is the reader's doing, and nothing here proves it.
-/

set_option maxRecDepth 100000
#read_file "files/star1-5-192.ndjson" into FiniteTowerAcceptance.Star1To5.File

namespace FiniteTowerAcceptance.Star1To5
open FiniteTower FiniteTower.Tower FiniteTower.TowerLib Fragment

/-- The recursors, checked at 0, elimination into `Prop`. `Nat.rec` and `PM.F.rec` eliminate into any sort; the file uses neither. `PM.Thm.rec` has no level, so its row does nothing. -/
def elims : List (Fragment.Name × List Nat) := [("Nat.rec", [0]), ("PM.F.rec", [0]), ("PM.Thm.rec", [0])]
def W : Setting := ⟨2, elims⟩
#tower_accept File.decls setting W into FiniteTowerAcceptance.Star1To5.Out

/-- **The file is accepted by the rules with heights within 2 levels of types.** -/
theorem accepted : ∀ o, @TowerChecks o 2 (elimsOf elims) (fileOf File.decls) := ListOk.tower 2 elims File.decls Out.listOk0

/-- **No record is left out**: `fileOf` makes one declaration of each. (It makes none of a record that it cannot read, and says nothing.) -/
theorem all_read : File.decls.length = 364 ∧ (fileOf File.decls).length = 364 := by
  decide +kernel

/-- **It has a model in the tower of three levels of sets over the natural numbers.** -/
theorem model : letI := towerIndLib 2 (by decide)
    ∃ M : Fragment.Name → List Nat → Tower.V 2, IsModel (Tower.V 2) (admits (elimsOf elims)) M (Fragment.constantsOf (fileOf File.decls)) :=
  letI := ProvedCore.classicalOracle
  tower_model (by decide) (accepted _)

/-- The same with what it says of the theorems: in that model the value of each theorem is a member of what its statement denotes. -/
theorem model_and_theorems : letI := ProvedCore.classicalOracle; letI := towerIndLib 2 (by decide)
    ∃ M : Fragment.Name → List Nat → Tower.V 2, IsModel (Tower.V 2) (admits (elimsOf elims)) M (Fragment.constantsOf (fileOf File.decls)) ∧
      ∀ c ci v, Fragment.Decl.thm c ci v ∈ fileOf File.decls →
        M c [] ∈ˢ interp M (valOf ci.lparams []) base ci.type := by
  letI := ProvedCore.classicalOracle
  letI := towerIndLib 2 (by decide)
  obtain ⟨M, hm⟩ := tower_model (N := 2) (by decide) (accepted _)
  exact ⟨M, hm, fun _ _ _ ht => theorem_with_a_limit_thm_mem (accepted _) hm ht⟩

#print axioms accepted
#print axioms all_read
#print axioms model
#print axioms model_and_theorems

end FiniteTowerAcceptance.Star1To5
