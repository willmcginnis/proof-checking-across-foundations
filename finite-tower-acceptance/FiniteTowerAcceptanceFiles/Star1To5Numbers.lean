/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of finite-tower-acceptance 0.3.1. The derivations are written by `#tower_accept` and `#tower_copies` while
Lean builds.
-/
import KernelAcceptance.ReadFile
import FiniteTowerAcceptance.Run
import FiniteTowerAcceptance.Copy
import FiniteTower.Main
import ProvedCore.EndToEnd

/-!
# The 195 theorems of the first subject, strings read as numbers, within five levels

`Old`: the first subject (`files/star1-5-195.ndjson`, sha256 6fd53cec…): 378 declarations,
✱1 to ✱5 of the Principia formalization at its commit 6b95af9 (the 195 theorems whose proofs do not use `PM.Pf.hy`, of 218), strings read as numbers.
`New`: the same 378 with the heights that a program of ours found, the highest 5.

The derivations are about the lists `Old.decls` and `New.decls`; that they are what the two files say is the reader's doing, and nothing here
proves it. The reader is proved-core's own; it writes projections and literals out as what they stand for.
-/

set_option maxRecDepth 100000
#read_file "files/star1-5-195.ndjson" into FiniteTowerAcceptance.Star1To5Numbers.Old
#read_file "files/star1-5-195.heights.ndjson" into FiniteTowerAcceptance.Star1To5Numbers.New
#read_copies "files/star1-5-195.copies.json" into FiniteTowerAcceptance.Star1To5Numbers.New.copies

namespace FiniteTowerAcceptance.Star1To5Numbers
open FiniteTower FiniteTower.Tower FiniteTower.TowerLib Fragment

/-- The recursors of the copy that eliminate into any sort, each with the numbers of the sorts into which it is used, 0 always among them. -/
def elims : List (Fragment.Name × List Nat) :=
  [("List.rec", [0, 3]), ("Nat.rec", [0]), ("PUnit.rec", [0]), ("PProd.rec", [0, 2]), ("PM.F.rec", [0])]
def W : Setting := ⟨5, elims⟩

#tower_copies Old.decls New.decls by New.copies into FiniteTowerAcceptance.Star1To5Numbers.Copies
#tower_accept New.decls setting W into FiniteTowerAcceptance.Star1To5Numbers.Out

/-- **No record is left out**: `fileOf` makes one declaration of each. (It makes none of a record that it cannot read, and says nothing.) -/
theorem all_read : (Old.decls.length = 378 ∧ (fileOf Old.decls).length = 378) ∧ New.decls.length = 378 ∧ (fileOf New.decls).length = 378 := by
  decide +kernel

/-- **`New` is `Old` with other numbers in its sorts**: each declaration of `New` copies one of `Old` for one choice of numbers, each of `Old` has a copy, one map takes the
new names back to the old ones, and `Prop` is left as it is. The order, and which names were changed, are not said. -/
theorem relabels : Relabels (fileOf Old.decls) (fileOf New.decls) := Copies.relabels

/-- **`New` is accepted by the rules with heights within 5 levels of types.** -/
theorem accepted : ∀ o, @TowerChecks o 5 (elimsOf elims) (fileOf New.decls) := ListOk.tower 5 elims New.decls Out.listOk0

/-- **`New` has a model in the tower of 6 levels of sets over the natural numbers**, in which the value of each theorem is a member of what its statement denotes. -/
theorem model : letI := ProvedCore.classicalOracle; letI := towerIndLib 5 (by decide)
    ∃ M : Fragment.Name → List Nat → Tower.V 5, IsModel (Tower.V 5) (admits (elimsOf elims)) M (Fragment.constantsOf (fileOf New.decls)) ∧
      ∀ c ci v, Fragment.Decl.thm c ci v ∈ fileOf New.decls →
        M c [] ∈ˢ interp M (valOf ci.lparams []) base ci.type := by
  letI := ProvedCore.classicalOracle
  letI := towerIndLib 5 (by decide)
  obtain ⟨M, hm⟩ := tower_model (N := 5) (by decide) (accepted _)
  exact ⟨M, hm, fun _ _ _ ht => theorem_with_a_limit_thm_mem (accepted _) hm ht⟩

/-- **No theorem of `Old` states that every proposition holds.** -/
theorem not_every_proposition : ∀ c ci v, Fragment.Decl.thm c ci v ∈ fileOf Old.decls → ci.type ≠ .pi (.sort .zero) (.bvar 0) :=
  letI := ProvedCore.classicalOracle
  not_every_proposition_of_relabels (N := 5) (by decide) relabels (accepted _)

#print axioms relabels
#print axioms accepted
#print axioms all_read
#print axioms model
#print axioms not_every_proposition

end FiniteTowerAcceptance.Star1To5Numbers
