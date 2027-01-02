/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of finite-tower-acceptance 0.3.1. What the producer has to do with the small files.
-/
import FiniteTowerAcceptance.Run
import FiniteTowerAcceptanceTests.Files

/-!
# The producer on the small files

`#tower_accept FILE setting W into M` proves `M.listOk0 : ListOk W V tl` with `V` the empty environment and `tl` the list `FILE`, each through names of its own.
The theorems below are what counts: Lean's kernel compares those names with the statement written here.
-/

namespace FiniteTowerAcceptance.SmallFiles
open FiniteTowerAcceptance.Files
open FiniteTower (TowerChecks)

/-! ## Accepted -/

def W_first : Setting := ⟨3, []⟩
#tower_accept first setting W_first into OutFirst
theorem first_accepted : ∀ o, @TowerChecks o 3 (elimsOf []) (fileOf first) := ListOk.tower 3 [] first OutFirst.listOk0

def W_high : Setting := ⟨5, []⟩
#tower_accept high4 setting W_high into OutHigh
theorem high4_accepted : ∀ o, @TowerChecks o 5 (elimsOf []) (fileOf high4) := ListOk.tower 5 [] high4 OutHigh.listOk0

def W_numbers : Setting := ⟨3, [("Nothing.rec", [0]), ("Num.rec", [0, 1])]⟩
#tower_accept numbers setting W_numbers into OutNumbers
theorem numbers_accepted : ∀ o, @TowerChecks o 3 (elimsOf [("Nothing.rec", [0]), ("Num.rec", [0, 1])]) (fileOf numbers) :=
  ListOk.tower 3 _ numbers OutNumbers.listOk0

def W_parts : Setting := ⟨5, [("Nothing.rec", [0]), ("Num.rec", [0])]⟩
#tower_accept parts setting W_parts into OutParts
theorem parts_accepted : ∀ o, @TowerChecks o 5 (elimsOf [("Nothing.rec", [0]), ("Num.rec", [0])]) (fileOf parts) :=
  ListOk.tower 5 _ parts OutParts.listOk0

def W_sames : Setting := ⟨4, [("Num.rec", [0]), ("Same.rec", [0, 1])]⟩
#tower_accept sames setting W_sames into OutSames
theorem sames_accepted : ∀ o, @TowerChecks o 4 (elimsOf [("Num.rec", [0]), ("Same.rec", [0, 1])]) (fileOf sames) :=
  ListOk.tower 4 _ sames OutSames.listOk0

def W_trees : Setting := ⟨4, [("Num.rec", [0]), ("Same.rec", [0]), ("Tree.rec", [0, 1])]⟩
#tower_accept trees setting W_trees into OutTrees
theorem trees_accepted : ∀ o, @TowerChecks o 4 (elimsOf [("Num.rec", [0]), ("Same.rec", [0]), ("Tree.rec", [0, 1])]) (fileOf trees) :=
  ListOk.tower 4 _ trees OutTrees.listOk0

#print axioms first_accepted
#print axioms high4_accepted
#print axioms numbers_accepted
#print axioms parts_accepted
#print axioms sames_accepted
#print axioms trees_accepted

/-! ## Refused by the producer, for the reason named -/

def W_two : Setting := ⟨2, []⟩
def W_four : Setting := ⟨4, []⟩
def W_nine : Setting := ⟨9, []⟩
def W_noOne : Setting := ⟨3, [("Nothing.rec", [0]), ("Num.rec", [0])]⟩
def W_noZero : Setting := ⟨3, [("Num.rec", [0, 1])]⟩
def W_nineNum : Setting := ⟨9, [("Nothing.rec", [0]), ("Num.rec", [0]), ("Tree.rec", [0])]⟩
#tower_accept first setting W_two only "Pred" control producer "above the bound"
#tower_accept high4 setting W_four control producer "above the bound"
#tower_accept high1 setting W_nine control producer "not a part"
#tower_accept high3 setting W_nine control producer "not a part"
#tower_accept numbers setting W_noOne only "IsZero" control producer "not admitted"
#tower_accept numbers setting W_noZero only "Nothing" control producer "0 is not listed"
#tower_accept backwards setting W_nineNum only "backwards" control producer "not a part"
#tower_accept domains setting W_nineNum only "domains" control producer "not a part"
#tower_accept treesLow setting W_nineNum only "Tree" control producer "not strictly below"
#tower_accept wrong setting W_numbers only "bad" control producer "not a part"
#tower_accept samesWrong setting W_sames only "cast_other" control producer "not a part"

/-! ## A producer that lies is refused by the kernel -/

#tower_accept wrong setting W_numbers only "bad" lie arg control kernel
#tower_accept first setting W_first only "always_id" lie inst control kernel
#tower_accept samesWrong setting W_sames only "cast_other" lie k control kernel
#tower_accept high4 setting W_high lie height control kernel
#tower_accept high3 setting W_nine lie part control kernel
#tower_accept numbers setting W_noOne only "IsZero" lie adm control kernel
#tower_accept first setting W_first only "always_id" lie said control producer "(kernel)"

end FiniteTowerAcceptance.SmallFiles
