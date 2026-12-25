/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptance.ReadFile
import KernelAcceptanceLinkTests.Closure
import BoundedFragmentLink.Axioms.GoodWith

/-!
# A file with Lean's three axioms and the quotient constants

The two chapters (`PStar2Good.lean`, `PStar54Good.lean`) have no axiom. This is the same for a file that has all three and the quotient constants: Lean's proof of the excluded
middle, `Classical.em`, with all it uses (`verify-tests/lean-em.ndjson`, an export of Lean's own library, 81 records), read at build time by `#read_file`. Its names of given constants come out, and all of
`GoodWith` holds with no hypothesis. The level check goes record by record here (`#check_levels`), as a large file needs it.

The controls: a file with the axiom `∀ p : Prop, p` is never accepted (`no_false_axiom`), this file with that statement for `propext` is not (`changed_axiom`).
-/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace KernelAcceptanceLinkTests

open KernelAcceptance.Producer in
#read_file "../../verify-tests/lean-em.ndjson" into KernelAcceptanceLinkTests.Em
open KernelAcceptance.Producer in
#store_file Em.recs into KernelAcceptanceLinkTests.Em
open KernelAcceptance.Producer in
#check_records Em.recs from 0 to 81 into KernelAcceptanceLinkTests.Em
open KernelAcceptance.Producer in
#assemble_file Em.recs into KernelAcceptanceLinkTests.Em
open KernelAcceptance.Producer in
#level_pairs Em.recs into KernelAcceptanceLinkTests.Em
open KernelAcceptance.Producer in
#check_levels Em.recs bound 4 from 0 to 81 into KernelAcceptanceLinkTests.Em
open KernelAcceptance.Producer in
#assemble_levels Em.recs bound 4 into KernelAcceptanceLinkTests.Em

open BoundedFragmentLink ProvedCore

theorem em_given : givenNames Em.recs = ["propext", "Quot", "Quot.mk", "Quot.lift", "Quot.ind", "Quot.sound", "Classical.choice"] := by decide +kernel

/-- **The file of the excluded middle, Lean's three axioms and the quotient constants in it: what a yes says of it, with no hypothesis.** -/
theorem em_good : GoodWith ["propext", "Quot", "Quot.mk", "Quot.lift", "Quot.ind", "Quot.sound", "Classical.choice"] 4 ZFSet.{4} Em.recs :=
  em_given ▸ goodWith_of_fileOk 4 ZFSet.{4} Em.recs Em.A Em.fileOk0 (KernelAcceptance.Levels.census Em.trie Em.levels).1
    (KernelAcceptance.Levels.census Em.trie Em.levels).2

#print axioms em_good

run_cmd Lean.Elab.Command.liftCoreM do
  checkClosure ``em_good

/-! ## Controls -/

/-- `∀ p : Prop, p`. -/
def falseTy : Fragment.Expr := .pi (.sort .zero) (.bvar 0)

/-- **No file has the axiom `∀ p : Prop, p`**, under any name, whatever stands before it: `FileOk`, which the theorem above rests on, is false of each file that does. -/
theorem no_false_axiom (n : Fragment.Name) (ps : List Fragment.Name) (before after : List Rec) :
    ¬ FileOk false Fragment.Env.empty (before ++ Rec.ax ⟨n, ps, falseTy⟩ :: after) := fun h => by
  have h1 : BoundedFragment.Given _ _ [.defn n (axInfo ⟨n, ps, falseTy⟩)] := fileOk_split h
  have n1 : falseTy ≠ BoundedFragment.propextCI.type := by decide +kernel
  have n2 : falseTy ≠ Fragment.soundCI.type := by decide +kernel
  have n3 : falseTy ≠ BoundedFragment.choiceCI.type := by decide +kernel
  rcases h1.one with ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩
  · exact n1 (congrArg Fragment.ConstInfo.type h2)
  · exact n2 (congrArg Fragment.ConstInfo.type h2)
  · exact n3 (congrArg Fragment.ConstInfo.type h2)

/-- `propext` with the statement `∀ p : Prop, p`; every other record as it is. -/
def changePropext : Rec → Rec
  | .ax c => if c.name = "propext" then .ax { c with type := falseTy } else .ax c
  | f => f

/-- The file with that one axiom changed is not accepted. -/
theorem changed_axiom : ¬ FileOk false Fragment.Env.empty (Em.recs.map changePropext) := fun h => by
  have h1 : (Em.recs.any fun f => match f with | .ax c => decide (c.name = "propext") | _ => false) = true := by decide +kernel
  obtain ⟨f, hf, h2⟩ := List.any_eq_true.1 h1
  cases f with
  | ax c =>
    obtain ⟨b, a, hl⟩ := List.append_of_mem hf
    have hc : changePropext (.ax c) = .ax ⟨c.name, c.lparams, falseTy⟩ := by simp [changePropext, of_decide_eq_true h2]
    rw [hl, List.map_append, List.map_cons, hc] at h
    exact no_false_axiom _ _ _ _ h
  | _ => cases h2

#print axioms changed_axiom

end KernelAcceptanceLinkTests
