/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the link package bounded-fragment/link/. A test: the two theorems about files checked with structure eta use Lean's three axioms and no other.
-/
import BoundedFragmentLink.Eta.Bound
import BoundedFragmentLink.Eta.Meaning

/-- info: 'BoundedFragmentLink.Eta.etaMeaning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BoundedFragmentLink.Eta.etaMeaning

/-- info: 'BoundedFragmentLink.Eta.etaBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BoundedFragmentLink.Eta.etaBound
