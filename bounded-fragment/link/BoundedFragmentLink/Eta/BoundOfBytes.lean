/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the link package bounded-fragment/link/ 0.14.0. New: what the test for the bound says of a file with a yes.
-/
import BoundedFragmentLink.Eta.Bound
import BoundedFragmentLink.Eta.BytesMeaning
import ProvedCore.WidestCover

/-!
# When no other accepted reading of a file covers more

The declarations that are checked have other terms than the file for its projections, and what a yes covers is counted on them. `sparing_covers_most` and `etaBound` say when that costs nothing; `widestCover` (proved-core/ProvedCore/WidestCover.lean)
tests it after a yes. `verifyBytes_bound` puts the two together, for both kinds of yes.
-/

namespace BoundedFragmentLink

open Fragment ProvedCore

/-- **No other accepted reading of the file covers more.** For a yes of either kind, and the test passed: the declarations `recs` that the answer holds are what the one file `f` with these bytes says; and whatever level values any declarations
that `f` says cover, at any bound, if they are accepted with structure eta (con-leche's rules alone accept less: `Eta.FileOk.of_fragment`), `recs` cover at that bound. -/
theorem verifyBytes_bound (bytes : ByteArray) (budget b N : Nat) (h : (verifyBytes bytes budget).bound? = some N ∨ (verifyBytes bytes budget).boundEta? = some N) (ht : widestCover (verifyBytes bytes budget) b = .ok ()) :
    ∃ (f : ExportFile.File) (recs : List Rec), f.bytes = bytes ∧ (∀ g : ExportFile.File, g.bytes = bytes → g = f) ∧ f.Says recs ∧ Eta.FileOk false Env.empty recs ∧
      (∃ r rs, (verifyBytes bytes budget).read = .ok r ∧ r.recs? = some rs ∧ r.file = f ∧ rs.1 = recs) ∧
      ∀ recs' : List Rec, f.Says recs' → Eta.FileOk false Env.empty recs' → ∀ (N' : Nat) (c : Name) (vs : List Nat), CoveredA recs' N' c vs → CoveredA recs N' c vs := by
  obtain ⟨r, recs, hr, hrecs, hs⟩ := widestCover_sparing ht
  have key : r.file.bytes = bytes ∧ Eta.FileOk false Env.empty recs.1 := by
    rcases h with h | h
    · obtain ⟨r', recs', h1, h2, h3, -, -, h4⟩ := verifyBytes_read h
      rw [hr] at h1; cases h1
      rw [hrecs] at h2; cases h2
      exact ⟨h3, .of_fragment (checkFileA_yes (checkFileA_of_checkDecls h4)).2.1⟩
    · obtain ⟨r', recs', h1, h2, h3, -, -, h4⟩ := verifyBytes_readEta h
      rw [hr] at h1; cases h1
      rw [hrecs] at h2; cases h2
      exact ⟨h3, Eta.fileOk_of h4⟩
  exact ⟨r.file, recs.1, key.1, fun g hg => ExportFile.File.bytes_injective (hg.trans key.1.symm), recs.2, key.2, ⟨r, recs, hr, hrecs, rfl, rfl⟩,
    fun recs' h' o' => Eta.etaBound r.file recs.1 recs' recs.2 h' key.2 o' hs⟩

end BoundedFragmentLink

/-- info: 'BoundedFragmentLink.verifyBytes_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BoundedFragmentLink.verifyBytes_bound
