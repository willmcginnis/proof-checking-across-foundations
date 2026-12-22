/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
New in link 0.3.0: the consumed annotation names of a subject's blocks.

-/
import ProvedCore.Check

/-!
# The annotation names consumed from each block of a subject

proved-core 0.5.0 compares a block's recursor with the generated one up to the binder annotations
Lean's kernel consumes (`ProvedCore.consumeRecAnn`), and `ProvedCore.BlockMatches` says that
(neither stronger nor weaker than before); where nothing is consumed (`ProvedCore.annConsumedRec S = []`) it says exactly
what proved-core 0.4.1's did (`ProvedCore.BlockMatches_iff_exact`, `ProvedCore.BlockMatchesExact`).

* `blockAnns ds`: for each inductive block of `ds` whose specification reads, in file order, its name
  and the names consumed from it. Computable, so a statement about a concrete subject's listing is
  closed by kernel evaluation (`decide +kernel`).
* `mem_blockAnns`: every block whose specification reads is listed, with its names.
* `annConsumedRec_nil_of_blockAnns`: when every listed entry has no name, nothing is consumed from any
  block of `ds` whose specification reads.
-/

namespace BoundedFragmentLink

/-- For each inductive block of `ds` whose specification reads (`ProvedCore.specOfE` gives `.ok S`),
in order: the block's name `S.name` and the annotation names the recursor comparison consumes from it
(`ProvedCore.annConsumedRec S`). A block whose specification does not read is left out; definitions
and theorems give nothing. -/
def blockAnns : List Checker.Translate.FDecl → List (Fragment.Name × List Fragment.Name)
  | [] => []
  | .induct types ctors recs :: ds =>
    match ProvedCore.specOfE types ctors recs with
    | .ok S => (S.name, ProvedCore.annConsumedRec S) :: blockAnns ds
    | .error _ => blockAnns ds
  | .defn _ _ :: ds => blockAnns ds
  | .thm _ _ :: ds => blockAnns ds

/-- Every block of `ds` whose specification reads is listed by `blockAnns ds`, with the names consumed
from it. -/
theorem mem_blockAnns {types : List Checker.Translate.FIndType} {ctors : List Checker.Translate.FCtor}
    {recs : List Checker.Translate.FRec} {S : Fragment.IndSpec}
    (hS : ProvedCore.specOfE types ctors recs = .ok S) :
    ∀ {ds : List Checker.Translate.FDecl}, Checker.Translate.FDecl.induct types ctors recs ∈ ds →
      (S.name, ProvedCore.annConsumedRec S) ∈ blockAnns ds := by
  intro ds
  induction ds with
  | nil => intro h; simp at h
  | cons d ds ih =>
    intro h
    rcases List.mem_cons.mp h with h | h
    · subst h
      simp [blockAnns, hS]
    · have hm := ih h
      cases d with
      | defn _ _ => simpa [blockAnns] using hm
      | thm _ _ => simpa [blockAnns] using hm
      | induct t' c' r' =>
        cases h' : ProvedCore.specOfE t' c' r' with
        | ok _ => simp [blockAnns, h', hm]
        | error _ => simp [blockAnns, h', hm]

/-- **Nothing is consumed from any block of `ds`** (whose specification reads) when every entry of the
listing `blockAnns ds` has no name; the hypothesis is a `Bool` equation, so for a concrete `ds` it is
closed by kernel evaluation. -/
theorem annConsumedRec_nil_of_blockAnns {ds : List Checker.Translate.FDecl}
    (h : (blockAnns ds).all (fun p => p.2.isEmpty) = true) :
    ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ ds →
      ∀ S, ProvedCore.specOfE types ctors recs = .ok S → ProvedCore.annConsumedRec S = [] := by
  intro types ctors recs hm S hS
  have hp := List.all_eq_true.mp h _ (mem_blockAnns hS hm)
  simpa using hp

end BoundedFragmentLink
