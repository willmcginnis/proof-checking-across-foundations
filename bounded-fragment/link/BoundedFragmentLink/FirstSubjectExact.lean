/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
New in link 0.3.0.
(`BlockMatches` compares the recursor up to consumed annotations since proved-core 0.5.0; `firstSubject_blocks_exact`
says that nothing is consumed in the first subject.)
-/
import BoundedFragmentLink.BlockAnns
import BoundedFragmentLink.FirstSubject.Decls
import ProvedCore.EndToEnd

/-!
# The first subject's block clause keeps its exact meaning

proved-core 0.5.0 changed what `ProvedCore.BlockMatches` says: the file's recursor is compared with
the generated one after the binder annotations Lean's kernel consumes are removed
(`ProvedCore.consumeRecAnn`); proved-core 0.4.1's definition is kept as
`ProvedCore.BlockMatchesExact`, and the two agree on every block from which nothing is consumed
(`ProvedCore.BlockMatches_iff_exact`). Every published theorem about the first subject that names
`BlockMatches` (`firstSubject_model`'s second conjunct, through `ProvedCore.run_blocks_faithful`) kept
its text.

**What this file shows is about that conclusion only, not about the hypothesis.** The theorems assume
acceptance by `ProvedCore.run`, the present one. That program has changed since proved-core 0.4.1 (ι by K,
the recursor compared after consumption with the annotations required to be identities, reflexive fields no
longer declined), so the hypothesis is no longer the proposition it was under 0.4.1. Nothing in Lean relates
the two runs; acceptance is re-established by running the present program on the file (`EndToEnd.lean`'s module
docstring).

* `firstSubject_blockAnns_nil`: by kernel evaluation (`decide +kernel`), no annotation is consumed from any
  block of the first subject (the swapped file, `FirstSubject.decls`) whose specification reads
  (`blockAnns` skips a block whose specification does not).
* `firstSubject_blocks_exact`: so `annConsumedRec S = []` for each of its blocks, and on the first
  subject `BlockMatches` and `BlockMatchesExact` are the same proposition, block by block: the block clause
  in the conclusions of the published first-subject theorems says exactly what it said under proved-core
  0.4.1.
* `firstSubject_blocks_faithful_exact`: given acceptance by the present `run`, every block of the first
  subject satisfies 0.4.1's `BlockMatchesExact` (from `ProvedCore.run_blocks_faithful`, which is
  `firstSubject_model`'s second conjunct, and `BlockMatches_iff_exact`).
-/

namespace BoundedFragmentLink

set_option maxHeartbeats 0 in
/-- **No annotation is consumed from any block of the first subject**, by kernel evaluation: every entry
of `blockAnns FirstSubject.decls` has an empty list of names. -/
theorem firstSubject_blockAnns_nil :
    (blockAnns FirstSubject.decls).all (fun p => p.2.isEmpty) = true := by
  decide +kernel

/-- **The first subject's blocks consume no annotation**: for every block of the first
subject whose specification reads, `annConsumedRec S = []`, so `BlockMatches` is 0.4.1's
`BlockMatchesExact` on it (`ProvedCore.BlockMatches_iff_exact`). -/
theorem firstSubject_blocks_exact :
    ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ FirstSubject.decls →
      ∀ S, ProvedCore.specOfE types ctors recs = .ok S → ProvedCore.annConsumedRec S = [] :=
  annConsumedRec_nil_of_blockAnns firstSubject_blockAnns_nil

/-- **Given acceptance (by the present `run`), the first subject's blocks satisfy 0.4.1's exact
comparison**: every inductive
block's records agree with the generated block that is stored, the recursor's type and rules compared
exactly (`ProvedCore.BlockMatchesExact`), as `firstSubject_model`'s second conjunct said under
proved-core 0.4.1. -/
theorem firstSubject_blocks_faithful_exact (budget : Nat)
    (h : ∀ it ∈ (ProvedCore.run FirstSubject.decls budget).items, it.outcome = .accepted) :
    ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ FirstSubject.decls →
      ∃ S, ProvedCore.specOfE types ctors recs = .ok S ∧
        ProvedCore.BlockMatchesExact types ctors recs S := by
  intro types ctors recs hm
  obtain ⟨S, hS, hB⟩ := ProvedCore.run_blocks_faithful FirstSubject.decls budget h types ctors recs hm
  exact ⟨S, hS,
    (ProvedCore.BlockMatches_iff_exact (firstSubject_blocks_exact types ctors recs hm S hS)).1 hB⟩

end BoundedFragmentLink
