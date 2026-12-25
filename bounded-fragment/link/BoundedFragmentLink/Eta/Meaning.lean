/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: it puts together the proofs of MeaningProof/Whole.lean, one part of which repeats con-leche's `model_exists`; con-leche is Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche.)
Part of the link package bounded-fragment/link/. The proof of `EtaMeaningStatement`.
-/
import BoundedFragmentLink.Eta.MeaningStatement
import BoundedFragmentLink.Eta.MeaningProof.Whole

namespace BoundedFragmentLink.Eta

open Fragment ProvedCore

universe w

-- `letI` (inlined), as in `goodWith_of_fileOk`
set_option linter.style.haveILetI false in
/-- **What acceptance with structure eta means for a file.** -/
theorem etaMeaning : EtaMeaningStatement.{w} := by
  intro N V _ recs A hok hlev hcov
  letI : BoundedFragment.IndLib V := BoundedFragment.IndLib.ofIndLibB N V
  have hg := goodWith_of_fileOk N V recs A hok hlev hcov
  obtain ⟨m, hm, hsc, hE, hC, hbelow, hfind⟩ := fileOk_model N V recs A hok hlev hcov
  exact ⟨hg, m.M, hm, projectionsAreFields N V recs m hsc hE hC hfind, fun f hs hn =>
    ⟨fileProjections N V f.tables recs hs.decls hok hg.blocks m hsc hE hC hbelow hfind, fileLiterals N V f recs hn hg.covered m hE⟩⟩

end BoundedFragmentLink.Eta
