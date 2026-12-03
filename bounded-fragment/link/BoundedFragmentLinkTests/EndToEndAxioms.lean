/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
RETIRED: no check elaborates this file any more (the source scans still read it). The
step of this project's unpublished link harness that elaborated it was retired in that harness's version
0.3.0; the run of record (the build script's full mode) runs the link axioms gate on a file
it GENERATES from the names list link/BoundedFragmentLinkTests/axioms-required-names.txt (written to its
work directory as LinkAxioms.lean), reading only `lake env lean`'s standard output. That names list is the
one source of the required names. This file is imported by nothing; it is kept (not deleted) because the
library glob of BoundedFragmentLinkTests compiles it, and it is kept compiling, listing the same 12 names
as axioms-required-names.txt (when it was retired), so a reader running it sees the same answer.
-/
import BoundedFragmentLink.EndToEnd

#print axioms BoundedFragmentLink.run_model_bounded
#print axioms BoundedFragmentLink.run_model_bounded_of
#print axioms BoundedFragmentLink.firstSubject_model
#print axioms BoundedFragmentLink.firstSubject_every_constant_admitted
#print axioms BoundedFragmentLink.run_model_bounded_covered
#print axioms BoundedFragmentLink.firstSubject_closed_admitted
#print axioms BoundedFragmentLink.firstSubject_closed_iff
#print axioms BoundedFragmentLink.firstSubject_model_closed
#print axioms BoundedFragmentLink.toDecls_accepted_plain
#print axioms BoundedFragmentLink.firstSubject_census
#print axioms BoundedFragmentLink.firstSubject_covers
#print axioms BoundedFragment.model_exists
