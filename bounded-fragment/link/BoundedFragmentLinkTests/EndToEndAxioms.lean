/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
RETIRED: no check elaborates this file any more (the source scans still read it). The
step of this project's unpublished link harness that elaborated it was retired in that harness's version
0.3.0; the build script's full mode runs the link axioms gate on a file
it GENERATES from the names list link/BoundedFragmentLinkTests/axioms-required-names.txt (written to its
work directory as LinkAxioms.lean), reading only `lake env lean`'s standard output. That names list is the
one source of the required names, and the gate takes its count from it. This file is imported by nothing and
no step of those two scripts builds it; it is kept (not deleted) because the library glob of
BoundedFragmentLinkTests covers it, and it prints the same names as that list (96 at link 0.6.2), in the
same order and with the same imports as the generated file (it printed 12 of them before).
-/
import BoundedFragmentLink.EndToEnd
import BoundedFragmentLink.NoProofOfFalse
import BoundedFragmentLink.StringKeptEnd
import BoundedFragmentLink.StringKeptNoProofOfFalse
import BoundedFragmentLink.FirstSubjectExact
import BoundedFragmentLink.QFEnd
import BoundedFragmentLink.Star9End
import BoundedFragmentLink.Star9NoProofOfFalse
import BoundedFragmentLink.EveryFile
import BoundedFragmentLink.Axioms.Corollaries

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
#print axioms BoundedFragmentLink.not_mem_interp_forallProp
#print axioms BoundedFragmentLink.no_closed_proof_of_forallProp
#print axioms BoundedFragmentLink.firstSubject_no_proof_of_false
#print axioms BoundedFragmentLink.firstSubject_not_infer_forallProp
#print axioms BoundedFragmentLink.firstSubject_no_theorem_of_false
#print axioms BoundedFragmentLink.mem_blockAnns
#print axioms BoundedFragmentLink.annConsumedRec_nil_of_blockAnns
#print axioms BoundedFragmentLink.firstSubject_blockAnns_nil
#print axioms BoundedFragmentLink.firstSubject_blocks_exact
#print axioms BoundedFragmentLink.firstSubject_blocks_faithful_exact
#print axioms BoundedFragmentLink.stringKept_census
#print axioms BoundedFragmentLink.stringKept_covers
#print axioms BoundedFragmentLink.stringKept_every_constant_admitted
#print axioms BoundedFragmentLink.stringKept_closed_admitted
#print axioms BoundedFragmentLink.stringKept_blocks_annotations
#print axioms BoundedFragmentLink.stringKept_model
#print axioms BoundedFragmentLink.stringKept_closed_iff
#print axioms BoundedFragmentLink.stringKept_model_closed
#print axioms BoundedFragmentLink.run_no_proof_of_false_bounded
#print axioms BoundedFragmentLink.stringKept_no_proof_of_false
#print axioms BoundedFragmentLink.stringKept_not_infer_forallProp
#print axioms BoundedFragmentLink.stringKept_no_theorem_of_false
#print axioms BoundedFragmentLink.qf_census
#print axioms BoundedFragmentLink.qf_covers
#print axioms BoundedFragmentLink.qf_every_constant_admitted
#print axioms BoundedFragmentLink.qf_model
#print axioms BoundedFragmentLink.star9_census
#print axioms BoundedFragmentLink.star9_covers
#print axioms BoundedFragmentLink.star9_every_constant_admitted
#print axioms BoundedFragmentLink.star9_closed_admitted
#print axioms BoundedFragmentLink.star9_blocks_annotations
#print axioms BoundedFragmentLink.star9_model
#print axioms BoundedFragmentLink.star9_closed_iff
#print axioms BoundedFragmentLink.star9_model_closed
#print axioms BoundedFragmentLink.star9_no_proof_of_false
#print axioms BoundedFragmentLink.star9_not_infer_forallProp
#print axioms BoundedFragmentLink.star9_no_theorem_of_false
#print axioms BoundedFragmentLink.stringKept_annotations_identity
#print axioms BoundedFragmentLink.infer_False_constant
#print axioms BoundedFragmentLink.no_proof_of_False_constant_of
#print axioms BoundedFragmentLink.stringKept_False_stored
#print axioms BoundedFragmentLink.stringKept_False_admitted
#print axioms BoundedFragmentLink.star9_False_stored
#print axioms BoundedFragmentLink.star9_False_admitted
#print axioms BoundedFragmentLink.run_no_proof_of_False_constant_bounded
#print axioms BoundedFragmentLink.stringKept_no_proof_of_False_constant
#print axioms BoundedFragmentLink.star9_no_proof_of_False_constant
#print axioms BoundedFragmentLink.StaysBelow
#print axioms BoundedFragmentLink.StaysBelow.declsBelow
#print axioms BoundedFragmentLink.staysBelow_rec
#print axioms BoundedFragmentLink.Grows.infer
#print axioms BoundedFragmentLink.Apart
#print axioms BoundedFragmentLink.FalseStatement
#print axioms BoundedFragmentLink.numeral_apart
#print axioms BoundedFragmentLink.members_apart
#print axioms BoundedFragmentLink.ctor_value
#print axioms BoundedFragmentLink.member_is_ctor
#print axioms BoundedFragmentLink.Apart.value_ne
#print axioms BoundedFragmentLink.FalseStatement.no_value
#print axioms BoundedFragmentLink.no_proof_of_falseStatement
#print axioms BoundedFragmentLink.coversZero_sound
#print axioms BoundedFragmentLink.checkFile_yes
#print axioms BoundedFragmentLink.checked_at
#print axioms BoundedFragmentLink.oracle_unique
#print axioms BoundedFragmentLink.good_of_checks
#print axioms BoundedFragmentLink.every_file
#print axioms BoundedFragmentLink.every_file_3
#print axioms BoundedFragmentLink.every_file_4
#print axioms BoundedFragmentLink.verify_yes
#print axioms BoundedFragmentLink.classesUpTo4
#print axioms BoundedFragmentLink.Good
#print axioms BoundedFragmentLink.Good.emptyTypes_spec
#print axioms BoundedFragmentLink.Good.emptyTypes_complete
#print axioms BoundedFragmentLink.Good.no_all
#print axioms BoundedFragmentLink.Good.no_own_empty
#print axioms BoundedFragmentLink.Good.no_false_numeral_equation
#print axioms BoundedFragmentLink.Good.no_false_member_equation
#print axioms BoundedFragmentLink.Good.no_proof_of_all
#print axioms BoundedFragmentLink.Good.no_proof_of_own_empty
#print axioms BoundedFragmentLink.Good.no_constant_proves
#print axioms BoundedFragmentLink.Good.consistent
#print axioms BoundedFragmentLink.isEqualityShape_iff
#print axioms BoundedFragmentLink.equalityTypes_iff
#print axioms BoundedFragmentLink.inst_liftN_one
#print axioms ProvedCore.checkFileA
#print axioms ProvedCore.firstBound_eq
#print axioms ProvedCore.stepA_ok
#print axioms ProvedCore.goA_ok
#print axioms ProvedCore.checkFileA_yes
#print axioms ProvedCore.checkFileA_bound_decls
#print axioms BoundedFragmentLink.staysBelow_rec_given
#print axioms BoundedFragmentLink.blocksCovered_of_checks
#print axioms BoundedFragmentLink.staysBelow_core
#print axioms BoundedFragmentLink.staysBelow_quot
#print axioms BoundedFragmentLink.staysBelow_sound
#print axioms BoundedFragmentLink.staysBelow_choice
#print axioms BoundedFragmentLink.GoodWith
#print axioms BoundedFragmentLink.goodWith_of_fileOk
#print axioms BoundedFragmentLink.everyFileWith
#print axioms BoundedFragmentLink.verifyWith_yes
#print axioms BoundedFragmentLink.goodWith_nil_iff
#print axioms BoundedFragmentLink.mem_fileDecls_declsOf
#print axioms BoundedFragmentLink.equalityTypes_iffA
#print axioms BoundedFragmentLink.GoodWith.checksGiven
#print axioms BoundedFragmentLink.GoodWith.axiom_names
#print axioms BoundedFragmentLink.GoodWith.axioms_hold
#print axioms BoundedFragmentLink.GoodWith.covered_given_only
#print axioms BoundedFragmentLink.GoodWith.axioms_hold_below
#print axioms BoundedFragmentLink.GoodWith.lift_computes_below
#print axioms BoundedFragmentLink.GoodWith.emptyTypes_spec
#print axioms BoundedFragmentLink.GoodWith.no_all
#print axioms BoundedFragmentLink.GoodWith.no_own_empty
#print axioms BoundedFragmentLink.GoodWith.no_false_numeral_equation
#print axioms BoundedFragmentLink.GoodWith.no_constant_proves
#print axioms BoundedFragmentLink.GoodWith.consistent
