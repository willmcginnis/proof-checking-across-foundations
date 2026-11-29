/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the proof slice, proof-slice 0.1.0 (2026-11-29).
Run with `lake env lean Tests/Axioms.lean` after `lake build`.
-/
import ProofSlice

#print axioms ProofSlice.red_whnf
#print axioms ProofSlice.defEq_of_defEqS
#print axioms ProofSlice.inferA_sound
#print axioms ProofSlice.inferB_sound
#print axioms ProofSlice.inferMA_sound
#print axioms ProofSlice.inferMB_sound
#print axioms ProofSlice.inferB
#print axioms ProofSlice.inferMB
#print axioms ProofSlice.inferC_sound
#print axioms ProofSlice.isDefEqC_sound
#print axioms ProofSlice.inferC
#print axioms ProofSlice.isDefEqC
#print axioms ProofSlice.soundD
#print axioms ProofSlice.checks_of_checkAll
#print axioms ProofSlice.checkAll_model
#print axioms ProofSlice.checkAll_model'
#print axioms ProofSlice.checkAll_closed_term
#print axioms Fragment.model_exists
#print axioms Fragment.closed_infer
#print axioms Fragment.soundness
