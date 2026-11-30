/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.2.0 (2026-11-29). Run with `lake env lean ProvedCoreTests/Axioms.lean`
after `lake build`.
-/
import ProvedCore

#print axioms ProvedCore.Level.le_sound
#print axioms ProvedCore.Level.eq_sound
#print axioms ProvedCore.Level.oracle_eq
#print axioms ProvedCore.Level.eqList_oracle
#print axioms ProvedCore.whnf
#print axioms ProvedCore.infer
#print axioms ProvedCore.defEq
#print axioms ProvedCore.checkDefOk
#print axioms ProvedCore.judge
#print axioms ProvedCore.run
#print axioms ProvedCore.run_checksH
#print axioms ProvedCore.accepted_thm_ok
#print axioms ProvedCore.accepted_defn_ok
#print axioms ProvedCore.run_items
#print axioms ProvedCore.run_all_items
#print axioms ProvedCore.run_checks
#print axioms ProvedCore.run_accepts
#print axioms ProvedCore.run_model
#print axioms ProvedCore.run_model_solution
#print axioms ProvedCore.ChecksH.toChallenge
#print axioms Fragment.model_exists
#print axioms Fragment.solution_model_exists
