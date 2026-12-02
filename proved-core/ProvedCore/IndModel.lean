/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.4.0: the proved core's `[IndLib V]` hypothesis replaced by the
fragment's `UnivLib V` (`TupleTag`) or by con-leche's `ConLeche.SetTheory V` (`FromConLeche`),
with `run_model` restated under each (`EndToEnd`). Conditional results: neither hypothesis is
shown inhabited here, and a written argument, not machine-checked and resting on two premises
(README.md, "Why the assumption is not removed"), says Lean 4 cannot prove either inhabited.
-/
import ProvedCore.IndModel.TupleTag
import ProvedCore.IndModel.FromConLeche
import ProvedCore.IndModel.EndToEnd
