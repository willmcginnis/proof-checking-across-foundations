/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptance.Run
import BoundedFragmentLink.Star9.Decls

/-!
# ✱9 without ✱9·31 passes con-leche's judgments, checked by Lean's kernel

As `FirstSubjectAccepted.lean`, for `BoundedFragmentLink.Star9.decls` (237 records, 361 declarations): the closure
of 27 of the 28 roots of ✱9 in the Principia formalization, all but `PM.F9.f9_31_printed`, with `String` swapped for
`Nat`. ✱9·31 is not in it in any form (`BoundedFragmentLink/Star9End.lean`); in this module `Star9` and
the `star9_…` theorems are about these 27. The untrusted producer writes the derivations into the namespace `KernelAcceptance.OutStar9`, and Lean's
kernel checks each; the two statements after the command are the conclusions of `ProvedCore.run_accepts` and
`ProvedCore.run_blocks_faithful` for this subject, without their hypothesis. They do not say that
`ProvedCore.run` accepts the subject.

**This module is heavy**: about 7 to 11 minutes of CPU time, 4.6 GB of memory, a compiled file of about 600 MB. Import
it only where its theorems are used.

* **Blocks.** `BlockMatches` says that a block's records agree with the generated block that is stored, the
  recursor's type and rules only after the annotations Lean's kernel consumes are removed from the generated
  ones. None of the 32 blocks consumes one (`BoundedFragmentLink.star9_blocks_annotations`).
* **Nat literals.** The swapped slice has the literals 0, 1 and 2, each read as a `Nat.succ` chain over
  `Nat.zero`, constructors of the file's `Nat` block. There is no larger one.
* **Projections are rewritten by the reader**, outside the kernel: the fragment has none, so the reader replaces
  each `s.i` by an application of the structure's recursor (73 in this subject, in the values of 34 definitions
  and the proofs of 2 theorems). What is checked here is the terms that result; that each means the projection it
  replaces is not proved.
* That `Star9.decls` is the reading of the swapped slice is checked outside Lean; so is that the slice is ✱9
  without ✱9·31 (`BoundedFragmentLink/Star9End.lean`).

No Mathlib here.
-/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open KernelAcceptance.Producer in
#accept_subject BoundedFragmentLink.Star9.decls into KernelAcceptance.OutStar9

namespace KernelAcceptanceLink

open BoundedFragmentLink

/-- **✱9 without ✱9·31 passes con-leche's checks** (27 of ✱9's 28 propositions; ✱9·31 is not in the
subject in any form). Its declarations, read as the fragment's (`toDecls · .accepted`), pass `Fragment.Checks` one
after another from the empty environment, at every level oracle. -/
theorem star9_checks (o : Fragment.LevelOracle) :
    @Fragment.Checks o Fragment.Env.empty
      (Star9.decls.flatMap fun d => ProvedCore.toDecls d .accepted) :=
  KernelAcceptance.OutStar9.listOk0 o

/-- **The records of every inductive block of ✱9 without ✱9·31 agree with the generated block that is
stored**: the block's specification reads off its records, and the records agree with the constants generated
from it on `BlockMatches`'s fields. The recursor's type and rules are compared after the consumed annotations are
removed from the generated ones; no block of this subject has one. -/
theorem star9_blocks :
    ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ Star9.decls →
      ∃ S, ProvedCore.specOfE types ctors recs = .ok S ∧
        ProvedCore.BlockMatches types ctors recs S :=
  KernelAcceptance.OutStar9.listFaith0

end KernelAcceptanceLink
