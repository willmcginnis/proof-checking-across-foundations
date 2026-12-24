/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptance.Run
import BoundedFragmentLink.Star9Full.Decls

/-!
# ✱9 with ✱9·31 passes con-leche's judgments, checked by Lean's kernel

As `Star9Accepted.lean`, for `BoundedFragmentLink.Star9Full.decls` (502 records, 657 declarations): the closure of all 28
roots of ✱9 in the Principia formalization, `PM.F9.f9_31_printed` included, with `String` swapped for `Nat`. The untrusted
producer writes the derivations into the namespace `KernelAcceptance.OutStar9Full`, and Lean's kernel checks each. The two
statements after the command are what `ProvedCore.run_accepts` and `ProvedCore.run_blocks_faithful` conclude, for this
subject. They do not say that `ProvedCore.run` accepts it. The compiled proved core of versions 0.6.0 and 0.7.0 declined
`PM.F9.Star9_31Printed.tautF_thm`, a `decide` over a truth table, at every work budget tried; version 0.9.3 accepts the subject.

**This module is heavy**, more so than `Star9Accepted.lean`. Import it only where its theorems are used.

* **✱9·31 is here only under the definitions as printed**, with or without an added rule; the other 27 propositions are stated
  for every reading.
* **Blocks.** `BlockMatches` says that a block's records agree with the generated block that is stored, the recursor's type
  and rules only after the annotations Lean's kernel consumes are removed from the generated ones. Three of the 45 blocks
  consume one, `HAdd`, `Membership` and `HAppend`, each `outParam` twice (`BoundedFragmentLink.star9Full_blocks_annotations`).
  That `outParam` is stored as the identity is a separate theorem (`star9Full_annotations_identity_proved`, `Star9Full.lean`).
  That the file's own recursor type is definitionally equal to the stored one is not proved.
* **Nat literals.** The swapped slice has the literals 0 to 4, each read as a `Nat.succ` chain over `Nat.zero`, constructors
  of the file's `Nat` block. There is no larger one.
* **Projections are rewritten by the reader**, outside the kernel: the fragment has none, so the reader replaces each `s.i` by
  an application of the structure's recursor. What is checked here is the terms that result; that each means the
  projection it replaces is not proved.
* That `Star9Full.decls` is the reading of the swapped slice is checked outside Lean; so is that the slice is ✱9's.

No Mathlib here.
-/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open KernelAcceptance.Producer in
#accept_subject BoundedFragmentLink.Star9Full.decls into KernelAcceptance.OutStar9Full

namespace KernelAcceptanceLink

open BoundedFragmentLink

/-- **✱9 with ✱9·31 passes con-leche's checks** (all 28 propositions, ✱9·31 only
under the definitions as printed). Its declarations, read as the fragment's (`toDecls · .accepted`), pass `Fragment.Checks` one after another from the empty environment, at every level oracle. -/
theorem star9Full_checks (o : Fragment.LevelOracle) :
    @Fragment.Checks o Fragment.Env.empty
      (Star9Full.decls.flatMap fun d => ProvedCore.toDecls d .accepted) :=
  KernelAcceptance.OutStar9Full.listOk0 o

/-- **The records of every inductive block of ✱9 with ✱9·31 agree with the generated block that is stored**: the
block's specification reads off its records, and the records agree with the constants generated from it on `BlockMatches`'s
fields. The recursor's type and rules are compared after the consumed annotations are removed from the generated ones; three
blocks have one (`outParam`), and for them it is not proved that the file's own recursor type is definitionally equal to the
stored one. -/
theorem star9Full_blocks :
    ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ Star9Full.decls →
      ∃ S, ProvedCore.specOfE types ctors recs = .ok S ∧
        ProvedCore.BlockMatches types ctors recs S :=
  KernelAcceptance.OutStar9Full.listFaith0

end KernelAcceptanceLink
