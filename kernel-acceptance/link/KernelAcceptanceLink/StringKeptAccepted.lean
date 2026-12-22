/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptance.Run
import BoundedFragmentLink.StringKept.Decls

/-!
# The first subject with String kept passes con-leche's judgments, checked by Lean's kernel

As `FirstSubjectAccepted.lean`, for `BoundedFragmentLink.StringKept.decls` (631 records, 726 declarations). The
untrusted producer writes the derivations into the namespace `KernelAcceptance.OutStringKept`, and Lean's kernel
checks each; the two statements after the command are the conclusions of `ProvedCore.run_accepts` and
`ProvedCore.run_blocks_faithful` for this subject, without their hypothesis. They do not say that
`ProvedCore.run` accepts the subject.

* **Blocks.** `BlockMatches` says that a block's records agree with the generated block that is stored, the
  recursor's type and rules only after the annotations Lean's kernel consumes are removed from the generated
  ones. Six of the 41 blocks consume one: `HPow`, `HAdd`, `HMod`, `HSub`, `HMul`, `HDiv`, each `outParam` twice;
  the other 35 consume nothing (`BoundedFragmentLink.stringKept_blocks_annotations`). That `outParam` is stored
  as the identity is not said here: it is a separate theorem (`stringKept_annotations_identity_proved`,
  `StringKept.lean`). That the file's own recursor type is definitionally equal to the stored one is not proved.
* **Nat literals.** The export has Nat literals; `StringKept.decls` holds terms in their place. Up to 256 they are
  `Nat.succ` chains over `Nat.zero`, constructors of the file's `Nat` block. The 7 above 256 are
  `Nat.add (Nat.mul 257 q) r`, which denotes the literal when `Nat.add` and `Nat.mul` are addition and
  multiplication (`ProvedCore.natDenote_natLitTerm`). That the file's constants of those names are these
  operations is a reading obligation, stated and not proved: what is checked here is their types, not what they
  compute.
* **Projections are rewritten by the reader**, outside the kernel: the fragment has none, so the reader replaces
  each `s.i` by an application of the structure's recursor (46 in this subject, all in the values of
  definitions). What is checked here is the terms that result; that each means the projection it replaces is not
  proved.
* That `StringKept.decls` is the reading of the export file is checked outside Lean; so is the cut of that file from the
  formalization's compiled Lean code. What the subject leaves out: `StringKept.lean`.

No Mathlib here.
-/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open KernelAcceptance.Producer in
#accept_subject BoundedFragmentLink.StringKept.decls into KernelAcceptance.OutStringKept

namespace KernelAcceptanceLink

open BoundedFragmentLink

/-- **The first subject with String kept passes con-leche's checks.** Its declarations, read as the fragment's
(`toDecls · .accepted`), pass `Fragment.Checks` one after another from the empty environment, at every level
oracle. -/
theorem stringKept_checks (o : Fragment.LevelOracle) :
    @Fragment.Checks o Fragment.Env.empty
      (StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted) :=
  KernelAcceptance.OutStringKept.listOk0 o

/-- **The records of every inductive block of the String-kept subject agree with the generated block that is
stored, the recursor's type and rules only after the consumed annotations are removed from the generated ones**
(`BlockMatches`): the block's specification reads off its records, and the records agree with the constants
generated from it. Six blocks consume an annotation, see the module docstring; that it is stored as the identity
is not said here. -/
theorem stringKept_blocks :
    ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ StringKept.decls →
      ∃ S, ProvedCore.specOfE types ctors recs = .ok S ∧
        ProvedCore.BlockMatches types ctors recs S :=
  KernelAcceptance.OutStringKept.listFaith0

end KernelAcceptanceLink
