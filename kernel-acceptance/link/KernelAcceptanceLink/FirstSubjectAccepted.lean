/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptance.Run
import BoundedFragmentLink.FirstSubject.Decls

/-!
# The first subject passes con-leche's judgments, checked by Lean's kernel

The command `#accept_subject` runs an untrusted producer (`KernelAcceptance/Produce.lean`): for each
declaration of `BoundedFragmentLink.FirstSubject.decls` it writes a derivation in con-leche's judgments
(`Infer`, `Red`, `DefEq`) as a proof term and hands it to Lean's kernel, which checks it like any other
theorem. The two statements that count are written by hand after it. They are the two conclusions
`ProvedCore.run_accepts` and `ProvedCore.run_blocks_faithful` give for this subject, without their hypothesis
(that the run accepts every item).

They do not say that `ProvedCore.run` accepts the subject: they say what that acceptance was used for.

* **Blocks.** `BlockMatches` says that a block's records agree with the generated block that is stored, the
  recursor's type and rules only after the annotations Lean's kernel consumes are removed from the generated
  ones. No block of this subject consumes one (`BoundedFragmentLink.firstSubject_blocks_exact`).
* **Projections are rewritten by the reader**, outside the kernel: the fragment has none, so the reader replaces
  each `s.i` by an application of the structure's recursor (2 in this subject, in the values of two definitions).
  What is checked here is the terms that result; that each means the projection it replaces is not proved.
* **Nat literals.** The export of this subject has none.
* **`String` is swapped for `Nat`**: the export is a slice of the formalization's compiled Lean code with `String`
  replaced by `Nat`. The cut, the swap, and that the content does not depend on what an atom is are outside Lean.
* That `FirstSubject.decls` is the reading of the export file is checked outside Lean (regeneration and
  round trip, by this project's unpublished build script).

No Mathlib here.
-/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open KernelAcceptance.Producer in
#accept_subject BoundedFragmentLink.FirstSubject.decls

namespace KernelAcceptanceLink

open BoundedFragmentLink

/-- **The first subject passes con-leche's checks.** Its declarations, read as the fragment's
(`toDecls · .accepted`), pass `Fragment.Checks` one after another from the empty environment, at every
level oracle. -/
theorem firstSubject_checks (o : Fragment.LevelOracle) :
    @Fragment.Checks o Fragment.Env.empty
      (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) :=
  KernelAcceptance.Out.listOk0 o

/-- **The records of every inductive block of the first subject agree with the generated block that is
stored**: the block's specification reads off its records, and the records agree with the constants generated
from it on `BlockMatches`'s fields. The recursor's type and rules are compared after the consumed annotations are
removed from the generated ones; no block of this subject has one. -/
theorem firstSubject_blocks :
    ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ FirstSubject.decls →
      ∃ S, ProvedCore.specOfE types ctors recs = .ok S ∧
        ProvedCore.BlockMatches types ctors recs S :=
  KernelAcceptance.Out.listFaith0

end KernelAcceptanceLink
