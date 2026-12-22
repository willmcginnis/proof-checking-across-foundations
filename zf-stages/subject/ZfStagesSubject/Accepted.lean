/- SPDX-License-Identifier: MIT OR Apache-2.0
Part of zf-stages 0.1.0, the package zf-stages/subject/ 0.1.0. Written like
kernel-acceptance/link/KernelAcceptanceLink/FirstSubjectAccepted.lean (0.1.0), which belongs to a package that needs
Mathlib. Both files fill the namespace `KernelAcceptance.Out`: import only one of them in any module. -/
import KernelAcceptance.Run
import BoundedFragmentLink.FirstSubject.Decls

/-!
# The first subject passes the fragment's checks, proved inside Lean

`#accept_subject` runs an untrusted producer (`KernelAcceptance/Produce.lean`): for each declaration of
`FirstSubject.decls` it writes a derivation in con-leche's judgments (`Infer`, `Red`, `DefEq`) as a proof term and hands
it to Lean's kernel, which checks it like any other theorem. The two statements that count are written by hand after it.
-/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open KernelAcceptance.Producer in
#accept_subject BoundedFragmentLink.FirstSubject.decls

namespace ZfStagesSubject

open BoundedFragmentLink

/-- **The first subject passes the fragment's checks**, one declaration after another from the empty environment, at
every level oracle. -/
theorem firstSubject_checks (o : Fragment.LevelOracle) :
    @Fragment.Checks o Fragment.Env.empty
      (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) :=
  KernelAcceptance.Out.listOk0 o

/-- **Every inductive block of the first subject is stored as the block its records describe.** -/
theorem firstSubject_blocks :
    ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ FirstSubject.decls →
      ∃ S, ProvedCore.specOfE types ctors recs = .ok S ∧
        ProvedCore.BlockMatches types ctors recs S :=
  KernelAcceptance.Out.listFaith0

end ZfStagesSubject
