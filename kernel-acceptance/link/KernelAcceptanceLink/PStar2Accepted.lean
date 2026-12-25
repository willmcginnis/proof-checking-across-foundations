/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptance.Run
import BoundedFragmentLink.PStar2.Decls

/-!
# The chapter ✱2 of the Principia formalization passes con-leche's judgments, checked by Lean's kernel

`BoundedFragmentLink.PStar2.decls` (401 records, 496 constants) is the closure of the 67 propositions of ✱2 in release 11.0.0 of the Principia
formalization (commit 8d0f35b), as our reader reads that part of the export: the formalization's own declarations, nothing swapped (three of the four older files have `String` swapped for `Nat`).
As `Star9Accepted.lean` for that subject: the untrusted producer writes a derivation for every record, and Lean's kernel checks each.
Of the file's records none is an axiom or a quotient constant.

No Mathlib here.
-/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open KernelAcceptance.Producer in
#accept_subject BoundedFragmentLink.PStar2.decls into KernelAcceptance.OutPStar2

namespace KernelAcceptanceLink

open BoundedFragmentLink

/-- **✱2 with all it uses passes con-leche's checks**, one record after another from the empty environment, at every level oracle. -/
theorem pstar2_checks (o : Fragment.LevelOracle) :
    @Fragment.Checks o Fragment.Env.empty (PStar2.decls.flatMap fun d => ProvedCore.toDecls d .accepted) :=
  KernelAcceptance.OutPStar2.listOk0 o

/-- **The records of every inductive block of the file agree with the generated block that is stored**, on `BlockMatches`'s fields. -/
theorem pstar2_blocks :
    ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ PStar2.decls →
      ∃ S, ProvedCore.specOfE types ctors recs = .ok S ∧ ProvedCore.BlockMatches types ctors recs S :=
  KernelAcceptance.OutPStar2.listFaith0

end KernelAcceptanceLink
