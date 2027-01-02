/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of finite-tower-acceptance 0.3.1.
-/
import FiniteTowerAcceptance.RulesBlock

/-!
# The hint for a copy

What the height program says about each constant of the file it wrote. It names the witness in `FiniteTower.Relabels`; no statement mentions it.
-/

namespace FiniteTowerAcceptance

/-- One constant of the new file. -/
structure Copied where
  /-- Its name. -/
  new : Fragment.Name
  /-- The constant of the old file that it is a copy of. -/
  old : Fragment.Name
  /-- The numbers for the old one's level parameters; for a recursor those of its inductive type, without the elimination level. -/
  vals : List Nat
  /-- Is it a recursor that eliminates into any sort? -/
  elim : Bool
  deriving Repr, DecidableEq

end FiniteTowerAcceptance
