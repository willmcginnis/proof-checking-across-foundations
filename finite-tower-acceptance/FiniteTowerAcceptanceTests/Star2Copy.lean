/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of finite-tower-acceptance 0.3.1. The first slice of Principia as a copy of itself.
-/
import KernelAcceptance.ReadFile
import FiniteTowerAcceptance.Copy

/-!
# ✱2·01 to ✱2·08 of the first subject, a copy of itself

The slice has no level parameters but those of its recursors, so it is a copy of itself. The file `star2-first-eight.copies.json` is the hint.
-/

set_option maxRecDepth 100000
#read_file "files/star2-first-eight.ndjson" into FiniteTowerAcceptance.Star2CopyFile
#read_copies "files/star2-first-eight.copies.json" into FiniteTowerAcceptance.Star2CopyFile.copies

namespace FiniteTowerAcceptance.Star2Copy
#tower_copies Star2CopyFile.decls Star2CopyFile.decls by Star2CopyFile.copies into Out
theorem star2_relabels : FiniteTower.Relabels (fileOf Star2CopyFile.decls) (fileOf Star2CopyFile.decls) := Out.relabels
#print axioms star2_relabels
end FiniteTowerAcceptance.Star2Copy
