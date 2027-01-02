/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of finite-tower-acceptance 0.3.1. The first slice of Principia that the producer has to do.
-/
import KernelAcceptance.ReadFile
import FiniteTowerAcceptance.Run

/-!
# ✱2·01 to ✱2·08 of the first subject, 20 records

The file is a slice of the first subject (strings read as numbers) with its own numbers in the sorts, as Lean wrote them. It uses no recursor beyond the types of
its three.
-/

set_option maxRecDepth 100000
#read_file "files/star2-first-eight.ndjson" into FiniteTowerAcceptance.Star2File

namespace FiniteTowerAcceptance.Star2
open FiniteTower (TowerChecks)

def W : Setting := ⟨4, [("Nat.rec", [0]), ("PM.F.rec", [0]), ("PM.Thm.rec", [0])]⟩
#tower_accept Star2File.decls setting W into Out
theorem star2_accepted : ∀ o, @TowerChecks o 4 (elimsOf [("Nat.rec", [0]), ("PM.F.rec", [0]), ("PM.Thm.rec", [0])]) (fileOf Star2File.decls) :=
  ListOk.tower 4 _ Star2File.decls Out.listOk0
#print axioms star2_accepted

end FiniteTowerAcceptance.Star2
