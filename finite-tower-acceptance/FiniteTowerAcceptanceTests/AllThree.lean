/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of finite-tower-acceptance 0.3.1. The three files of Principia can be imported together: each keeps what the programs store under a name of its own.
Needs the three modules built.
-/
import FiniteTowerAcceptanceFiles.Star1To5
import FiniteTowerAcceptanceFiles.Star1To5Numbers
import FiniteTowerAcceptanceFiles.Star1To5Strings

namespace FiniteTowerAcceptanceTests.AllThree
open FiniteTowerAcceptance FiniteTower

theorem together : (∀ o, @TowerChecks o 2 (elimsOf Star1To5.elims) (fileOf Star1To5.File.decls)) ∧
    (∀ o, @TowerChecks o 5 (elimsOf Star1To5Numbers.elims) (fileOf Star1To5Numbers.New.decls)) ∧
    ∀ o, @TowerChecks o 5 (elimsOf Star1To5Strings.elims) (fileOf Star1To5Strings.New.decls) :=
  ⟨Star1To5.accepted, Star1To5Numbers.accepted, Star1To5Strings.accepted⟩

#print axioms together

end FiniteTowerAcceptanceTests.AllThree
