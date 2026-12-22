/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.6.0 (2026-12-03). Test tooling, not part of the core.
The runner of the four test groups below.
-/
import ProvedCoreTests.WidenAnnTests
import ProvedCoreTests.WidenLitTests
import ProvedCoreTests.WidenKTests
import ProvedCoreTests.WidenReflTests

/-!
# `proved-core-widen-tests`: the tests of what proved-core 0.5.0 and 0.6.0 added

Four groups, one module each:
annotations (`WidenAnnTests`), literals and the reader (`WidenLitTests`),
ι by K (`WidenKTests`), reflexive fields (`WidenReflTests`, 0.6.0). Each module gives
`cases : List (String × Bool)`, every entry a test name and whether it passed. One line
`TEST <group> <name> pass|FAIL` per case, then one summary line.

Exit code: 0 when every case passes and no group is empty; 1 otherwise (an empty group is a FAIL:
a test list that lost its cases must not read as a pass).
-/

def widenTestsVersion : String := "proved-core-widen-tests 0.2.1 (released 2026-12-21)"

def main : IO UInt32 := do
  IO.println widenTestsVersion
  let groups : List (String × List (String × Bool)) :=
    [("annotations", WidenTests.Ann.cases), ("literals", WidenTests.Lit.cases), ("K", WidenTests.K.cases),
     ("reflexive", WidenTests.Refl.cases)]
  let mut failed : Nat := 0
  let mut total : Nat := 0
  for (g, cs) in groups do
    if cs.isEmpty then
      IO.println s!"TEST {g} (no cases) FAIL: the group is empty"
      failed := failed + 1
    for (n, ok) in cs do
      IO.println s!"TEST {g} {n} {if ok then "pass" else "FAIL"}"
      total := total + 1
      unless ok do failed := failed + 1
  IO.println s!"widen tests: {if failed == 0 then "PASS" else "FAIL"} ({total} cases, {failed} failures)"
  return (if failed == 0 then 0 else 1)
