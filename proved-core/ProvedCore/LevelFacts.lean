/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.1.0 (2026-11-29).
-/
import ProvedCore.LevelSound

/-!
# What the core uses of the level procedure

The two facts the core's derivations need, read off `LevelSound.lean`:
a `true` of our `eq` is the oracle premise `LevelOracle.eq u v = true`
of `DefEq.sort`, `DefEq.proofIrrel` and `ThmOk`, at every oracle; a
`true` of our `eqList` is `Level.eqList` of `DefEq.const`.
-/

namespace ProvedCore.LevelFacts

open Fragment

theorem oracle_eq [LevelOracle] {a b : Level} (h : ProvedCore.Level.eq a b = true) :
    LevelOracle.eq a b = true :=
  ProvedCore.Level.oracle_eq h

theorem eqList_oracle [LevelOracle] {as bs : List Level} (h : ProvedCore.Level.eqList as bs = true) :
    Fragment.Level.eqList as bs = true :=
  ProvedCore.Level.eqList_oracle h

end ProvedCore.LevelFacts
