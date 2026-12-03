/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-chain. Test tooling, untrusted. The class-shape gate
(`BoundedChainTests/ShapeGate.lean`, the design record) on the three pairs
(`Fragment.SetLib`, `BoundedChain.SetLibB`), (`Fragment.UnivLib`, `BoundedChain.UnivLibB`),
(`Fragment.IndLib`, `BoundedChain.IndLibB`). Run with `lake env lean BoundedChainTests/ClassShape.lean`
by this project's unpublished build script, which requires the printed lines
`SHAPE-STRUCTURE classes=3 failed=0` and `SHAPE-SUMMARY fields=54 unchanged=42 bounded=12 failed=0`
and the twelve BOUNDED fields of the design. The command below also fails (an error) when the
tally is not that, so the test library's build fails with it.
-/
import BoundedChainTests.ShapeGate

open Lean Meta BoundedChainTests.ShapeGate

#eval show MetaM Unit from do
  let t ← runGate "" realPairs designBounded
  unless t.fields == 54 && t.unchanged == 42 && t.bounded == 12 && t.failed == 0 &&
      t.classes == 3 && t.classFailed == 0 do
    throwError "class-shape gate: classes={t.classes} (failed {t.classFailed}), fields={t.fields} unchanged={t.unchanged} bounded={t.bounded} failed={t.failed}; want classes=3 (failed 0), fields=54 unchanged=42 bounded=12 failed=0"
