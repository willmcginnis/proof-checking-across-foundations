-- SPDX-License-Identifier: MIT OR Apache-2.0
-- bounded-fragment link negative control EveryFileDegenerate: the twin (…Twin.lean) compiles; the must-fail file fails.
-- New (not a copy); part of the link package bounded-fragment/link/, run by this project's unpublished build script.
-- A construction that refuted 0.5.0's statement: a file with the theorem `∀ P : Two → Prop, P Two.a → P Two.b`, and a model that reads `Two.a` and
-- `Two.b` as one element. It proves all that 0.5.0's `Good` said (`OldGood`, BoundedFragmentLinkTests/EveryFileDegenerate.lean).
-- Outside the marked span both files prove that the present `Good` is FALSE of that file (`not_good`). In the span, `cand` offers
-- the old construction. The twin claims `OldGood`, and compiles; the must-fail file differs in that one line, where it claims the
-- present `Good`.
-- What the span shows: that the old construction does not have the present statement for its type. It would not have it if that statement
-- were true either. What carries the weight is `not_good_3`, a theorem in both files.
-- EXPECT: mismatch
-- EXPECT: old_good_of_refutable
import BoundedFragmentLinkTests.EveryFileDegenerate

namespace BoundedFragmentLinkMustFail.EveryFileDegenerate

open BoundedFragmentLink BoundedFragmentLinkTests.EveryFileDegenerate

/-- The present statement is false of the file. -/
theorem not_good_3 : ¬ Good 3 ZFSet.{3} decls := not_good 3 ZFSet.{3}

-- MUST-FAIL-BEGIN
abbrev Claim : Prop := OldGood 3 ZFSet.{3} decls 1000
theorem cand : Claim := old_good_of_refutable 3 ZFSet.{3} (by decide)
-- MUST-FAIL-END

end BoundedFragmentLinkMustFail.EveryFileDegenerate
