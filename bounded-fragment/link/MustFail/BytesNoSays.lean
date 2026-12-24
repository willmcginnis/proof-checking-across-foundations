-- SPDX-License-Identifier: MIT OR Apache-2.0
-- bounded-fragment link negative control BytesNoSays: the twin (…Twin.lean) compiles; the must-fail file fails.
-- Part of the link package bounded-fragment/link/ 0.10.0.
-- The theorem about the bytes of a file with "the declarations are what the records say" taken out of the yes. That what the theorem would then say is false is
-- proved in BoundedFragmentLinkTests/Bytes.lean (`without_says_false`), and that is what carries the weight. The span shows that `verifyBytes_yes` does not
-- take what is left for its hypothesis: the two files differ in the one line of `Yes`.
-- EXPECT: mismatch
-- EXPECT: verifyBytes_yes
import BoundedFragmentLink.Bytes
import BoundedFragmentLinkTests.Bytes

namespace BoundedFragmentLinkMustFail.BytesNoSays

open ProvedCore BoundedFragmentLink

#check @BoundedFragmentLinkTests.Bytes.without_says_false

set_option linter.unusedVariables false

-- MUST-FAIL-BEGIN
abbrev Yes (bytes : ByteArray) (budget N : Nat) : Prop := ∃ (f : ExportFile.File) (recs : List Rec), f.bytes = bytes ∧ f.inOrder = true ∧ (checkDecls recs budget).bound? = some N
theorem cand (bytes : ByteArray) (budget N : Nat) (h : Yes bytes budget N) :
    ∃ f : ExportFile.File, f.bytes = bytes := let ⟨f, _, hb, _⟩ := verifyBytes_yes bytes budget N h; ⟨f, hb⟩
-- MUST-FAIL-END

end BoundedFragmentLinkMustFail.BytesNoSays
