/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: `Contains` speaks of con-leche's five relations, Rules.lean of its proof fragment at con-leche 4d39834, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche, constructor by constructor.)
Parts of this file restate con-leche's text.
Part of bounded-fragment. New: con-leche's rules are contained in the rules with structure eta.
-/
import BoundedFragment.Eta.OfFragment
import BoundedFragment.Eta.SoundStatement

/-!
# con-leche's rules are contained in the rules with structure eta

The claim `Contains`, from the five theorems of Eta/OfFragment.lean.
-/

namespace BoundedFragment.Eta

/-- **con-leche's five relations are contained in the relations with structure eta.** -/
theorem contains : Contains := fun _ =>
  ⟨red_of_fragment, defeq_of_fragment, defeqLams_of_fragment, defeqIn_of_fragment, infer_of_fragment⟩

end BoundedFragment.Eta
