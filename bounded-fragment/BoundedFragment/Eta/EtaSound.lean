/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: the proof follows con-leche's `red_sound`, `defeq_sound`, `defeqLams_sound`, `defeqIn_sound` and `infer_sound`, Sound.lean of its proof fragment at con-leche 4d39834, Apache-2.0, a copy in
bounded-fragment/LICENSE-con-leche, modified: in their bounded form (BoundedFragment/Sound.lean), for the rules with structure eta.)
Parts of this file restate con-leche's text.
New in bounded-fragment. The proof of `EtaSoundStatement`: `contains` (EtaSoundProof/Contains.lean) and `soundClaims` (EtaSoundProof/Sound.lean). That inference and reduction by these rules stay
within the bound is `red_below`, `red_belowTy` and `infer_belowTy` (EtaSoundProof/Within.lean).
-/
import BoundedFragment.Eta.SoundStatement
import BoundedFragment.Eta.EtaSoundProof.Contains
import BoundedFragment.Eta.EtaSoundProof.Sound

namespace BoundedFragment.Eta

universe u

/-- **The rules with structure eta contain con-leche's, and are sound in every model**, given `ExpandStatement` and `ProjectorsBelowStatement`. -/
theorem etaSound : EtaSoundStatement.{u} := fun h₉ h₁₃ => ⟨contains, soundClaims h₉ h₁₃⟩

end BoundedFragment.Eta
