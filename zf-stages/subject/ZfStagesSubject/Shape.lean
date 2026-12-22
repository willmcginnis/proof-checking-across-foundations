/- SPDX-License-Identifier: MIT OR Apache-2.0
Part of zf-stages 0.1.0, the package zf-stages/subject/ 0.1.0. New (not a copy). -/
import ProvedCore.EndToEnd
import ZfStages.Shape
import BoundedFragmentLink.FirstSubject.Decls

/-!
# The first subject has the shape

`declsShapeB` (`ZfStages/Shape.lean`) evaluated by the kernel on the declarations the proved core checks: the first
subject as the reader gives it (`FirstSubject.decls`), translated by `ProvedCore.toDecls · .accepted`, so with
projections already rewritten. True means: every `∀` in value position has a constant body, no stored rule carries an
instantiation, and in every block whose sort is not literally `Prop` every ordinary field's type may stand as a value and mentions no earlier field, and no recursive field is a function.

Nothing in Lean says that `FirstSubject.decls` is the reading of the subject's file; that is checked outside
(`bounded-fragment/link/BoundedFragmentLink/EndToEnd.lean`, "What is checked outside the kernel").
Controls, on which the same evaluation says `false`: `ZfStagesSubjectTests/ShapeControls.lean`.
-/

namespace ZfStagesSubject

open BoundedFragmentLink

set_option maxHeartbeats 0 in
/-- **The first subject has the shape**, by kernel evaluation. -/
theorem firstSubject_shape :
    ZfStages.declsShapeB (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) = true := by
  decide +kernel

end ZfStagesSubject
