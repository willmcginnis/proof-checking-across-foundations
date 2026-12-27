import Lake
open Lake DSL

-- zf-wider 0.4.1: zf-stages' theorem for a wider condition on the declarations: `ZfStages.Wider.model_exists`, `declsShapeB`. It imports
-- zf-stages, whose files stay as they are, and has its own version of the part that speaks of the condition. subject/: the 188 propositions of ✱2 to ✱5; link/: at the members of V_(ω³), with Mathlib.
-- 0.4.1: `DeclsShape` names the lists a file ends with, and the last theorem about closed terms speaks of those. 0.4.0: the check, the 188.
-- 0.3.0: a block's family, the growing list, the installation. 0.2.0: the condition on declarations; the induction over the checker's rules. 0.1.0: the condition, and the theorems `syntax_kept`, `pi_in_stage` and `proof_fields`.
package «zf-wider» where

require «con-leche» from "../proved-core/vendor/con-leche-fragment-4d39834"

require «zf-stages» from "../zf-stages"

@[default_target]
lean_lib ZfWider where
  globs := #[.submodules `ZfWider]
  allowNonModules := true

lean_lib ZfWiderTests where
  globs := #[.submodules `ZfWiderTests]
  allowNonModules := true
