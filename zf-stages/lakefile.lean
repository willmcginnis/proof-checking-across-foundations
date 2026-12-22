import Lake
open Lake DSL

-- zf-stages 0.1.0: milestone U. A set interface whose universes are stages of the
-- cumulative hierarchy (no inaccessible, no choice, no replacement), and
-- con-leche's fragment proof (whitepaper/Fragment at 4d39834), edited to need no more than that, for input of the
-- shape that ZfStages/Shape.lean defines. Started from bounded-fragment/ (itself an edited copy).
-- Every judgment (syntax, levels, environments, Red/DefEq/Infer, Decl, Checks) is imported from the unchanged
-- vendored copy, never copied. This project builds it inside throwaway
-- containers. No Mathlib here: the first subject is the package subject/, the ZFSet instance the package link/.
package «zf-stages» where

require «con-leche» from "../proved-core/vendor/con-leche-fragment-4d39834"

@[default_target]
lean_lib ZfStages where
  globs := #[.submodules `ZfStages]
  allowNonModules := true

lean_lib ZfStagesTests where
  globs := #[.submodules `ZfStagesTests]
  allowNonModules := true
