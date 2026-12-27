import Lake
open Lake DSL

-- zf-wider-link 0.1.0: the theorems about the 188 propositions (../subject/) at zf-stages' own structure, the members of V_(ω³) in Mathlib's `ZFSet.{0}`
-- (zf-stages/link/ZfStagesLink/StageSet.lean, unchanged). The part that needs Mathlib. This project builds it inside throwaway containers.
package «zf-wider-link» where

-- Mathlib first, at the revision zf-stages/link/ pins
require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

require «con-leche» from "../../proved-core/vendor/con-leche-fragment-4d39834"

require «zf-stages-link» from "../../zf-stages/link"

require «zf-wider-subject» from "../subject"

@[default_target]
lean_lib ZfWiderLink where
  globs := #[.submodules `ZfWiderLink]
  allowNonModules := true
