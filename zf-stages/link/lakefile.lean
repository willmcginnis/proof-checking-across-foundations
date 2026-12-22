import Lake
open Lake DSL

-- zf-stages-link 0.1.0: milestone U. The part of zf-stages that needs Mathlib: the intended structure of
-- `ZfStages.IndLib` (../ZfStages/Stages.lean) as a set of Mathlib's `ZFSet.{0}`, the members of V_(ω³), with every
-- law proved (`ZfStagesLink/StageSetBase.lean`, `ZfStagesLink/StageSet.lean`), and the controls that show the
-- interface is weaker than con-leche's (`ZfStagesLinkTests/StageSetControls.lean`). The first subject's
-- closed theorems at that structure are `ZfStagesLink/FirstSubjectStageSet.lean`, a target of their own.
--
-- This project builds it inside throwaway containers, with its unpublished build script.
package «zf-stages-link» where

-- Mathlib first (Lake resolves a shared transitive dependency to the first pin it meets), at the rev bounded-chain
-- pins: tag v4.36.0 = fc4f59e, built from source in this project's own runs.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

-- con-leche's proof fragment, the unchanged vendored copy, by path (read only); before the package that also
-- requires it. Used by the controls alone (the unrestricted product law is quoted from its class).
require «con-leche» from "../../proved-core/vendor/con-leche-fragment-4d39834"

-- the interface, its parent directory
require «zf-stages» from ".."

-- the first subject's closed theorems over any structure with the interface (no Mathlib); it brings proved-core and
-- kernel-acceptance, whose con-leche requirement resolves to the pin above, as in bounded-fragment/link/
require «zf-stages-subject» from "../subject"

@[default_target]
lean_lib ZfStagesLink where
  globs := #[.one `ZfStagesLink.StageSetBase, .one `ZfStagesLink.StageSet]
  -- classic files (no `module` header), as in bounded-chain/ and zf-stages/
  allowNonModules := true

-- The first subject at V := StageSet: apart, so that the instance builds without the subject package
lean_lib ZfStagesLinkSubject where
  roots := #[`ZfStagesLink.FirstSubjectStageSet]
  allowNonModules := true

lean_lib ZfStagesLinkTests where
  globs := #[.submodules `ZfStagesLinkTests]
  allowNonModules := true
