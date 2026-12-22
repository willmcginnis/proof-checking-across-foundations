import Lake
open Lake DSL

-- zf-stages-subject 0.1.0: milestone U, the first subject's end theorems over ANY
-- structure with the stage interface (`[ZfStages.IndLib V]`). No Mathlib: the ZFSet instance is the package ../link/.
-- This project builds it inside throwaway containers, with its unpublished
-- build script.
package «zf-stages-subject» where

-- con-leche's proof fragment, the unchanged vendored copy, first, so that the requirements of the same name below
-- (the small checker's `from git` one included) resolve to it
require «con-leche» from "../../proved-core/vendor/con-leche-fragment-4d39834"

require «zf-stages» from ".."

-- proved-core (run, toDecls, run_accepts) and, through it, the vendored small checker's reader
require «proved-core» from "../../proved-core"

-- derivations of the fragment's judgments for the first subject, checked by the kernel (`#accept_subject`)
require «kernel-acceptance» from "../../kernel-acceptance"

-- The first subject's declarations as a Lean term, read from bounded-fragment/link/ UNCHANGED, never copied: this one
-- module only, which imports nothing but the vendored reader's `Checker.Translate`.
lean_lib FirstSubjectDecls where
  srcDir := "../../bounded-fragment/link"
  roots := #[`BoundedFragmentLink.FirstSubject.Decls]
  allowNonModules := true

@[default_target]
lean_lib ZfStagesSubject where
  globs := #[.submodules `ZfStagesSubject]
  allowNonModules := true

@[default_target]
lean_lib ZfStagesSubjectTests where
  globs := #[.submodules `ZfStagesSubjectTests]
  allowNonModules := true
