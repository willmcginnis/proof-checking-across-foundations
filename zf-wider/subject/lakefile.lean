import Lake
open Lake DSL

-- zf-wider-subject 0.1.0: the 188 propositions of ✱2 to ✱5 of release 16.0.0 of the Principia formalization, strings kept, with all they use
-- (659 records), over any structure with zf-stages' laws. No Mathlib. The export, cut from the release's, is in export/, packed; it is unpacked beside itself
-- before a build. This project builds it inside throwaway containers.
package «zf-wider-subject» where

-- con-leche's proof fragment, the unchanged vendored copy, first, so that the requirements of the same name below resolve to it
require «con-leche» from "../../proved-core/vendor/con-leche-fragment-4d39834"

require «zf-wider» from ".."

-- the words in which zf-stages/subject/ says what a model gives (TypesHaveValues, BodiesHaveValues), unchanged
require «zf-stages-subject» from "../../zf-stages/subject"

-- the reader of exports, and `toDecls`
require «proved-core» from "../../proved-core"

-- derivations of the fragment's judgments, written by an untrusted producer and checked by the kernel
require «kernel-acceptance» from "../../kernel-acceptance"

@[default_target]
lean_lib ZfWiderSubject where
  globs := #[.submodules `ZfWiderSubject]
  allowNonModules := true

lean_lib ZfWiderSubjectTests where
  globs := #[.submodules `ZfWiderSubjectTests]
  allowNonModules := true

-- the condition asked of any export, by compiled code, record by record; and the shortest lists that a greedy search finds. Untrusted, a help
lean_exe «wider-verdicts» where
  root := `WiderVerdicts
