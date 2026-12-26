import Lake
open Lake DSL

-- kernel-acceptance 0.5.0 (0.5.0: a file of declarations alone read as such a list too (ReadFile.lean), controls on one record of a stored file (RunFile.lean); no rule changed; 0.4.1: builds over proved-core 0.15.0 and later; 0.4.0: whole files in several modules, axioms, numbers, η):
-- derivations of con-leche's fragment judgments (Infer, Red, DefEq) for the subjects' declarations,
-- written by an untrusted producer at elaboration time and checked by Lean's kernel. This project builds it inside
-- throwaway containers.
package «kernel-acceptance» where

-- the vendored fragment first, so every requirement of the same name resolves to it (as in proved-core)
require «con-leche» from "../proved-core/vendor/con-leche-fragment-4d39834"
require «proved-core» from "../proved-core"

@[default_target]
lean_lib KernelAcceptance where
  globs := #[.submodules `KernelAcceptance]
  allowNonModules := true
