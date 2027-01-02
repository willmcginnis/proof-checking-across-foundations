import Lake
open Lake DSL

-- finite-tower-acceptance 0.3.1: proofs, written by an untrusted producer and checked by Lean's kernel, that a file is accepted within N levels of
-- types (finite-tower's `TowerChecks`). kernel-acceptance's lemmas about terms and environments are imported, never changed.
package «finite-tower-acceptance» where

-- the vendored fragment first, so every requirement of the same name resolves to it (as in proved-core)
require «con-leche» from "../proved-core/vendor/con-leche-fragment-4d39834"
require «proved-core» from "../proved-core"
require «kernel-acceptance» from "../kernel-acceptance"
require «finite-tower» from "../finite-tower"

@[default_target]
lean_lib FiniteTowerAcceptance where
  globs := #[.submodules `FiniteTowerAcceptance]
  allowNonModules := true

-- the given tests of the producer: files with their theorems, and controls
lean_lib FiniteTowerAcceptanceTests where
  globs := #[.submodules `FiniteTowerAcceptanceTests]
  allowNonModules := true

-- files of the Principia formalization, with the theorems about them (`lake build FiniteTowerAcceptanceFiles`)
lean_lib FiniteTowerAcceptanceFiles where
  globs := #[.submodules `FiniteTowerAcceptanceFiles]
  allowNonModules := true
