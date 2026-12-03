import Lake
open Lake DSL

-- proved-core-bridge-mathlib 0.1.0. A separate Lake package (not part of
-- the proved core's build, which never depends on Mathlib) proving `run_model` with its library
-- hypothesis replaced by Carneiro's `OmegaInaccessibles` (ω strongly inaccessible cardinals),
-- through con-leche's bridge `ConLecheBridge.setTheoryOfCarneiro` (Apache-2.0), required
-- unchanged from git at the pinned commit. It depends on Mathlib (../README.md).
package «proved-core-bridge-mathlib» where

-- TWO «con-leche» SOURCES. The proved core (since 0.4.1) requires «con-leche» from its vendored
-- copy, ../vendor/con-leche-fragment-4d39834 (files of commit 4d39834, unchanged); the bridge
-- requires it by `path = "../.."`, i.e. the root of the bridge's own clone of con-leche, which
-- Lake checks out at the same commit 4d39834. Measured with Lake 5.0.0 (Lean 4.36.0): the
-- manifest has ONE «con-leche», the bridge's path entry (the clone's root at 4d39834, no
-- modified tracked files). So in this package's build the fragment comes from that clone, not
-- from the vendored copy; the two hold the same files of the same commit. (With proved core
-- 0.4.0, which required «con-leche» from git, two runs with the requires below in this order
-- and in the reverse order gave the same single entry.)

-- Mathlib first, as con-leche's bridge lakefile does (Lake resolves a shared transitive
-- dependency to the first pin it meets), at the rev the bridge pins (its lake-manifest.json:
-- tag v4.36.0 = fc4f59e); set MATHLIB_NO_CACHE_ON_UPDATE=1 to build it from source
require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"

-- the proved core, by path
require «proved-core» from ".."

-- con-leche's bridge package, unchanged, from git at the pinned commit
require «con-leche-bridge-lean4lean-model» from git
  "https://github.com/leanprover/con-leche" @ "4d3983423b57b7aa127118e1677517e5b40b959e" / "bridge/lean4lean-model"

@[default_target]
lean_lib BridgeMathlib where
  -- the file is classic (no `module` header), as the bridge's; Mathlib declares itself designed
  -- for the module system, and this is Lake's opt-out for an importer (the bridge's lakefile.toml
  -- sets the same)
  allowNonModules := true
