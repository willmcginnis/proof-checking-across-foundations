import Lake
open Lake DSL

-- proved-core 0.2.0 (2026-11-29): a re-implementation of checker 0.2.0's definition and
-- theorem checks, proved by construction against con-leche's proof fragment
-- (whitepaper/Fragment, library WhitepaperFragment, imported unchanged). Its inference, reduction and equality
-- functions return, with each successful answer, the fragment's derivation that justifies
-- it; a rejection or a decline carries none. So a declaration the core accepts satisfies
-- the fragment's checks with no separate theorem. Inductive blocks are holes (assumptions).
-- The reader is the small checker's, at commit a87db5ac1, copied into vendor/ with its code
-- unchanged (vendor/README.md); it is outside every theorem, and trusted (README.md: the
-- theorems are about the declarations it produces). Separate from checker/ and proof-slice/.
package «proved-core» where

require «con-leche» from git
  "https://github.com/leanprover/con-leche" @ "4d3983423b57b7aa127118e1677517e5b40b959e"

-- the small checker at commit a87db5ac1 (reader, projection rewrite, mutant tool, and the
-- unproved core the verdicts are compared against), its code unchanged
require «small-checker» from "vendor/small-checker-a87db5ac1"

@[default_target]
lean_lib ProvedCore where

-- the command line: the vendored reader, then the proved core
@[default_target]
lean_exe «proved-core» where
  root := `ProvedCoreMain

-- unit tests of the proved core's level procedure and term operations
@[default_target]
lean_exe «proved-core-tests» where
  root := `ProvedCoreTests.UnitTests
