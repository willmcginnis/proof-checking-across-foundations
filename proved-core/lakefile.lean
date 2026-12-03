import Lake
open Lake DSL

-- proved-core 0.4.1: con-leche is no longer fetched from GitHub. The part proved-core reaches
-- (the proof fragment's modules it and the vendored small checker import, ConLeche.SetTheory
-- for IndModel/, upstream's package files and LICENSE: 74 files) is copied unchanged from
-- con-leche's commit 4d39834 into vendor/con-leche-fragment-4d39834/ (README.md and SHA256SUMS
-- there) and required below as a local package of the same name, so every module name and
-- import is as before. The vendored small checker's own `require «con-leche» from git` is
-- unchanged; in this build the root's requirement of the same name is the one Lake uses.
-- proved-core 0.4.0 adds ProvedCore/IndModel/: `IndLib` built from any `UnivLib`, `UnivLib`
-- from con-leche's `ConLeche.SetTheory`, and `run_model` restated under each (conditional
-- theorems: neither hypothesis is shown inhabited).
-- proved-core 0.3.3 (2026-11-30): a re-implementation of the small checker 0.3.2's checks,
-- proved by construction against con-leche's proof fragment (whitepaper/Fragment, library
-- WhitepaperFragment, unchanged). Its inference, reduction, equality and block-check
-- functions return, with each successful answer, the fragment's derivation that justifies
-- it; a rejection or a decline carries none. So a declaration the core accepts satisfies
-- the fragment's checks with no separate theorem. Since 0.3.0 inductive blocks are checked and stored as the fragment's `Decl.ind`
-- with `IndOk`, and ι reduces by the fragment's rules; a block the core declines (a mutual
-- or nested one) is still stored as holes. The reader is the small checker 0.3.2's, at
-- commit 65a990d, copied into vendor/ with its code unchanged (vendor/README.md); it is
-- outside every theorem, and trusted (README.md: the theorems are about the declarations
-- it produces). Separate from checker/ and proof-slice/.
-- 0.3.2: a block's check spends 0.3.2's work budget
-- (the specification and the scope walks tick as 0.3.2's do); report lines escape a line
-- break inside a name; the a87db5ac1 vendored copy is retired (only 65a990d remains).
package «proved-core» where

-- con-leche at 4d3983423b57b7aa127118e1677517e5b40b959e: the vendored, unchanged part (until
-- 0.4.0: `from git "https://github.com/leanprover/con-leche" @ "4d3983423b57b7aa127118e1677517e5b40b959e"`).
-- It comes first, so the small checker's requirement of the same name resolves to it.
require «con-leche» from "vendor/con-leche-fragment-4d39834"

-- the small checker 0.3.2 at commit 65a990d (reader, projection rewrite, mutant tool, and the
-- unproved core the verdicts are compared against), its code unchanged
require «small-checker» from "vendor/small-checker-65a990d"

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
