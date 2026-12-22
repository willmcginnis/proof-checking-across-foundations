import Lake
open Lake DSL

-- proved-core 0.7.0 (2026-12-21): a declaration of one of the names Lean's
-- kernel removes from binder types (outParam, semiOutParam, optParam, autoParam) that is not the identity on its type
-- argument is declined, after its own check: a verdict changes (files 0.6.3 accepted and official Lean rejects). New
-- theorems accepted_annotation_names, run_annotation_names; no existing theorem statement changed.
-- proved-core 0.6.3 (2026-12-21): the escape also covers U+061C, U+200B to U+200F,
-- U+2060 to U+206F and U+FEFF; texts that said more than it does narrowed. No theorem statement changed.
-- Comments and docstrings were corrected the same day.
-- proved-core 0.6.2 (2026-12-21): the report escapes every control character, line separator and most
-- direction characters (ProvedCore/Report.lean); when a projection cannot be rewritten the declarations before it are
-- checked and a reject among them is reported (ProvedCore/CheckFile.lean, new). No theorem statement changed.
-- proved-core 0.6.1 (2026-12-21): docstrings
-- corrected; a literal pin's decline line says when the file declares a name more than once; tests for both
-- recursor forms of a reflexive field with an annotated binder. No theorem statement changed.
-- proved-core 0.6.0 (2026-12-03): a block with a reflexive field is checked
-- (the parity decline removed) and the front door no longer declines it; new test module WidenReflTests.
-- proved-core 0.5.0 (2026-12-03): a recursor is compared up to
-- Lean's consumed binder annotations, each required to be stored as the identity; Nat literals are read as
-- constructor terms by proved-core's own reader layer (ProvedCore/Reader.lean, around the vendored reader,
-- which stays unchanged), and the number each such term denotes is proved (ProvedCore/NatLit.lean); ι by K; the
-- front door no longer declines literals. New test executable proved-core-widen-tests.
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
-- WhitepaperFragment, unchanged). Its inference, reduction, equality and block-check functions return, with each
-- successful answer, the fragment's derivation that justifies it; a rejection or a decline carries none. So a declaration
-- the core accepts satisfies the fragment's checks with no separate theorem. Since 0.3.0 inductive blocks are checked and stored as the fragment's `Decl.ind`

-- with `IndOk`, and ι reduces by the fragment's rules; a block the core declines (a mutual
-- or nested one) is still stored as holes. The reader is the small checker 0.3.2's, at
-- commit 65a990d, copied into vendor/ with its code unchanged (vendor/README.md); it is
-- outside every theorem, and trusted (README.md: the theorems are about the declarations
-- it produces). Separate from checker/ and proof-slice/. 0.3.2: a block's check spends 0.3.2's work budget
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

-- (0.5.0) the tests of what 0.5.0 and 0.6.0 added: annotations, literals and the reader,
-- ι by K, reflexive fields
@[default_target]
lean_exe «proved-core-widen-tests» where
  root := `ProvedCoreTests.WidenTests

-- (0.5.0) the three test groups the executable above imports (an executable's imports must belong to a library);
-- (0.6.0) and the fourth, reflexive fields
lean_lib ProvedCoreWidenTests where
  roots := #[`ProvedCoreTests.WidenAnnTests, `ProvedCoreTests.WidenLitTests, `ProvedCoreTests.WidenKTests,
    `ProvedCoreTests.WidenReflTests]
