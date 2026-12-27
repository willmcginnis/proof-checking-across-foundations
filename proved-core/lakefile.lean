import Lake
open Lake DSL

-- proved-core 0.19.0 (2026-12-26): the search alone. Three causes for which proofs of Lean's own library ran out of the budget or of depth: one term typed and reduced again in contexts that differ in variables it does not speak of
-- (Thin.lean, by the theorems of RenameRules.lean); proofs of one proposition unfolded before the core asked whether they are proofs, and failed comparisons asked again (Guess.lean, `NeqE`); numbers taken apart one `Nat.succ` at a time, and eight of the kernel's operations unfolded (NumDrop.lean, Numbers/More.lean).
-- Every step still comes with its derivation by the same rules. No statement about a yes changed. The theorems on the eight operations hold with structure eta too now.
-- proved-core 0.18.0 (2026-12-25): `verify` takes opaque constants. The record `opaque c : T := v` says `def c : T := v` (ExportFile.lean, one clause more in `DeclSays`, for records that said nothing before), and the check hides `v` from all later declarations (Hidden.lean,
-- HiddenFile.lean, EtaFile.lean); that it did is a theorem of its own, `BoundedFragmentLink.verifyBytes_hides`, told together with `verifyBytes_means`. An opaque constant that Lean's kernel knows by name, or that such a constant is made of, makes `verify` decline (OpaqueNames.lean).
-- Three theorems about a yes have another text: `verifyBytes_operations`, which is weaker by itself (KernelOps.lean: `verifyBytes_operations_noneOpaque` is the old one, for a file without opaque constants), `verifyBytes_found` and `verifyBytes_read`. And a cost that no budget saw is gone: before each question about numbers the compiled core wrote out its whole context as con-leche's terms, as trees (`Numbers.Step`, Numbers/Eval.lean).
-- proved-core 0.17.0 (2026-12-25): the reader's search for a projection's type remembers what it found (ProjWork.lean): the same declarations, term for term, for less of the budget, so files with projections out of projections are read that were declined.
-- No statement changed.
-- proved-core 0.16.0 (2026-12-24): after a yes `verify` asks two things more, on which the yes does not depend, and prints a line for each: whether the file's projections are written with the levels that are found for them (`sparing?`, SparingTest.lean), so that no
-- other accepted reading of the bytes covers more; and whether the operations that Lean's kernel computes by name compute by con-leche's rules (`operationsCompute`, KernelOps.lean). No yes and no bound changed.
-- proved-core 0.15.0 (2026-12-24): structure eta. The core works with con-leche's rules behind a switch (Switch/): off, they are con-leche's, and every statement there was holds as it stood; on, `Red.etaStruct` is there too, whose
-- soundness is proved in bounded-fragment/BoundedFragment/Eta/. `verify` may look a second time, with the switch on, at a file that con-leche's rules do not settle (`mayPass`, EtaFile.lean, says when); such a yes is told apart: `boundEta?`, the first line, a line with the names.
-- Beside it: the loop for a file with axioms holds no old state (`goAFast`, `goA_eq`); two sorts of large levels are compared with a memory of their stored parts where a block's specification is read (`sameLevel`), which the names test does without a budget.
-- proved-core 0.14.4 (2026-12-24): four crafted files that `verify` was slow on: the constants that Lean's kernel knows by name are looked at last, and only when all else says yes; the run's lists are not copied for each declaration, nor, in a file of declarations alone, its table of constants (a file with axioms goes through `goA`, which still holds the state before). No answer and no statement changed.
-- proved-core 0.14.3 (2026-12-24): the reader's budget for the projections of a file grows with `--budget` (half of it; 10,000,000 at the usual one, as before), and the decline says so. No statement changed.
-- proved-core 0.14.2 (2026-12-24): words alone; the theorem about the lines of a yes says that the lists are equal.
-- proved-core 0.14.1 (2026-12-24): `Bool.true` too, which Lean's kernel compares by its name alone, without its universe levels; the lines of a yes with a bound, an axiom or a theorem are proved to be the only ones.
-- proved-core 0.14.0 (2026-12-24): each constant that Lean's kernel computes with by its name alone has to be Lean's own, with a proof, by the library of Lean 4.34.1 or 4.36.0 (KernelNames.lean, in the place of LiteralBasis.lean); `verify` asks no literal pins; exit codes proved.
-- proved-core 0.13.0 (2026-12-24): numbers and strings of every size need Lean's own constants, with a proof (LiteralBasis.lean, over two export files as texts); `verify` says what a yes is not about: Lean's own kernel.
-- proved-core 0.12.1 (2026-12-23): a projection's function has exactly the binders of the recursor's premise; the structure it names is the checked block; numbers above 256 need Lean's arithmetic, proved.
-- proved-core 0.12.0 (2026-12-23): `verify` answers for the bytes of the file (`verifyBytes`, VerifyBytes.lean): what a file says is the short ExportFile.lean, the declarations are made
-- from its records with proofs, and a file not written as lean4export 3.1.0 writes gets no yes. `check` still reads with Reader.lean.
-- proved-core 0.11.2 (2026-12-23): what `verify` prints: the last declaration of a file that ends with the quotient records; a rejected axiom before a declined one.
-- proved-core 0.11.1 (2026-12-23, not published): quotient records in the two orders nanoda takes alone; the yes names the two constants the core adds.
-- proved-core 0.11.0 (2026-12-23, not published): and a file with Lean's quotient constants, `Quot.sound` and `Classical.choice` (AxiomFile.lean, AxiomReader.lean, AuxFree.lean). The core
-- computes with `Quot.lift` by the rules it had. `check` declines such a file as before; nothing changed for a file without axioms and quotient constants.
-- proved-core 0.10.0 (2026-12-23, not published): `verify` takes a file with Lean's own `propext` and names it (AxiomFile.lean, AxiomReader.lean). `check` declines it as before.
-- proved-core 0.9.3 (2026-12-23): two charges that cost a valid file its yes at the usual budget are gone or smaller; two walks go over stored parts, or come after
-- the caps. No statement about the run changed.
-- proved-core 0.9.2 (2026-12-23): Nat.zero and Nat.succ count as different only when they are Lean's own; two stuck sides are compared as
-- proofs; four valid blocks are declined, not rejected; lists of levels, constructors, fields and names are charged. No statement about the run changed.
-- proved-core 0.9.1 (2026-12-23): the reader alone. Projections out of recursive structures (Rewrite.lean, in place of DepProj.lean), lone
-- surrogates, Lean's own exports in any order, and what a file may cost before the core starts (ReaderScan.lean). New executable proved-core-reader-passes (measurement).
-- proved-core 0.9.0 (2026-12-23): arithmetic on numerals of any size by con-leche's rules
-- (Numbers/, NumStep.lean), where the stored Nat and operations have what the theorems ask; string literals (StrLit.lean, StrPin.lean) and dependent projections (DepProj.lean) in the reader. More
-- files are accepted, and more false equations of large numbers rejected. No statement about the run changed.
-- proved-core 0.8.2 (2026-12-23): levels with a hash and a size (LevelShare.lean); parameters looked up in tables, lists
-- charged; an η capped only where another attempt follows, and no budget failure kept as an answer; the level check of `verify` by
-- stored parts, on a budget of 20,000,000 steps (LevelSearch.lean, `checkFile_eq`). No statement about the run changed.
-- proved-core 0.8.1 (2026-12-22): levels walked by their stored parts and charged where they are
-- compared (LevelShare.lean); two large equal terms compared part by stored part; every result of a replacement shared; the
-- scope test of a hole on the core's terms; the arguments of a spine at one depth; an η that is only tried has 1000 ticks.
-- No statement about the run changed.
-- proved-core 0.8.0 (2026-12-22): own terms with a hash and a variable reach (Tm.lean), tables
-- whose entries carry their derivations (Memo.lean), several variables replaced in one walk (Subst.lean), answers kept for the part of the context a term reaches (Weaken.lean), η. con-leche's
-- vendored part unchanged. More files are accepted; no
-- statement about the run changed.
-- proved-core 0.7.6 (2026-12-23): the yes of `verify` says closed terms where it speaks of different values in the model, and its example of a
-- false equation is `Nat.zero = Nat.succ Nat.zero`. Two printed clauses and comments; `checkFile`, the core and `check` are unchanged.
-- proved-core 0.7.5 (2026-12-23): the yes of `verify` says that terms of different constructors have different values in the model
-- when they are within the bound, as the theorem does. One printed sentence and comments; `checkFile`, the core and `check` are unchanged.
-- proved-core 0.7.4 (2026-12-22): `verify` reads the header line as JSON and takes the
-- format version at `meta.format.version` alone (a header that only looked like the known one is declined now); its yes says
-- that the constructors it speaks of are those of a type that is never a proposition. `checkFile`, the core and `check` are unchanged.
-- proved-core 0.7.3 (2026-12-22): the yes of `verify` names the file's equality types
-- (new `equalityTypes` in ProvedCore/EveryFile.lean, by shape and not by name) and says at which level values the model is.
-- `checkFile`, the core and `check` are unchanged, and so is every verdict.
-- proved-core 0.7.2 (2026-12-22): `verify` refuses an empty file, declines a header
-- with another format version, prints the number of theorems and the last declaration, and with `--list` the theorems;
-- `emptyTypes` takes every inductive type without a constructor. `checkFile`, the core and `check` are unchanged.
-- proved-core 0.7.1 (2026-12-22): the command `verify`, over the new
-- ProvedCore/EveryFile.lean (`checkFile`: the core accepts every declaration and the file's universe levels stay below a
-- bound), the function the theorem for every file in bounded-fragment/link/ is about. The core, the reader and the command
-- `check` are 0.7.0's, unchanged. One new requirement, the local package bounded-fragment (its level census only).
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
-- outside every theorem, and trusted by `check`, not by `verify` (README.md: these theorems are about the declarations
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

-- (0.7.1) the bounded copy of the fragment, for its check of universe levels (`BoundedFragment.Census`: no Mathlib, no
-- set theory), which `ProvedCore/EveryFile.lean` calls
require «bounded-fragment» from "../bounded-fragment"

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
/-- (0.9.0) The number functions, and the core's `whnf` and `defEq` with them, on the constants of an export. -/
@[default_target]
lean_exe «proved-core-numbers-tests» where
  root := `ProvedCoreTests.Numbers.NumbersTests

/-- (0.9.1) What each pass of the reader costs on a file (measurement). -/
@[default_target]
lean_exe «proved-core-reader-passes» where
  root := `ProvedCoreTests.ReaderPasses

/-- The kernel's arithmetic (2026-12-24, beside 0.14.4): with the stored terms of Numbers/Stored.lean and Numbers/Pieces/Stored.lean, the fourteen operations give by con-leche's rules the value of Lean's function of that name, and what that says of a file (KernelOps.lean). Since 0.16.0 `verify` asks it after a yes. -/
@[default_target]
lean_lib KernelOps where
  roots := #[`ProvedCore.KernelOps]

/-- Do the libraries of Lean 4.34.1 and 4.36.0 store what the theorems on the operations ask, do they hold of small numbers, and does a file with a yes store it? -/
@[default_target]
lean_exe «numbers-pieces-tests» where
  root := `ProvedCoreTests.Numbers.PiecesTests

/-- (0.16.0) The test for the bound has to say no of a projection written otherwise. -/
@[default_target]
lean_exe «proved-core-widest-cover-tests» where
  root := `ProvedCoreTests.WidestCoverTests

lean_lib ProvedCoreWidenTests where
  roots := #[`ProvedCoreTests.WidenAnnTests, `ProvedCoreTests.WidenLitTests, `ProvedCoreTests.WidenKTests,
    `ProvedCoreTests.WidenReflTests]
