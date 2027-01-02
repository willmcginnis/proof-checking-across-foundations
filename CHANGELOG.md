# Changelog

Notable changes to this record. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions are
[semantic](https://semver.org/): for a record of measurements, a **major** change means a
claim was withdrawn or a state went backwards, a **minor** change means new rows, new pages
or new results, and a **patch** change means corrections and wording.

The dates in [docs/progress.md](docs/progress.md) are the history of the work; this file
records only changes to the published record.

## [0.29.0] - 2027-01-02

**Pass conditions for what the checker covers of Lean's kernel, and sentences that said more than was proved are corrected.** No program that checks proofs, and no theorem, changed.

### Added

- Pass conditions for milestones K.1 to K.6, on what the checker, the proved core, covers of Lean's kernel. They were worded after the results were seen, and each says so. What they say about coverage rests on named files, not on a theorem. K.1 (Π types and β), K.2 (proof irrelevance), K.5 (universe levels) and K.6 (literals) are met, each within limits that its condition states. K.3 (structures) and K.4 (inductive families) are in progress: our structure eta is narrower than Lean's, and mutual and nested types are declined.
- `verify-tests/`: two files for β that differ in one variable, one right and one false; and with con-leche's arena files `run.sh` prints the answer to each by name, and asks for the answers to 27 of them that are written in it.

### Changed

- The titles of K.1, K.2, K.5 and K.6 say "within stated limits".
- The proposed wording of milestone Z names the program that accepts, the checking function of `proved-core check`. The milestone stays not started.
- `proved-core/README.md` and `proved-core/vendor/README.md` call the program in `checker/` the older program, and no longer "the small checker". Folder names did not change.

### Fixed

- **What another reading of a file is compared with** (milestone EF10, `docs/progress.md`). One sentence said that no other reading that passes con-leche's rules together with structure eta covers more level values. The theorem, `verifyBytes_bound`, says it of *accepted* readings, and that asks more, among other things that the records of an inductive type agree with the generated ones (certain annotations aside), that the only axioms are Lean's three, and some conditions on names. The page now lists all of it, and the milestone's condition points to the new wording. The sentence printed by the program was right.
- **What the certificate checker's theorem says** (milestone DC1 (b)). The condition said that every entry of an accepted library is derivable from its premises. The theorem, `check_sound`, says that if the premises are derivable, so is the conclusion, whatever formulas are put for the letters. The condition now says that. The 195 results are as they were. `derivation-certificates/README.md` says the theorem in words, and says with the same notion what two reviews of its code found.
- **What the theorem for the certificates of ✱9 asks** (milestone DC2, and `derivation-certificates/star9/README.md`). They said that a certificate that is accepted yields the formalization's theorem. The theorem, `link`, asks that each real variable of the certificate has a value. The 28 results are as they were.
- Smaller ones of the same kind, on `docs/progress.md` and the packages' pages:
  - If the test after a yes passes, no other accepted reading of the file covers more level values. That does not show that each universe level that the program wrote is the least possible.
  - The theorems of milestones BF1 to BF3 assume that the proved core's checking function accepts the declarations. That the compiled program accepts the file is the evidence for it, not the assumption.
  - The theorems `verify_yes` and `verifyWith_yes` are for files without opaque constants; `verifyBytes_means` covers those too.
  - Milestone EF12's theorem is about the propositions with everything they use, not about the propositions alone.
  - In milestone FT1's rules a sort may stand for a higher one in many of the places where con-leche asks that two types are equal, not in all.
- `verify-tests/README.md` gave the number of right arena files with a yes for version 0.18.0 of the proved core, 94. With version 0.19.0 it is 95.

## [0.28.0] - 2027-01-02

**The pages call one program this project's checker: the proved core, [`proved-core/`](proved-core/README.md).** The older program, [`checker/`](checker/README.md), is kept as history, with its results. In earlier entries about this project's two programs, "the checker" and "the small checker" mean the older one.

No program, no theorem and no number changed, and what a yes means is the same.

### Changed

- `README.md` begins with the checker, names the older program and explains what a yes of `verify` means. The comparison of the two programs' answers is no longer on it; it is on [docs/progress.md](docs/progress.md#new-in-release-0160) and in `proved-core/README.md`.
- `README.md` says who has read this repository, and that no expert has, as far as we know.
- `docs/progress.md` and `docs/approach.md` no longer say that a first soundness proof of the checker is still to come. That was said of the older program, of which this project still has no such proof. What is proved of the proved core, and under which conditions, did not change.
- The note of milestone A says that one statement is still to be chosen. The milestone stays in progress. The notes of other milestones and of the task `lk-checker`, and the READMEs of the code directories, name the older program where "the checker" meant it.

### Fixed

- The note of milestone PC4 and [docs/progress.md](docs/progress.md#new-in-release-0160) say which version of the proved core accepts 14 test files more than the older program, and which 15. Both numbers stood there without one.
- `README.md` and `docs/progress.md` said of the files that `check` accepts what is proved of the declarations that its reader makes of them.
- One sentence in `docs/progress.md` and one in `proved-core/README.md` named structure eta as the only addition to the rules of con-leche's fragment. Lean's three standard axioms and quotient constants are an addition too.

## [0.27.0] - 2027-01-02

**Two results about the small file of ✱1 to ✱5, the first subject or a part of it.**

- Change con-leche's rules for Lean so that no type higher than N can be formed, N being at least 1. A file that passes the changed rules has a model in a finite tower of sets over the natural numbers, at the level numbers for which its recursors were checked. The first subject, 195 theorems of ✱1 to ✱5 with everything they use and with Lean's strings kept, passes them within 5 levels of Lean's types as a copy with other numbers in its sorts. These levels are not the orders of Principia's ramified theory. [The statement in full](docs/progress.md#levels-of-leans-types-a-copy-of-195-theorems-of-1-to-5-within-five).
- In a fixed-type fragment of Principia's logic, with the axiom of reducibility assumed for every formula and the axiom of infinity as a premise, the declarations of one small Lean file have a nontrivial interpretation by numbers and relations on numbers. No rule of it tests the order of a formula. [The statement in full](docs/progress.md#one-small-lean-file-inside-a-fixed-type-fragment-of-principias-logic).

The programs that check proofs did not change, and what a yes means is the same.

### Added

- `finite-tower/` 0.4.0, a Lean development: con-leche's rules changed so that no type higher than N can be formed, the tower, and the theorem. Milestone FT1.
- `finite-tower-acceptance/` 0.3.1: three files of ✱1 to ✱5, and the programs that write the proofs that they, or copies of them, are accepted. Milestone FT2. The files of the first subject, with and without strings, are in this repository for the first time.
- `pm-ramified-interpretation/`: what is added to `pm-ramified.mm`, the proofs in Metamath, the list of the 364 declarations, and a program that compares the statements with the file. Milestone P2.
- `docs/approach.md`: what milestone P2 settles of milestone P, and what stays open.

### Changed

- Milestone P's note says what its first step showed. The milestone stays not started.
- The pages that said that the files of the first subject are not in this repository, and the note of milestone B1.
- "Six independent Metamath verifiers" is "six Metamath verifiers": whether they share code was not checked.

## [0.26.0] - 2027-01-02

**At the usual work budget `proved-core verify` says yes, with structure eta, to one file with 19,930 of the 19,957 theorems that release 18.0.0 of the Principia formalization has outside the modules `PM.WithoutRed`, its part without the axiom of reducibility; and by con-leche's rules alone to one with 19,854.** Each of the two files has every numbered proposition of volumes I and II that the release proves, 3,090 and 2,937. Of the 76,253 theorems of `PM.WithoutRed` 74,695 were asked, in 24 files of their own: 66,167 are in a file with a yes of either kind at the usual budget, 63,946 of these in one by con-leche's rules alone, and 6,009 more, 5,609 of these by con-leche's rules alone, at ten times it, which was given only to files whose projections went beyond the usual one. This was measured, by runs of the compiled programs, file by file; the release as a whole was not checked, and the propositions are matched by name. The numbers, beside those of release 17.0.0, and what is left out: [docs/progress.md](docs/progress.md#release-1800-of-the-principia-formalization).

The programs that check proofs did not change, and what a yes means is the same.

### Added

- `proved-core/README.md`: what to do when `verify` [runs out of stack on a large file](proved-core/README.md#what-a-run-costs). Our runs on Lean's own library had more stack than Lean gives by itself, which the page did not say.

### Changed

- The pages no longer say in running text when something was done; the git history does. The chart captions and some comments in lists and scripts follow.

### Fixed

- `principia-file/README.md`: in five places the steps gave the judge a typed-in exit code. They hand over the one that `verify` ended with. The steps were run again as they stand now, with version 0.19.0.
- `docs/progress.md` said that the steps in `principia-file/` are for release 13.0.0 of the formalization. They are for release 16.0.0.
- `proved-core/README.md` named one theorem for both kinds of yes. Each kind has its own.
- `README.md` says that the exporter's format, of which a yes speaks, is the one that this project describes in Lean.

## [0.25.0] - 2026-12-28

**Other projects, read again on 2026-12-28, and what this record said about them corrected** ([docs/upstream.md](docs/upstream.md)). Nothing about this project's own results changed, and of its code only the heading of one column in `scripts/render.py`.

### Fixed

- `docs/upstream.md` said that soulgem's main theorems assume a statement for every number of universes, and named the absence of such a hypothesis as what this project's theorem has and soulgem's does not. That was so for its version 0.2.4 and is not so for version 0.2.6. The section is written anew.
- Three rows were out of date: soulgem's rules are its own, by its README, where the row said a modified copy of metalean's; metalean has two checkers, not four; and con-leche-hol has a theorem about con-leche's checking function too, not only the one about its fragment.
- `docs/approach.md` said that this work aims "lower and further at once" than others. Others go further in most respects, and some work towards set theory too; the page says so now. Its list of results by release is replaced by a link to the progress page. `README.md` says that others have verified checkers that read all of Mathlib.
- The table of `docs/upstream.md` had a column "Last commit" that did not hold the last one in four rows. It is "Commit read" now, the commit whose text we read, and those four were read again at their newest.

### Added

- `docs/upstream.md`: what Lean itself ships; a section on projects that carry Lean proofs to set theory or to another prover; and rows for tenet-zfc, two projects named lean2zfc, Leanabelle, Lean0, conleche-metalean, lean-models-metalean, Ix and Diesis Largo. The Lean Kernel Arena is counted again: 42 checkers, ten of them marked as verified.

## [0.24.0] - 2026-12-27

**At the usual work budget `proved-core verify` says yes, with structure eta, to one file with 70,318 of the 71,839 theorems of `Init` and `Std`, two parts of Lean's own library; with version 0.18.0 it was 44,808.** By con-leche's rules alone it is 38,895, where it was 37,432. In both files two of Lean's notes are written out first. This is measured, by runs of the compiled program. con-leche and nanoda accept the file with 70,318.

What changed is the search for derivations. The rules, the theorems about a yes and what a yes means are the same. At the usual budget `proved-core check` 0.19.0 declines two valid files, made by hand, that 0.18.0 accepts ([known limits](proved-core/README.md#known-limits)). The numbers, and what stops the rest: [docs/progress.md](docs/progress.md#leans-own-library).

### Changed

- `proved-core/` 0.19.0: the search changed in three places ([which](proved-core/README.md#what-changed-from-version-0180-to-version-0190)). New files: `Thin.lean`, `Rename.lean`, `RenameRules.lean` (Apache-2.0 only), `RenameStruct.lean`, `Guess.lean`, `NumDrop.lean`, and in `Numbers/` `Drop.lean`, `More.lean` and `Pieces/Mono.lean`.
- `docs/progress.md`: the section on Lean's own library is measured again. Release 16.0.0 of the Principia formalization has seven theorems more at the usual budget, 13,395 of 13,453 with structure eta.
- `proved-core/README.md`: a section on known limits, with the files that lost a yes; the figures of the tests are of version 0.19.0 where the page does not say otherwise.

## [0.23.0] - 2026-12-27

**The 188 numbered propositions of ✱2 to ✱5 have a model over the laws of milestone U** (milestone U2). In short:

> Lean has checked that the 188 numbered propositions of ✱2 to ✱5, as release 16.0.0 of the Principia formalization
> proves them, with everything they use, have one model over 28 laws about sets. These are the laws of milestone U: they
> speak of stages of the cumulative hierarchy, and none of them asks for a large universe. Nothing of the
> formalization's text was changed, and Lean's strings are kept. In the model, at every level value, each constant is a
> member of the set of its declared type, and the proof of each theorem is a member of the set of its statement. So no
> constant of the file proves `∀ p : Prop, p`. No program's verdict is assumed. For the members of the set V_(ω³) in
> Mathlib Lean proves the 28 laws too, and there no hypothesis is left.
>
> The label is "ZF-style axioms stated in Lean". This is not a proof in plain ZF: that ZF proves the laws is an argument
> on paper, and the proof from the laws is a Lean proof. The theorem is about a list of declarations in Lean that our
> reader, a program, made from the file, not about the bytes of the file. What has a model are the Lean statements that
> these formulas can be derived in the calculus that the formalization defines; that the formulas are true is not said.
> Nor is it said that a statement is the book's: the propositions are matched by name only.

The statement in full, how it stands beside milestones U, Z and EF12, and what it does not say: [docs/progress.md](docs/progress.md#the-188-propositions-of-2-to-5-over-the-same-laws).

**Other projects, read again on 2026-12-26 and 27.** Verified checkers that did not exist, or that we did not know, in November are on [docs/upstream.md](docs/upstream.md) now: soulgem, Doppio, Leap, con-panqueque and Rocq4All. A new section there says what [soulgem](docs/upstream.md#soulgem-and-this-project), the project closest to this one, has that this project has not, and the other way round.

### Added

- Milestone U2, met.
- `zf-wider/` 0.4.1, with its packages `subject/` and `link/`: the weaker condition, the theorem for every list of declarations that passes con-leche's rules and meets it, the 188 propositions, and the sets of V<sub>ω³</sub>. The file with the propositions is in it.
- `docs/upstream.md`: rows for soulgem, Doppio, Leap, con-panqueque, Rocq4All, con-leche-hol and lean-models.

### Changed

- `docs/zf-laws.md`: what the weaker condition asks of the argument on paper. The argument for the 28 laws is unchanged.
- `docs/upstream.md`: metalean's row is of its commit `de4f46d`; the Lean Kernel Arena's list is that of 2026-12-27, by where its entries say they come from; what the projects' models assume. The rows on the projects are short summaries now, with links to the documents that have the conditions.
- A newer con-leche than the one that this project compares with accepts the definition `major`, on which the programs differ (`docs/progress.md`, `verify-tests/README.md`, `proved-core/README.md`).
- `docs/approach.md`: two sentences point to the newer projects, and two to milestone U2.

## [0.22.0] - 2026-12-26

**Lean's own kernel has checked a proof that all 3,090 numbered propositions that release 16.0.0 of the Principia formalization proves, with everything they use, pass con-leche's rules** (milestone EF12). In short:

> Lean's own kernel has checked a proof that the declarations of one file pass con-leche's rules for Lean. The file
> has all 3,090 numbered propositions of volume I that release 16.0.0 of the Principia formalization proves, by its
> own count, with everything they use: 6,646 declaration records, no axiom among them. (145 of the 3,235 propositions
> that volume I asserts are not among the 3,090; 115 of them are those of ✱63 to ✱65.) So these declarations have a
> model in Mathlib's set theory, at a limited range of level values (values of their universe levels), and no theorem
> among them states one of three kinds of false statement. The model is of these declarations, not of the book's
> formulas. No program's verdict is assumed. nanoda, a second kernel for Lean, accepts the two theorems, and all they
> use.
>
> Each proposition says in Lean that a formula can be derived in a system that the formalization defines, most of them
> under premises: of the 3,091 names under which they are proved 2,736 have the axiom of reducibility as one, 652 that
> some symbol is given by a predicative function, 46 a condition of extensionality, 19 a condition of another kind;
> 351 have none. The formalization says which of these conditions the book does not print. That its system or a
> statement is the book's is not said here: the propositions are matched by name only.
>
> What Lean's kernel accepts is the proof. Five of the declaration records, as our reader wrote them, it refuses, for
> universe levels written in another way. The theorem is about the list of declarations in Lean that this reader, a
> program, made from the file, not about the bytes of the file. Trusted are Lean's kernel, with its three axioms and
> universes; that con-leche's rules are Lean's; Lean's exporter; our script that cut the propositions out; and the
> reader.

The statement in full, the premises, and what it does not say: [docs/progress.md](docs/progress.md#all-numbered-propositions-of-one-release-with-a-proof-that-leans-own-kernel-checked).

**`proved-core verify` takes files with opaque constants** (milestone EF11). In short:

> Lean's `opaque` declares a constant whose value is checked and then hidden from what follows. `proved-core verify`
> takes such constants now. The theorem about the bytes of a file reads each as a definition: in the model it has the
> value that the file gives it, at the level values that the model covers. A second theorem, always told with the
> first, says that every later declaration passes the rules without that value: there the constant is a name with a
> type. And if the value of one of them is replaced by any other that is accepted in its place, every declaration
> passes the rules again; of the universe levels this says nothing. Both are theorems in Lean, for every file with a
> yes, of either kind, about the function that the program runs; that the compiled program computes it is trusted. A
> file gets no yes if it declares as opaque a constant that Lean's kernel computes with, compares by name or writes
> numbers and strings with, or one that these are made of in Lean's library. As before, a yes does not say that Lean's
> own kernel would accept the file: we know of one with an opaque constant that it refuses.

The statement in full, what it does not say, and which theorems changed: [docs/progress.md](docs/progress.md#opaque-constants).

**Lean's own library.** At the usual work budget `proved-core verify` says yes, with structure eta, to one file with 44,808 of the 71,839 theorems of `Init` and `Std` of Lean 4.34.1, and by con-leche's rules alone to one with 37,432; with ten times that budget an earlier build of version 0.18.0 said yes, with structure eta, to one with 51,414. In each of these files two notes of Lean's, `autoParam` and `optParam`, are written out first: [docs/progress.md](docs/progress.md#leans-own-library).

**Release 16.0.0 of the Principia formalization.** At the usual work budget `proved-core verify` says yes, with structure eta, to one file with 13,388 of its 13,453 theorems, and by con-leche's rules alone to one with 12,819 of them. All 3,090 numbered propositions of volume I that the release proves, by its own count, are in both. [docs/progress.md](docs/progress.md#release-1600-of-the-principia-formalization). `principia-file/` has the steps.

### Added

- Milestones EF11 and EF12, met.
- `kernel-acceptance/` 0.5.0, with its link package 0.7.0: the library `KernelAcceptancePropositions`, and the file in `subjects/principia-16.0.0-b5cada2/`. It is built by commands of its own ([kernel-acceptance/](kernel-acceptance/README.md#building)).
- `proved-core/` 0.18.0: opaque constants in `verify` (`Hidden.lean`, `HiddenFile.lean`, `OpaqueNames.lean`); and, from 0.17.0, the memory of the reader (`ProjWork.lean`).
- `bounded-fragment/`, link package 0.15.0: `OpaqueBytes.lean`, with `verifyBytes_hides` and `verifyBytes_hides_eta`.
- `tools/verify-bytes/opaque_files.py`, which writes 61 tests of opaque constants, comparisons with `def` among them, and the test `opaque` of `verify-tests/`.

### Changed

- **A file with an opaque constant can have a yes now, and had none before.** The line of the answer that begins `opaque constants:` tells such a file.
- **The Lean text of `verifyBytes_operations`** (milestone EF8). By itself it is weaker than before; for a file without opaque constants `verifyBytes_operations_noneOpaque` has the older text ([what changed](docs/progress.md#the-arithmetic-of-leans-kernel)). Two more theorems, `verifyBytes_found` in `proved-core/` and `yes_covers_most` in `bounded-fragment/link/`, have another text in the same place.
- `verify_yes`, `verifyWith_yes`, `verifyBytes_yes`, `verifyBytes_means`, `verifyBytes_means_eta`, `verifyBytes_bound` and `verifyBytes_operationsEta` keep their texts. All but the first two now speak of files with opaque constants as well, since one definition under them has a clause more.
- **The reader remembers what it has worked out** when it looks for the type of a projection. Files with many projections cost less of their limit. One projection may cost 10,000,000 steps at most, whatever `--budget` says; so with a budget above the usual one a file can lose a yes that it had ([proved-core/](proved-core/README.md#what-a-run-costs)).
- [docs/what-a-yes-rests-on.md](docs/what-a-yes-rests-on.md) has opaque constants, and with them one more way to a file with a yes that Lean's kernel refuses (row 14 of the second table).
- The README is shorter: the older results are pointers now. Their texts are in [docs/progress.md](docs/progress.md) and, in short, further down in this file.

## [0.21.0] - 2026-12-25

**`proved-core verify` has a second kind of yes, with structure eta** (milestone EF9). In short:

> Lean's kernel has a rule that con-leche's proof fragment has not, structure eta: a value of a structure is its
> constructor at its fields. `proved-core verify` now has a second kind of yes, for a file that con-leche's rules alone
> do not settle and that passes with this rule beside them. The first line of the answer tells the two kinds apart: this
> one begins `ACCEPTED: yes, with structure eta:`. Its meaning is a theorem in Lean, for every file, about the function
> that the program runs; that the compiled program computes it is trusted. The theorem says of the bytes of the file
> what the theorem about the other kind says, but that the proofs and the definitions follow con-leche's rules together
> with structure eta. Inductive types are still checked by con-leche's rules alone. The rule as used here is this
> project's addition, narrower than Lean's, with a proof that it is sound; con-leche's authors have not endorsed it. A
> yes by con-leche's rules means what it meant before, and a file that has one keeps it.

The statement in full, the rule, its limits and what it brings: [docs/progress.md](docs/progress.md#a-second-kind-of-yes-structure-eta).

**After a yes the program tests how it wrote the projections out** (milestone EF10). In short:

> An export file does not say how its projections are to be written out as terms, and the level values that a yes covers
> are counted on the terms that the program writes. After a yes of either kind `proved-core verify` now tests these
> terms. If they pass, a line of the answer begins `with the widest cover:`, and a theorem in Lean says: no other
> accepted reading of the same bytes covers more level values. That the compiled program computes the test, and reports
> it rightly, is trusted. The line does not say that the bound is the least possible, and an answer without it is still
> a yes.

The statement in full: [docs/progress.md](docs/progress.md#what-a-yes-covers-and-how-projections-are-written-out). It takes the levels that the program writes in projections off the list of what is trusted, for an answer that has that line.

**Release 14.0.0 of the Principia formalization.** With ten times the usual work budget `proved-core verify` says yes, with structure eta, to one file with 8,482 of its 8,531 theorems, and by con-leche's rules alone to one with 8,465 of them. All 2,214 numbered propositions of volume I that the release proves, by its own count, are in both. At the usual budget it declines the larger file: [docs/progress.md](docs/progress.md#release-1400-of-the-principia-formalization). `principia-file/` has the steps.

### Added

- Milestones EF9 and EF10, met.
- `proved-core/` 0.16.0: the second look with structure eta (`EtaFile.lean`, `StructEta.lean`, `Switch/`), and the test after a yes (`SparingTest.lean`, `WidestCover.lean`).
- `bounded-fragment/` 0.5.0: `BoundedFragment/Eta/`, con-leche's rules with structure eta and the proof that they are sound; in its link package, 0.14.0, `Eta/`: `verifyBytes_means_eta` and `verifyBytes_bound`. And two tests, which show that two parts of the statement about the bytes of a file are needed (`LeftOutNames.lean`, `LeftOutBinders.lean`).
- `verify-tests/`: two files with a yes with structure eta. One of them is a definition that Lean's kernel accepts and that con-leche and nanoda, in the versions we use, refuse ([what we saw](docs/progress.md#a-second-kind-of-yes-structure-eta)).

### Changed

- **A script that reads the exit code of `verify`**: it is 0 for both kinds of yes. For the first kind alone, read the first line of the answer. Some files that had a no have a yes with structure eta now; no file has lost a yes, in our tests.
- After a yes the answer has two lines more: on what the yes covers, and on the operations that Lean's kernel computes by name. Until release 0.20.0 the second test was made by `numbers-pieces-tests` alone.
- [docs/what-a-yes-rests-on.md](docs/what-a-yes-rests-on.md) is about both kinds of yes.
- In its first look at a file with axioms or quotient constants, `proved-core verify` no longer copies its table of constants for each declaration.
- The theorems about what a yes by con-leche's rules says of a file keep their statements (`verify_yes`, `verifyWith_yes`, `verifyBytes_means`); those about the printed report speak of both kinds of yes now.
- `kernel-acceptance/` 0.4.1 builds over the core with the rule behind a switch: two of its files say in con-leche's rules what they took from `proved-core/`. The statements of its theorems about files are as they were.

## [0.20.0] - 2026-12-25

**For all fourteen operations on numbers that Lean's kernel computes by name, it is proved that the definitions in a file give the values of Lean's functions, on two conditions** (milestone EF8). In short:

> Lean's kernel computes fourteen operations on numbers, `Nat.add` for one, by their names and with its own arithmetic.
> Suppose the function `verifyBytes` says yes to a file, and a second function, `operationsCompute`, is true of its
> result. Then each of the fourteen that the file declares gives, by con-leche's rules and at all numbers, the value of
> Lean's function of that name. This is a theorem in Lean, for every file. That compiled programs compute the two
> functions is trusted: `proved-core verify` the first, and `numbers-pieces-tests files` both. The theorem speaks of the
> definitions in the file, not of the kernel's own arithmetic, which is written in C++ and stays trusted; and not all
> that the kernel does with numbers is covered. `verify` does not run the second function yet, and none of its answers
> changed.

The statement in full, and what it does not cover: [docs/progress.md](docs/progress.md#the-arithmetic-of-leans-kernel).

**With ten times the usual work budget `proved-core verify` says yes, at the bound 4, to one file with 7,848 of the 7,908 theorems of the Principia formalization's release 13.0.0, all 2,026 numbered propositions of volume I that this release proves, by its own count, among them.** That is measured, by a run of the compiled program. At the usual budget it declines this file. Three things got worse since release 12.0.0: five more
declarations are declined, the projections of the file come near their limit, and at ten times the usual work budget the check took 4,661 MiB of memory where it took 2,032. [What is counted and what is left out](docs/progress.md#release-1300-of-the-principia-formalization).

### Added

- Milestone EF8, met.
- In `proved-core/`: `KernelOps.lean`, the theorem and the function `operationsCompute`; `Numbers/Pieces/`, the definitions and proofs for the eight operations that had none; and `numbers-pieces-tests`, which runs that function. The program `proved-core` uses none of it yet.
- `principia-file/declined.txt`: the seven declarations of release 13.0.0 that the program declines.

### Changed

- `proved-core/` 0.14.4: `verify` is fast again on the four crafted files on which version 0.14.3 was slow. It now looks last at the constants that Lean's kernel knows by name, and only when everything else says yes; and it no longer copies its lists for each declaration, nor, for a file without axioms and quotient constants, its table of constants. On a large file with axioms we measured no gain. No answer changed, but that `verify` now ends on a file where 0.14.3 did not in 400 seconds; it declines that file. The theorems about a yes keep their statements.
- `principia-file/`: the steps are for release 13.0.0. Those for 12.0.0 are in release 0.19.0 of this repository.
- [docs/what-a-yes-rests-on.md](docs/what-a-yes-rests-on.md): the row on the kernel's arithmetic.

## [0.19.0] - 2026-12-24

**Lean's own kernel has checked a proof that two chapters of the Principia formalization pass con-leche's rules** (milestone EF7). In short:

> Lean's own kernel has checked a proof that the declarations of two files pass con-leche's rules for Lean. So these
> declarations have a model in Mathlib's set theory, at a limited range of level values (values of their universe
> levels), and no theorem among them states one of three kinds of false statement. No program's verdict is assumed. The
> files are chapters ✱2 and ✱54 of the Principia formalization's release 11.0.0, each with everything it uses, 401 and
> 1,236 declaration records. The chapters contribute 67 and 32 numbered propositions, ✱54·43 among them, matched by name
> only: no theorem says that the statements are the formalization's. nanoda, a second kernel for Lean, accepts the four
> theorems about these declarations, and all they use.
>
> What Lean's kernel accepts is the proof. The theorems are about Lean definitions that our reader, a program, made from
> the files. The kernel accepts the files' declaration records; of the reader's versions, each given separately on top
> of those, it refuses 4 for ✱2 and 5 for ✱54, for universe levels written in another way. Trusted are, besides Lean's
> kernel with its three axioms and universes, and that con-leche's rules are Lean's: Lean's exporter, our script that
> cut the chapters out, and the reader. The theorem about a file's bytes is not applied. The propositions of ✱54 have
> the formalization's axiom of reducibility as a hypothesis. A model is not a derivation in Principia's system.

The statement in full, and what it does not say: [docs/progress.md](docs/progress.md#two-chapters-with-a-proof-that-leans-own-kernel-checked).

### Added

- Milestone EF7, met.
- `kernel-acceptance/` 0.4.0, its link package 0.6.0: `pstar2_good`, `pstar54_good` and their forms in Mathlib's `ZFSet`, the names of the propositions, controls with altered files, the same for a small file with Lean's three axioms (`em_good`), and a script that gives the declaration records themselves to Lean's kernel and names those that it refuses.
- `bounded-fragment/link/` 0.12.2: the declarations of the two chapters, written as Lean definitions by the reader of `proved-core/`.
- `subjects/principia-11.0.0-8d0f35b/`: the two files that they were read from.

### Changed

- The program in `kernel-acceptance/` that writes the proofs is new in large part. The theorems about the four older files keep their statements; their proofs were written again and checked by Lean's kernel. nanoda's answers on them are of the older proofs.

## [0.18.0] - 2026-12-24

**A yes of `proved-core verify` is now about the bytes of the file, and the program's reader is no longer trusted** (milestone EF5). In short:

> If `proved-core verify` says yes to a file, the file's bytes are exactly one export, that is, what Lean's exporter
> lean4export writes for one header and one list of records, and for no other; its proofs, with projections, numbers
> and strings written out, follow con-leche's rules for Lean, to which this project adds that Lean's own axioms and
> quotient constants may be used; its declarations have a model in Mathlib's set theory, at a limited range of level
> values; no theorem of the file states one of three kinds of false statement; and seventeen constants that Lean's
> kernel computes or compares by name are Lean's own, if the file declares them. Lean proves this of the function that
> the program runs on the bytes. That the compiled program computes this function is trusted; the program's reader is
> not, any more. A yes does not say that Lean's kernel would accept every statement and every proof in the file, nor
> that the file is complete.

The statement in full, what is still trusted and what a yes does not say: [docs/progress.md](docs/progress.md#a-yes-is-about-the-bytes-of-the-file).
The theorems about declarations that it builds on (milestones EF1 and EF4) keep their statements and their texts. Where these say that it is trusted that the file is read right, they are of their releases.

**With ten times the usual work budget `proved-core verify` says yes, at the bound 4, to one file with 7,190 of the 7,235 theorems of the Principia formalization's release 12.0.0, all 1,844 numbered propositions of volume I that this release proves, by its own count, among them.** (Milestone EF6.) That is measured, by a run of the compiled program. At the usual budget it declines this file. The theorems are the theorem records in the release's export, with lemmas that Lean generates and the formalization's checks of itself.

### Added

- Milestones EF5 and EF6, both met.
- `proved-core/` 0.14.3: a description of the export format (`ExportFile.lean`), the check of a list of bytes (`VerifyBytes.lean`), and the names that Lean's kernel knows with the parts of Lean's library to compare them with (`KernelNames.lean`, `LeansLibrary_4_34_1.lean`, `LeansLibrary_4_36_0.lean`).
- `bounded-fragment/` 0.4.0, its link package 0.12.1: `verifyBytes_yes` and `verifyBytes_means`, the values of what is written for projections, numbers and strings, and proofs that three parts of the yes are needed for `verifyBytes_yes`: that the bytes are what the exporter writes, that the declarations are what the records say, and the check. For each there is a file that must fail to compile.
- [docs/what-a-yes-rests-on.md](docs/what-a-yes-rests-on.md): every choice that unproved code makes, what Lean's kernel does by itself, and the names that it knows.
- `tools/verify-bytes/`: a program that rewrites a readable hand-made file as lean4export writes one, the two exports that the parts of Lean's library are made from, and programs that write test files.
- `verify-tests/run.sh`: tests of the bytes, of numbers and strings over constants that are not Lean's, and of 43 files that try what Lean's kernel does by itself, with the kernel's own answer beside.

### Changed

- **`verify` says no to some files that had a yes**: a file that is not written byte for byte as lean4export writes it (`as_exporter.py` can rewrite many such files); one that declares one of seventeen names, `Nat.add` or `Bool.true` for example, otherwise than Lean's library; one with a constant under `_nested`; and one with a
  string of more than 10,000 characters that no declaration uses. (One that a declaration uses was declined before, and so was a file with a number of more than 10,000 digits.) In `verify-tests/` two files of release 0.17.0 have lost their yes by this, `own-nat-add` and `rec-level-name`.
- **`verify` says yes to some files that it declined**: numbers and strings are now compared with Lean's library of 4.34.1 or of 4.36.0, with every operation that Lean's kernel computes, in the place of the recorded texts of 4.34.1. `check` keeps those.
- **`verify` is much slower on some files made to be hard.** One of ours was stopped after 400 s, where version 0.11.2 declines it in 0.4 s; three more get the same answer after 7 to 107 times the processor time. None of the four gets a yes. The cause is not established. `check` takes about as long on them as before ([what a run costs](proved-core/README.md#what-a-run-costs)).
- **The limit on the work that a file's projections may take** is now half of `--budget`, for `check` and `verify`: 10,000,000 at the usual budget, as before, and more at a higher one. Only a no can come of it.
- The printed answer to a yes says what is proved, what is trusted, and that it does not say that Lean's own kernel would accept the file, each statement and each proof in it. It counts "declaration records".
- `principia-file/`: the steps are those for release 12.0.0 of the formalization. Those for 11.0.0 are in this directory as release 0.17.0 has it. `judge_answer.py` reads the answers on files without axioms too.
- `verify-tests/`: the group of files that `leanchecker` refuses has other files; one of them has a theorem whose statement Lean refuses, not only its proof.

## [0.17.0] - 2026-12-24

**The command `proved-core verify` now also takes files with Lean's three standard axioms and its quotient constants, a theorem says what its yes means, and it says yes to a file with 6,532 of the 6,599 theorems of the Principia
formalization's release 11.0.0** (milestone EF4). In short:

> `proved-core verify` says yes, at the bound 4 (universe levels below 4), to one file with 6,532 of the 6,599 theorems
> of release 11.0.0 of the Principia formalization. Counted are the theorem records that the formalization's own
> modules have in the release's export (the file that Lean's exporter writes), with lemmas that Lean generates and the
> formalization's checks of itself; all 1,725 numbered propositions of volume I that this release proves, by its own
> count, are among them. The run used ten times the usual work budget (a limit on steps for each declaration). The file
> uses Lean's three standard axioms and its quotient constants, and the yes names them. What such a yes means is a
> theorem in Lean, for every file: each proof follows con-leche's rules for Lean, to which this project adds that the
> named axioms and constants may be used; the file's constants have one model in Mathlib's set theory, at a limited
> range of level values; and no theorem of the file states, as it is written, one of three kinds of false statement,
> such as `Nat.zero = Nat.succ Nat.zero` with Lean's own `Nat` and `Eq`. Other kinds of false statement are not
> excluded in general. That the compiled program computes the theorem's function, and that the file is read right, is
> trusted. A yes does not say that Lean's own kernel would accept the file. A model is not a derivation in Principia's
> system. And since the proof is made in Lean with the same axioms, it does not show that Lean or its axioms are
> consistent.

The statement in full, the theorems left out, the measurements and what this does not say: [docs/progress.md](docs/progress.md#files-with-leans-own-axioms).
For a file with neither an axiom nor a quotient constant the [theorem for every file](docs/progress.md#one-theorem-for-every-file) is as it was, its statement and its short form unchanged.

### Added

- Milestone EF4, met.
- `proved-core/` 0.11.2: a second checking function, for files with an axiom or a quotient constant (`AxiomFile.lean`), with its reader and report (`AxiomReader.lean`, trusted as the reader was). The core itself is that of version 0.9.3. For a file with neither, `verify` prints
  what it printed, but for one sentence. `check` declines files with an axiom or a quotient constant, as before.
- `bounded-fragment/` 0.3.2: Lean's axioms and quotient constants written out, and a model for them (`Axioms/`, `Quot/`, `Choice/`). Its link package 0.9.1: the statement `GoodWith`, the theorem `verifyWith_yes`, and tests, among them files of which the statement is proved false.
- `verify-tests/`: 92 small files: Lean's axioms and quotient constants as they should be, two of these files parts of Lean's library; altered ones; wrong proofs beside right axioms; names that the program keeps for itself; and two files with neither an axiom nor a quotient constant. `axiom_mutants.py`, which makes a fixed set of changes, one place at a time, in files with a yes. And four files that `verify` accepts and `leanchecker`, Lean's program for export files, refuses, with controls.
- `principia-file/`: the steps for release 11.0.0, with the programs that list the formalization's theorems by module (`theorem_kinds.lean`, `count_kinds.py`), find what the reader does not take (`not_read.py`) and read a whole answer (`judge_answer.py`), and tests of three of its programs. The list `theorems-2245.txt` is gone from here; the steps for release 3.0.0 are in the directory as release 0.16.0 has it.

### Corrected

- **A yes of `proved-core verify` does not say that Lean's own kernel would accept the file.** The pages did not say so where they say what a yes does not mean, and a reader could take it otherwise. (Of the checker, [`checker/README.md`](checker/README.md#where-it-differs-from-official-lean) says it.) Four files that the program accepts and that Lean 4.36.0's program for export files, `leanchecker`, refuses are in
  [verify-tests/](verify-tests/README.md#files-that-leanchecker-refuses). In three of them Lean's kernel refuses: a projection is written out before the proof is checked; `Nat.add` is declared anew, and the kernel computes it by its name; two levels are equal, and the kernel does not find it. In the fourth a level parameter of a recursor has another name than Lean gives it, which the kernel does not read and `leanchecker` compares. Release 0.16.0 has this too: its program gives the same answers,
  and its pages have the same gap. No theorem changes: what is accepted is true in the model, with the constants as the file declares them. The pages now say it where they say what a yes does not mean, and where they describe the reader. A comment in `Rewrite.lean`, that a wrong rewriting is always ill-typed, was false and is gone.
- Of two of con-leche's fixtures, `basis_eq_rec_motive_name` and `level_fuel_const`, some pages said that official Lean refuses them. It is Lean's program `leanchecker` that does, over the name of a recursor's level parameter; Lean's kernel accepts both. [`checker/README.md`](checker/README.md#where-it-differs-from-official-lean), the corpus page, [docs/progress.md](docs/progress.md) and `proved-core/README.md` now say so.

### Changed

- In milestone EF3's section of [docs/progress.md](docs/progress.md#2231-theorems-of-the-principia-formalization-in-one-file) the result is as it was. Sentences there about the proved core say now that they are of version 0.9.3. The 37 theorems it left out for their axioms are no longer
  out of reach: `verify` says yes to a file with every theorem of that release but 14.
- `README.md`, [docs/progress.md](docs/progress.md), [docs/approach.md](docs/approach.md), [docs/maintaining.md](docs/maintaining.md), [docs/speed.md](docs/speed.md), the notes of milestones EF1 and EF3 and of the taken-in task `lk-checker`, and the READMEs of `proved-core/`,
  `bounded-fragment/`, `kernel-acceptance/`, `checker/` and `verify-tests/`: what was said of axioms, or of the version of the proved core, is now dated or corrected.

## [0.16.0] - 2026-12-23

**The command `proved-core verify` now says yes to a file with most of the theorems of one release of the Principia formalization**
(milestone EF3). In short:

> `proved-core verify` says yes, at the bound 4 (universe levels below 4), to a file with 2,231 of the 2,282 theorems whose
> names begin with `PM.` in release 3.0.0 of the Principia formalization, so the theorem for every file applies to it. The
> 2,231 count theorem records, with helper theorems, lemmas that Lean generates, self-checks and restated copies; all 744
> numbered propositions of volume I that this release proves, by its own count, are among them. The file holds these theorems
> and everything they use, each record as in the release's full export. The other 51 theorems are left out: 14 because they
> need, or use a theorem that needs, a rule that the proved core lacks, and 37 because they use axioms of Lean's. The run used
> ten times the usual work budget; at the usual one, `verify` says yes to a smaller file, cut in the same way, with 2,224 of
> these theorems. A yes gives a model, not a derivation in Principia's system. The compiled program and its reader are
> trusted. Later releases of the formalization are larger, and this measurement does not cover them.

The file, the theorems left out by name, the measurements and what this does not say:
[docs/progress.md](docs/progress.md#2231-theorems-of-the-principia-formalization-in-one-file). The [theorem for every file](docs/progress.md#one-theorem-for-every-file)
is the one of release 0.15.0, its statement unchanged. The program it is about is new.

### Added

- Milestone EF3, met. Its pass condition was worded after the result, and says so.
- `proved-core/` 0.9.3, rebuilt to check large files. It can use again what it has worked out for a declaration; it computes with whole numbers,
  by theorems about con-leche's rules; it uses η for functions; and its reader takes string literals and projections whose type depends on an earlier field.
  The reader is trusted, as before, and now for these two as well. The theorems about a run that were published before keep their statements.
- The proved core now accepts the file with all 28 propositions of ✱9 (✱9·31 only under the definitions as printed), at the usual work budget, and `verify` says yes to it at the bound 3.
  Until now the proof of ✱9·31 was beyond it. The theorems of milestones BF5 and EF2 about that file never depended on this.
- [`principia-file/`](principia-file/README.md): the slicer that cuts an export down to a list of theorems, with its tests; the programs that compare the file with the full export and count the book's propositions; and the steps
  from the formalization's public release to the file and its yes. The file itself is not published.
- [`proved-core/README.md`](proved-core/README.md) has new sections: on the rebuilt core, on string literals and projections, on what a run costs, with its caps, and on the kinds of valid file that we know to get no yes.

### Changed

- **The proved core and the checker in `checker/` have parted.** Of 1,012 test files the proved core accepts the 264 that the checker accepts and 14 more, which con-leche and nanoda accept too.
  Of the others, it declines 19 files that the checker rejects, eight of them files that con-leche and nanoda accept, and rejects 14 that the checker declines.
- Three kinds of valid file that the proved core used to reject are no longer rejected: one is accepted, the other two are declined ([proved-core/](proved-core/README.md#what-changed-from-version-076-to-version-093)).
- `verify` remembers larger shared parts of terms and levels when it follows the universe levels, and has a budget for that search. The limit named in release 0.15.0, that a small file could keep it busy
  there for a very long time by sharing the parts of its levels, is gone. A file made to be awkward may still take long or be declined ([what a run costs](proved-core/README.md#what-a-run-costs)); that is never a yes. When the search runs out, the answer is that the bound is not decided, which is no yes.
- [docs/speed.md](docs/speed.md): the tables are of the proved core 0.7.0, as they were, and now say that the version published here is another; with what was measured of the new one.
- `README.md`, [docs/progress.md](docs/progress.md), [docs/approach.md](docs/approach.md), [docs/maintaining.md](docs/maintaining.md), the notes of milestones A, B1, BF1, BF2, BF5, EF1, EF2 and PC4 and of the taken-in
  task `lk-checker`, and the READMEs of `proved-core/`, `bounded-fragment/`, `kernel-acceptance/`, `checker/`, `verify-tests/` and `speed-test/`: what was said of the proved core as it was is now dated or corrected. `proved-core/README.md` says less of how the program works inside, and no longer has its section on the changes from version 0.2.0 to version 0.4.1.

### Corrected

- The note of milestone PC4 said that 16 of the 264 files accepted by the proved core 0.7.0 were exceptions listed by name, and that con-leche declines 4 of the others. `proved-core/README.md` lists 17, with 3 of the others declined, which is right. The note now says the same.

## [0.15.0] - 2026-12-23

**One theorem now covers every file that the command `proved-core verify` says yes to** (milestone EF1). In short:

> If `proved-core verify` says yes to a file, its proofs follow con-leche's rules for Lean, its declarations have a
> model in Mathlib's set theory at a limited range of level values, and none of its theorems states `∀ p : Prop, p`, an
> inductive type of the file that has no constructor, or one of certain false equations, such as
> `Nat.zero = Nat.succ Nat.zero` with Lean's own `Nat` and `Eq`. Lean proves this of the checking function; that the
> compiled program computes it, and that the file is read right, is trusted. This short form leaves out which level values and which equations are meant, what is said of
> proofs that are not in the file, and what the model rests on.

The full statement, with what a yes does not say: [docs/progress.md](docs/progress.md#one-theorem-for-every-file). It is not about the checker in `checker/`, not about
plain ZF, and not a derivation. The same is proved of four named files with no program involved (milestone EF2).

### Corrected

- **The theorems published before about named files (milestones BF1 to BF5) do not by themselves exclude a false equation such as `0 = 1`.** They say that
  a file has a model, and that nothing within a bound proves `False`. They ask the model about a constant only at listed level
  values, and at those alone it may read two different elements of a type as one. They are true as stated, and say less than a reader could take from
  them; this record did not point that out. The new theorems exclude such equations, of the kind that the full statement names, for the same files too. Which theorems this concerns:
  [docs/progress.md](docs/progress.md#what-the-older-theorems-leave-open). It is now said in the README, on that page, in `docs/approach.md`, in the notes of the milestones, and in the READMEs of
  `bounded-chain/`, `bounded-fragment/`, `kernel-acceptance/` and `proved-core/`.
- **Lane S does not promise a soundness result.** It was described as the same kind of result as soundness against ZF, in set.mm. Its milestones are about
  whether Principia's propositions match assertions of set.mm, and it now says so ([docs/approach.md](docs/approach.md#pass-conditions-for-lane-s)).

### Added

- Milestone EF1, met: `proved-core/` 0.7.6 with the command `verify`, and the theorem in `bounded-fragment/link/` 0.6.2. The pass condition was
  worded after the result, and says so.
- Milestone EF2, met: `kernel-acceptance/link/` 0.5.1. For the first subject it says less than it seems to, since that file has no
  `Eq` and no type without constructors. nanoda was not run on the new theorems.
- [`verify-tests/`](verify-tests/README.md): tests of the command that a reader can run.
- A known limit of `verify`: its look at the universe levels has no budget for the walk through a term or a level, so a small file whose terms or levels are heavily shared
  can take very long ([`proved-core/`](proved-core/README.md#the-command-verify)). It cannot make a wrong yes.
- Pass conditions for milestones S1 and S2, worded after the statements had been compared. S1 is met: ✱4·21 has the text of set.mm's `bicom`. S2
  is in progress. The comparison is this project's own, its programs and tables are not published, and nobody has repeated it independently.

### Changed

- [`checker/corpus/`](checker/corpus/README.md): both lists made again with checker 0.6.0; until now they were of 0.3.2. 72 rows have another outcome. Of the 170
  fixtures the checker accepts, official Lean 4.36.0 refuses two, each over the name of a bound level parameter only. A known fault of the
  checker wrongly refuses two valid fixtures; its cause is now measured for both.
- [docs/upstream.md](docs/upstream.md) and [docs/progress.md](docs/progress.md): con-leche at its commit `2605918` gives the same verdicts on the first subject and
  its 22 altered copies as at `4d39834`, which this project stays at.
- Milestone S2's title, which said "certified in set.mm". The notes of milestones A, PC3 and BF1 to BF5 and of three taken-in tasks.
- `README.md`, the pages under `docs/` and the READMEs of the directories concerned: what was said to hold only of named files, or of no
  file in general, now points to the theorem for every file.

## [0.14.0] - 2026-12-22

Theorems of the kinds that release 0.12.0 proved are now also proved for a file with all 28
propositions of ✱9; the ✱9 file until now has 27 (milestone BF5). ✱9·31 is in it only under the definitions of "or" as
printed; the other 27 are stated for every reading; `String` is swapped for `Nat`. **Lean proves, with no assumption about a program, that
the file's declarations follow the rules of con-leche's fragment, that its inductive types' records agree with the generated ones
on named fields (for three types only after Lean's binder annotation `outParam` is removed), that the file has a model in Mathlib's `ZFSet.{3}`, and
that after it no closed term within a stated bound proves `False`.** Constants with level parameters are covered only at
listed level values, sorts below 3: 204 constants, at 332 listed entries, each a constant with its level values. For the three types with `outParam`, that the file's own recursor type is
definitionally equal to the generated one is not proved. The compiled proved core does not accept this file, nor does the checker in
`checker/`, and none of these theorems is about either program. A model, not a derivation. The model goes through this project's edited copy of con-leche's
proofs, which its authors have not endorsed. Still outside Lean: that the Lean term is what the file says, how the file was cut from the Principia formalization and
`String` swapped, and that the reader's terms for 142 projections and for the numbers 0 to 4 mean what they replace.

### Added

- Milestone BF5, met: in [`kernel-acceptance/`](kernel-acceptance/README.md#the-full-9-file-and-why-it-could-be-done) 0.3.0, with its
  `link/` 0.4.0, the derivations for the file's 657 declarations, seven theorems, their
  tests, and two files that must fail. nanoda, a separate checker, accepted the proofs of two facts with everything they
  depend on: that the declarations follow the rules, and that the records of the inductive types agree. The two theorems about the model use both,
  the four about `False` use the first only, and the seventh, that `outParam` is stored as the identity, uses neither. nanoda was not
  run on the seven theorems.
- `bounded-fragment/link/` 0.4.4: the file as a Lean term, its list of level values and the checks of that list, and a theorem
  that ✱9·31 is stored in it, at the statement written out there.
- [docs/progress.md](docs/progress.md#new-in-release-0140): what is new, with the limits, and why it could be done now.

### Changed

- **Licence tags.** Seven files published under MIT OR Apache-2.0 repeat or restate parts of con-leche's text, which is under
  Apache-2.0. They are now under Apache-2.0 only, and each says which parts. One step of a proof: `proof-slice/ProofSlice/EndToEnd.lean`,
  `NoProofOfFalse.lean` and `NoProofOfFalseRun.lean` in `bounded-fragment/link/BoundedFragmentLink/`, and
  `kernel-acceptance/link/KernelAcceptanceLink/General.lean`. Clauses of its check of an inductive type: `proved-core/ProvedCore/Induct.lean`.
  Its ordered pair and several statements: `proved-core/ProvedCore/IndModel/TupleTag.lean`. Two lemmas:
  `bounded-fragment/BoundedFragment/Census.lean`. Comments only.
- `kernel-acceptance/`: the driver tries up to 40,000 numberings of a file's names, where it tried 400; this file needs more
  than 400. The driver is not trusted. The theorems about the other files are unchanged.
- `README.md`, [docs/progress.md](docs/progress.md), [docs/approach.md](docs/approach.md), [docs/maintaining.md](docs/maintaining.md), the notes of milestones A, BF2 and
  BF4 and of the taken-in task `lk-checker`, the READMEs of the directories concerned and a comment in `Star9End.lean`: what was said of ✱9·31 is now said of the file
  without it, and points to the file with it.
- Comments in eight Lean files about the first three files, in `bounded-fragment/link/` and `kernel-acceptance/link/`, and the note of milestone BF1: the
  counts 32, 244 and 197 are of pairs of a constant and its level values, not of level values; that `Star9` means the file without ✱9·31 is said of the
  module at hand only; and what is not proved about `outParam` is said in one more place.

## [0.13.0] - 2026-12-22

The first subject now also has a model that needs none of the universes con-leche's proof uses (milestone U). The file is 195 of the 218
theorems of ✱1 to ✱5 on this project's list, with `String` swapped for `Nat`. **The result's label is "ZF-style axioms stated in
Lean", and it is not a result in plain ZF.** Lean proves that in every structure satisfying 28 stated laws, with
no inaccessible cardinal, no replacement and no choice among them, each of the file's constants lies in the set its type denotes, at
every level value, and so does every definition's value and every proof. That ZF without choice proves each of the 28 laws is an argument on
paper, [docs/zf-laws.md](docs/zf-laws.md): this project's own reviews read it, and no proof checker has checked it. The
proof from the laws uses Lean's logic, which is stronger than ZF. It is about this one file, says nothing about the
checker in `checker/`, and is a model, not a derivation.

### Added

- Milestone U, met: [`zf-stages/`](zf-stages/README.md), a new directory with the laws, the proof, the first subject's
  theorems, and one structure that satisfies the laws, built in Mathlib's `ZFSet`. The proof is an edited copy
  of con-leche's, which its authors do not maintain and have not endorsed.
- [`metamath-harness/`](metamath-harness/README.md): `check_ramified.sh` and three more scripts with their test, and the results of
  2026-12-22 on `pm.mm` and the Principia formalization's two ramified databases at its commit `1679157`. All six verifiers
  accept the proofs of the three files and reject every copy with a fault in a proof, a statement or a condition; they accept a copy with a false
  rule added, since a verifier takes the assumptions as given. 420 verdicts, each as expected; mmj2's separate grammar pass
  refuses the notation of `pm-ramified-compr.mm`. The proofs follow from each file's assumptions; whether those are
  Principia's was not judged. No milestone is met by this.
- [docs/speed.md](docs/speed.md) and [`speed-test/`](speed-test/README.md): five Lean checkers run on the same four files
  and timed where they accept, with the script and every run. This project's two programs are the slowest on the ✱9 file, at 63 and 72 times con-leche's processor time,
  and decline the whole Principia export. The machine was shared and busy, and the programs check different things.
- [docs/progress.md](docs/progress.md#new-in-release-0130): what is new, with the limits.

### Changed

- Milestone U's title. It said "built from plain ZF", which is more than was shown; it now names the stages of the cumulative hierarchy and
  carries the label. Its pass condition is unchanged.
- Milestone B1 is in progress. Its pass condition was worded after the results were seen, and says so. One clause is not met:
  that the script asks each program for one thread; three of the five have no option for it. Besides, three of the four files
  were not published then, so others could not repeat those runs.
- `metamath-harness/build_verifiers.sh` 1.1.0 pins all six verifiers, where until now it fetched five of them from their
  default branches. `verify_matrix.sh` 0.3.0 can run mmj2 without its grammar pass; no rule for reading a verdict changed.
- `README.md`, [docs/approach.md](docs/approach.md), [docs/upstream.md](docs/upstream.md), [docs/maintaining.md](docs/maintaining.md) and a note
  on the taken-in task `mm-2`: what gate U's outcome and the ramified files change in them.

## [0.12.0] - 2026-12-22

The theorems about three files are now also proved without assuming that a program accepts
the file. The files are the first subject (195 of the 218 theorems of ✱1 to ✱5 on this project's list,
with `String` swapped for `Nat`), the same with `String` kept, and ✱9 without ✱9·31 (27 of its 28
propositions, ✱9·31 absent in every form, with the swap). The model theorem and the "no proof of `False`" theorems had one condition that was met
outside Lean, by running a program: that the compiled proved core accepts the file. **For the first
subject, the first subject with `String` kept, and ✱9 without ✱9·31, Lean now proves what that
condition was used for: the file's declarations follow the rules of con-leche's fragment, and its
inductive types' records agree with the generated ones on named fields (with `String` kept, for six
types only after Lean's binder annotation `outParam` is removed).** It is not proved that the
proved core accepts the files, and nothing here is about the checker in `checker/`, which still has no
soundness proof. The other limits stand: a model, not a derivation; constants with level parameters
only at listed level values; "no proof of `False`" only for closed terms whose sorts are below 3 and whose
constants occur at those values; and what the files leave out, as above. The model goes
through this project's edited copy of con-leche's proofs, which its authors have not endorsed. Still outside Lean: that each Lean term is what its file says, how the files were
cut and `String` swapped, and that the reader's terms for projections and number literals mean what they replace.

### Added

- Milestone BF4, met: [`kernel-acceptance/`](kernel-acceptance/README.md), a new directory. For
  each of the three files, derivations by con-leche's rules for every declaration, written by an
  untrusted program and checked by Lean's kernel; and from them the 19 theorems of
  `bounded-fragment/link/` 0.4.3 about these files that had the condition, proved without it and with
  nothing else changed (one of the 19 comes from a separate evaluation by Lean's kernel). nanoda, a separate checker,
  accepted the two facts of each file with everything they depend on; it was not run on the 19 theorems.
- [docs/progress.md](docs/progress.md#new-in-release-0120): what is new, with the limits.

### Changed

- `README.md`, [docs/progress.md](docs/progress.md), [docs/approach.md](docs/approach.md), the
  notes of milestones A and BF1 to BF3, and the READMEs of `bounded-fragment/`, `bounded-chain/` and
  `proved-core/`: the condition is stated where it still holds, and its removal where it does not.
- `bounded-fragment/link/` 0.4.3: its generators no longer write the path of an unpublished design
  record into the header of the files they generate. The four `Decls.lean` files changed in that comment only;
  no theorem changed.

## [0.11.0] - 2026-12-22

The two programs cover more of Lean, and the model theorem now holds for two more files:
the first subject (195 of the 218 theorems of ✱1 to ✱5) with its `String` kept, and ✱9
without ✱9·31 (27 of its 28 propositions; ✱9·31 is absent in every form), with `String`
swapped for `Nat`. For those two and the first subject as it was there is also a "no proof of
`False`" theorem within a stated bound. **All of these theorems have a
condition that is met outside Lean: that the compiled proved core accepts the file.** The
checker in `checker/` still has no soundness proof.

### Added

- Milestone PC4, met: `proved-core/`
  0.7.0 and `checker/` 0.6.0 check K-like reduction, recursors from which Lean removed its
  binder annotations (`outParam` and three others), function-valued recursive fields, and
  number literals. A file with a number literal is accepted only if its `Nat` and its listed
  `Nat` operations have the text of Lean 4.34.1's own; that check is in the reader, outside
  the proofs, and it declines many genuine files too.
- Milestone BF2, met: given acceptance, the first subject
  with `String` kept (726 declarations) and the ✱9 file (361) each have a model in Mathlib's
  `ZFSet.{3}`. Constants with level parameters are covered only at listed level values: 165
  constants at 244 entries, and 103 at 197. The ✱9 file has 27 of ✱9's 28 propositions, each
  stated for every reading; ✱9·31 is not in it in any form. A model, not a derivation.
- Milestone BF3, met: given acceptance, after each of the
  three files no closed term whose sorts are below 3 and whose constants occur only at the
  listed level values has a type equal, in con-leche's typing rules, to `∀ p : Prop, p`. It
  does not say that Lean is consistent.
- `bounded-fragment/link/` 0.4.2: the two new files as Lean terms, a small test file, and the
  theorems above.
- [docs/upstream.md](docs/upstream.md): con-leche-hol, a HOL4 version of the con-leche
  theorem that the model statement of `proved-core/` uses, built and checked by us on
  2026-12-21.
- [docs/progress.md](docs/progress.md#new-in-release-0110): what is new, with the limits.

### Changed

- **`BlockMatches` means something else than in the versions published before**, and the
  published theorems `run_accepts`, `run_model`, `run_blocks_faithful`, `run_model_bounded`
  and `firstSubject_model` use it. It now compares a file's recursor with the generated one
  after Lean's binder annotations are removed from the generated one (with one exception, in
  [proved-core/README.md](proved-core/README.md)). Where nothing is
  removed, which includes every inductive type of the first subject, it means what it meant
  (proved). The hypothesis of these theorems is now acceptance by proved-core 0.7.0.
- Milestone E2 is met: con-leche, con-ron and con-agua each accepted the export of the
  Principia formalization's release 3.0.0 and rejected two bad files, and the axioms of all
  their main theorems were printed ([docs/verification.md](docs/verification.md)).
- `README.md`: the paragraph on alpha code is now a short account of what is proved, on what
  condition, and a list of the directories.
- `checker/README.md`: a list of valid files that both programs wrongly refuse, and of files
  on which they differ from official Lean.
- `checker/Checker/Induct.lean`, `proved-core/ProvedCore/InductSpec.lean` and the two new
  `NatPin.lean` files are under Apache-2.0 only: the first two now hold three functions adapted
  from con-leche, the others text of Lean's own library.
- The published copy of checker 0.3.2 stays in `proved-core/vendor/`, where the proved core
  reads and compares with it; `checker/` is now 0.6.0.

### Fixed

- Files that declare `outParam`, `semiOutParam`, `optParam` or `autoParam` as something other
  than the plain identity function are no longer accepted. Official Lean removes these names
  without looking at their definitions ([lean4 issue 15704](https://github.com/leanprover/lean4/issues/15704), closed: the kernel assumes the official prelude),
  so it refused test files that unpublished versions of our two programs, con-leche (`4d39834`)
  and nanoda (`0da9f98`) accepted. We found no false statement accepted this way. The versions
  published before have no such check.
- `bounded-fragment/`: the check that compares our edited copy with con-leche's
  original allowed any extra premise of certain shapes. A review found that a wrong one would
  have passed. It now compares each with a list read by hand. The reviews found no theorem made empty by such a premise.
- The note on milestone C1 said that this project's own run on the Principia export was still
  pending.
- `README.md` and [docs/verification.md](docs/verification.md) described the runs of
  upstream's checkers as still to be done.

## [0.10.1] - 2026-12-21

Corrections only. No code changed. The two that matter most: several statements about other
projects were too strong or out of date, and the plain ZF goals are for one named file, not
for every file the checker accepts.

### Fixed

Statements about other projects, in [docs/upstream.md](docs/upstream.md) unless another page
is named:

- con-leche: the summary said that it is proved not to accept a proof of `False`. It now
  states the theorem with its conditions: a set theory is assumed, the runs are modelled, and
  the corollary about `False` covers one stated file shape.
- con-leche's possible finite chain of universes was called gate U from the other side. A
  finite chain is a step towards plain ZF, not plain ZF.
- con-ron and con-agua: their proofs reuse con-leche's soundness proof, so they are not
  independent proofs; the page now says so, and says what each theorem is about (a Lean
  translation of the Rust driver; an assembly file in a Lean model of x86-64).
- con-ron: the extra axiom its main theorems depended on, beyond Lean's standard three,
  belongs to the commit built here, `62cd8ab`. Upstream removed it on 2026-12-02. Also corrected in [docs/verification.md](docs/verification.md) and
  [docs/progress.md](docs/progress.md).
- con-agua was called the nearest thing to a smaller reimplementation. It
  reimplements con-leche's checking algorithm for exported files. [docs/approach.md](docs/approach.md) called it machine code; the proof is
  about an assembly file.
- metalean: its README's claim about what the checker accepts and its consistency result are
  now given as two separate statements, the second with its conditions.
- lean4lean-model was said to hold theorems. It states one target theorem, not proved there.
- Lean4Lean: the row now also says that its main theorem does not cover an environment that
  contains an inductive type, and that it declares axioms.

This project's own statements:

- Milestone A was shown as not started and undecided. This project decided what
  acceptance must imply on 2026-11-28, so it is in progress; the exact theorem is not written yet.
- Milestone N2 and [docs/progress.md](docs/progress.md) listed Nat literal arithmetic among
  the features measured by switching them off. That run failed, and string literals could
  not be switched off. The pass condition now names that limit.
- Gate U and lane Z are about the first subject, one named file, not every file the checker
  accepts. A note on the taken-in milestone `ms-fragment-zf` gives this project's written
  argument, not machine-checked, that if ZF is consistent, ZF cannot prove that every file
  con-leche's fragment accepts has a classical model.
- Gate U's proposed wording left out that `List` is also eliminated at level 0, and did not
  say why its sorts go to level 3 when the subject's own reach level 2. The sentence on those
  sorts in `proved-core/README.md` is corrected too.
- The Rocq trial ran 19 wrong copies, not 11: 14 rejected, two of them by a crash, and 5
  accepted.
- [docs/approach.md](docs/approach.md) said the three upstream proofs would be checked later;
  all three were built on 2026-11-29.
- `README.md`, *Licence*: 37 files that are under Apache-2.0 only were not listed.
- `metamath-harness/README.md`: only 9 of the 21 assumptions were compared with Principia's
  text as quoted; the other 12 have none.
- `checker/README.md`: on 5 of the 12 reader fixtures this checker's exit code differs from
  con-leche's.
- `proved-core/README.md`: of the eight stricter rows, seven involve `Nat` and `Nat.zero`: five
  in a constructor's type and two in a theorem's type.
- `derivation-certificates/star9/README.md`: a third argument that is not machine-checked is
  now named as one. `derivation-certificates/README.md`: a missing toolchain step.
- [docs/progress.md](docs/progress.md): the first proof that is planned is the one about the
  checker itself; and, there, in milestone BF1 and in the 0.10.0 entry below, the byte
  comparison is made after the generated header comment is rewritten.
- The note on the taken-in task `lk-checker` now mentions BF1.
- [docs/maintaining.md](docs/maintaining.md): the rule for dates says where a California date
  stands alone.

## [0.10.0] - 2026-12-03

### Added

- Milestone BF1: if the proved core (`proved-core/`, a re-implementation of the checker's
  checks, not checker 0.3.2) accepts every declaration of the first subject, the subject's
  stored constants have a model in Mathlib's `ZFSet.{3}`, using the bounded classes of
  milestone BC1 at bound 3, with no assumed universe structure. Acceptance is established
  by running the compiled proved core, outside Lean, and the tie of the theorem's Lean term
  to the subject's export file is checked outside Lean (regeneration, byte comparison
  after rewriting the generated header comment, a round trip). The 382 constants without level parameters get con-leche's unrestricted
  model clause; the 17 level-generic ones are modelled only at 32 listed valuations. A
  model, not a derivation; not about plain ZF. The edited copy of con-leche's fragment is
  this project's; con-leche's authors do not maintain it and have not endorsed this use.
- [`bounded-fragment/`](bounded-fragment/README.md), version 0.1.0, with its link package
  `bounded-fragment/link/` 0.1.0: an edited copy of con-leche's proof fragment whose
  universe laws hold only up to a bound, the fragment's soundness and model theorem
  restated over bounded level valuations, a level census, the link to `proved-core/` and
  `bounded-chain/`, the first subject as a Lean term, the end theorems, the comparison of
  the copied modules' declarations with con-leche's, the tests and must-fail files.

### Changed

- [docs/progress.md](docs/progress.md): *Where it stands* updated for the above; the BC1
  paragraph no longer says that no soundness theorem over the bounded classes exists, and
  the PC3 paragraph no longer says that no model statement over them exists.
- [docs/approach.md](docs/approach.md): the introduction to the proposed pass conditions
  mentions BF1.
- Milestone BC1: its title no longer says that no soundness theorem over the bounded
  classes exists, and its note points to BF1.
- `README.md`: `bounded-chain/` and `bounded-fragment/` in the paragraph on alpha code and
  in *Repository layout*.
- `bounded-chain/README.md` and `proved-core/README.md`: the sentences saying that no
  soundness or model theorem over the bounded classes exists now point to
  `bounded-fragment/`.
- [docs/maintaining.md](docs/maintaining.md): the list of code directories.

## [0.9.0] - 2026-12-03

### Added

- Milestone DC2: each of the 28 numbered propositions of ✱9 in the Principia formalization
  (release 2.0.0, commit `757ca2d`) re-derived in Lean from a checked derivation
  certificate under reading A (`Reading.printed`), at the formalization's own declared
  type, with no axiom. One direction only: a certificate the checker accepts yields the
  formalization's theorem; no equivalence is claimed. Not a result about this project's
  proof checker.
- [`derivation-certificates/star9/`](derivation-certificates/star9/README.md), version
  0.3.0, with its fidelity package 0.1.3: the first-order system `Deriv9` (the primitive
  propositions ✱9 uses, as rules),
  the certificate checker `check9` and `check9_sound`, the 28 certificates and the
  derivation of the tautology ✱9·31 uses, the closed theorems, the scope test, the link
  `link` to the formalization's `Thm9`, the 28 restatements, the checks on them, the tests
  and must-fail files.
- Milestone BC1: bounded versions of con-leche's three set-theory classes, and instances of
  them for the bounds 3 and 4 in Mathlib's `ZFSet` with no hypothesis. No soundness theorem
  and no model theorem over the bounded classes exist yet.
- [`bounded-chain/`](bounded-chain/README.md), version 0.1.1: the three bounded classes,
  their link to con-leche's classes, facts read off the chain, the instances, the
  class-shape check, the audit of the instances and the negative controls.

### Changed

- [docs/progress.md](docs/progress.md): *Where it stands* updated for the above; the
  paragraph on milestone PC3 no longer says that no bounded construction exists here.
- `proved-core/README.md`: the sentence saying that no bounded version of the fragment's
  statements exists here now points to `bounded-chain/` and says what does not exist yet.
- `derivation-certificates/README.md`: a row for `star9/` in its table of files.
- [docs/maintaining.md](docs/maintaining.md): the list of code directories.

## [0.8.0] - 2026-12-02

### Added

- Milestone DC1: for each of the first subject's 195 theorems, a Lean theorem whose
  statement is the subject theorem's own declared type, proved with no axiom
  and without citing any theorem of the subject: 193 from derivation certificates checked
  by a small checker that is proved sound (the certificates were extracted from the
  subject's exported proof terms), 2 by induction from those. A result about those 195 statements, not about this project's proof checker.
- [`derivation-certificates/`](derivation-certificates/README.md), version 0.1.2: the
  hand-written derivation system (`Deriv`), the certificate checker and `check_sound`, the
  193 certificates and `lib_check`, the closed theorems, the two theorems about contexts,
  the tests and must-fail files, and the package `fidelity/` (`thm_iff_deriv`, and the 195
  results at the subject's own types).
- In [`proved-core/`](proved-core/README.md), version 0.4.1:
  `vendor/con-leche-fragment-4d39834/`, an unchanged copy of the 74 files of con-leche
  that the package uses, at con-leche's commit `4d39834`, with its `LICENSE`.

### Changed

- `proved-core/` builds con-leche's proof fragment from that copy; until 0.4.0 it fetched
  the same commit when built. No Lean statement and no check changed. Its README, the
  repository README's *Licence* section and con-leche's row of
  [docs/upstream.md](docs/upstream.md) now say that the target is a pinned, unchanged copy,
  that upstream gives the fragment no stability guarantee, and that con-leche's authors
  do not maintain the copy and have not endorsed this project's use of it.
- [docs/approach.md](docs/approach.md): the paragraph on the unproved step from truth in a
  model to a derivation now names what exists for the first subject's 195 statements (the
  certificates above), and says it is not that step.
- [docs/progress.md](docs/progress.md): *Where it stands* updated for the above.
- `checker/README.md` and `proof-slice/README.md`: one sentence each on the pinned commit
  being the target.

## [0.7.0] - 2026-12-02

### Added

- Milestone PC3: the assumption of PC2's model statement reduced to an instance of
  con-leche's set-theory class, of its chain of universes, or (for Mathlib's `ZFSet`) ω
  strongly inaccessible cardinals. A reduction, not a removal: every statement is
  conditional, and none is a result about plain ZF.
- In [`proved-core/`](proved-core/README.md), version 0.4.0: `ProvedCore/IndModel/`
  (`indLibOfUnivLib`, `univLibOfSetTheory`, `run_model_of_univLib`,
  `run_model_of_setTheory`), `ProvedCoreTests/IndModelAudit.lean`, and the separate Lake
  package `bridge-mathlib/` (`run_model_of_omegaInaccessibles`). Its README gains a
  section on why the assumption is not removed: a written argument, not machine-checked,
  with its two premises and its limits.
- A note on the taken-in task `rocq`: Rocq, through rocq-lean-import, accepted the first
  subject and serves as a third opinion on proofs and types only.
- On con-leche's row of [docs/upstream.md](docs/upstream.md): the re-measurement at its
  commit `f619b39`, and a link to a related issue.

### Changed

- [docs/approach.md](docs/approach.md): the proposed pass conditions no longer say that
  truth of an accepted `PM.Thm φ` in a model gives a derivation of φ. That step needs a
  lemma this project has not proved; the page now says so, and the short forms in the
  milestone table follow.
- [docs/progress.md](docs/progress.md): *Where it stands* updated for the above.
- The generated tables no longer print an "As of" date line, and the hand-written "As of"
  line and date-convention sentence are gone from [docs/progress.md](docs/progress.md);
  `scripts/render.py` is version 1.8.0.

### Removed

- From [proved-core/vendor/README.md](proved-core/vendor/README.md), the paragraph on
  what that directory held in an earlier release.

## [0.6.0] - 2026-12-02

### Added

- Milestone PC2, met on 2026-11-30: a re-implementation of checker 0.3.2's checks,
  inductive blocks and ι included, proved against con-leche's fragment. On the first
  subject it accepts all 399 declarations. It is separate code, not a proof about checker
  0.3.2; its model statement assumes an instance of con-leche's `IndLib` that neither
  con-leche's fragment at the pinned commit nor this project supplies; the reader, the
  projection rewrite, the report and Lean's compiled code are trusted; mutual and nested inductive blocks are declined; its agreement with checker
  0.3.2 was measured, not proved.
- Milestone P, the end goal of lane P (soundness against the ramified theory of
  Principia), not started; the taken-in tasks `lk-ram-red` and `lk-ram-nored` now name it
  as related.
- In [docs/approach.md](docs/approach.md), proposed pass conditions for gate U, lane Z
  and lane P, labelled as proposed wording; the milestone table's cells for U, Z and P
  carry a short form.

### Changed

- [`proved-core/`](proved-core/README.md) replaced by version 0.3.3 (it was 0.2.0, a
  re-implementation of checker 0.2.0's definition and theorem checks only). New files:
  `ProvedCore/Induct.lean`, `InductSpec.lean`, `Iota.lean`, `Lists.lean`, `Proj.lean`,
  and two lists under `ProvedCoreTests/`. Its vendored reader and comparison are now the
  small checker 0.3.2 (`proved-core/vendor/small-checker-65a990d/`, the build files of
  this repository's `checker/`); the vendored copy of checker 0.2.0 is removed. Its README
  is rewritten, with figures from a run of the published copy on 2026-12-02.
- [docs/progress.md](docs/progress.md): *Where it stands* updated for the above.
- The README's sentence on `proved-core/` and its layout line; the sentence on
  `proved-core/` in [checker/README.md](checker/README.md); the note on the taken-in task
  `lk-checker`.

## [0.5.0] - 2026-11-29

### Added

- [`proved-core/`](proved-core/README.md), alpha: a Lean development, version 0.2.0, a
  re-implementation of checker 0.2.0's definition and theorem checks, proved against
  con-leche's fragment: every definition and theorem it accepts is proved to satisfy
  con-leche's `DefOk`/`ThmOk` against the declarations before it; inductive-block members
  and declined declarations are unchecked assumptions. It vendors the small checker's
  version 0.2.0 as its reader and as the core it is compared against
  ([proved-core/vendor/README.md](proved-core/vendor/README.md)); its agreement with that
  core was measured on the first subject and on 11 altered and control files, not proved.
  It is not a proof about the checker now in `checker/`.
- Milestone PC1 (that re-implementation and its proof) met on 2026-11-29, with its pass
  condition worded.
- In [`metamath-harness/`](metamath-harness/README.md): `verify_matrix.sh`, `mmlib.py`,
  `axiom_audit.py`, `make_mutants.py`, `unfold_db.py` and `unfolded_control.py`, the
  scripts of an independent check of the companion project's `pm.mm` (✱1 to ✱5 in
  Metamath) as published at its commit `7c9b1fa` (an earlier run was on its commit
  `4aae893`, the same file outside its comments), and a section on what that check
  measured and what it does not show. `verify_matrix.sh` is version 0.2.0, whose verdict
  rule for metamath.exe, smetamath and mmj2 also needs exit status 0 and, for the first
  two, the line that shows the run finished.
- Notes on the taken-in tasks `mm-1` (the database it names is public in the companion
  project; that project's roadmap still records the task as not started, so its state is
  not changed here) and `lk-checker` (now also related to PC1).

### Changed

- [`checker/`](checker/README.md) replaced by the small checker's version 0.3.2, which
  checks inductive blocks and implements ι-reduction. On one run it accepted all 399
  declarations of the first subject (exit 0); 106 of 106 checks of that run passed. Its
  README now says what four independent code-reading reviews of versions 0.3.0 to 0.3.2
  found: three defects in 0.3.0, the first two fixed in 0.3.1, and two narrower routes to
  the third that 0.3.1 left, closed in 0.3.2; the review of 0.3.2 reported no new finding. Each fix has a test. New
  in the directory: `Checker/Induct.lean`, `Tests/ReaderTests.lean`,
  `corpus/check-corpus.tsv` and `corpus/fixtures-reader/` (twelve fixtures). No soundness
  proof of the checker exists.
- [docs/progress.md](docs/progress.md): *Where it stands* rewritten for the above; the
  checker implements parts of K.1 to K.5, and K.1 to K.6 stay recorded as not started.
- The README's sentence on the checker's state, its list of alpha directories and layout,
  and its licence section, which now also name `proved-core/` and
  `checker/corpus/check-corpus.tsv`.
- [docs/maintaining.md](docs/maintaining.md) names `proved-core/` among the code
  directories, and K.4 among the milestones the checker implements in part. Its rule for
  dates now says that dates from release 0.5.0 on are California dates, with the UTC date
  beside them where it differs, and that earlier entries are UTC dates (it said UTC before);
  the same rule is stated on [docs/progress.md](docs/progress.md). Earlier entries are not
  re-dated.

## [0.4.0] - 2026-11-29

### Added

- The first checker, proof-slice and harness code, published as alpha, work in progress:
  - [`checker/`](checker/README.md): the small checker, version 0.2.0, with its tests and
    the list of con-leche's fixtures (`corpus/`). On one run on 2026-11-29 it accepted 367
    of the 372 definitions and theorems of the first subject, including 192 of the 195
    theorems, with the subject's six inductive blocks taken as assumed, not checked; the
    subject as a whole is not accepted. No soundness proof of it exists yet.
  - [`proof-slice/`](proof-slice/README.md): a small proof experiment, version 0.1.0, over
    con-leche's proof fragment. It is not the checker.
  - [`metamath-harness/`](metamath-harness/README.md): the scripts and fixtures that build
    and run six Metamath verifiers, as used for milestone M1. Five of the six verifiers are
    fetched from their default branches, not pinned.
- A paragraph on the published code in [docs/progress.md](docs/progress.md), and a section
  on the code directories in [docs/maintaining.md](docs/maintaining.md).

### Changed

- The README no longer says the repository holds no checker: it points to the three alpha
  directories and adds them to the layout, and links the companion text-audit project.
  Its licence section now offers MIT OR Apache-2.0 for the material written for this project, and says that the columns of
  `checker/corpus/corpus.tsv` taken from con-leche's test lists are under Apache-2.0.
- The README may now also change when a code directory is first published, and a
  milestone's pass condition is written down before the milestone is marked started, code
  for it possibly earlier ([docs/maintaining.md](docs/maintaining.md)).

## [0.3.0] - 2026-11-29

### Added

- This record is now the one milestone board for the checking work of the Principia
  formalization in Lean. `data/checking-taken-in.json` holds the 23 tasks of that
  formalization's roadmap group *Checking underneath* and its two milestones that group
  reaches, as recorded at its commit `e17bcd9`, each task mapped to this record's
  milestones where one covers it or is related. [docs/progress.md](docs/progress.md) shows
  them under three headed sections: *Lean's kernel fragment verified*, *The derivations'
  fragment of Lean grounded in ZF* and *Other checking work*. The states are that roadmap's,
  copied, not upgraded: 2 done, 21 not started.
- Milestones B1 (timing the checkers on the same inputs) and T1 (a proof about nanoda
  itself), both beside the main work and neither a gate.
- A row in the summary table for the tasks taken in, and one sentence and link in the
  README.
- `scripts/render.py` 1.7.1: the `progress-checking` block, and validation of the new
  data file, including that every milestone id in its `covered_by` and `related` lists
  exists in `data/milestones.json`, that no taken-in milestone id is listed twice, and that
  the section headings stay unique on the page as GitHub anchors. A multi-line pass
  condition is block-quoted on every line.
- `scripts/render.py` 1.7.2: the parent heading *Checking work for the Principia
  formalization* must also be unique on the page as an anchor, and a pass condition with
  CRLF or CR line breaks renders as a re-read of the page reads it.

### Changed

- Lane P in [docs/approach.md](docs/approach.md) is worded as the plan has it: three forks,
  with reducibility, without it, and without it plus extensionality.
- A paragraph on the order of foundations in [docs/approach.md](docs/approach.md): the
  first soundness proof is planned on the base con-leche's proof uses; plain ZF, set.mm and
  the ramified theory are separate goals worked beside it.

## [0.2.0] - 2026-11-29

### Added

- A fourth verification state, *differs*: run, and the result matches upstream's own
  documentation but not this project's criterion. `scripts/render.py` 1.6.0 accepts it.
- Results in `data/verification.json`: con-ron (`62cd8ab`) and con-agua (`472e4a8`) built
  and their axioms printed; reject-bad passes for all three checkers. con-agua's axioms step
  passes; con-ron's is *differs*, because Lean printed the fourth axiom its OVERVIEW
  documents. accept-good stays pending for all three.
- Milestone N3 (the slicer) met on 2026-11-29, with its pass condition worded.
- A short section on the order of work in [docs/approach.md](docs/approach.md).

### Changed

- Milestone E2's evidence and note: all three checkers built and their axioms printed; the
  runs on the Principia export are still pending.

## [0.1.0] - 2026-11-29

### Added

- The record: README, progress, upstream, verification, approach and maintaining pages.
- `data/milestones.json` (20 milestones, 6 met), `data/upstream.json` (9 related projects
  and the Lean Kernel Arena's 36 checkers by code family: 5 with a proof about the checker,
  1 partial verification, 30 differential only), `data/verification.json` (three checkers:
  con-leche's build and axiom print steps pass at `4d39834` and its accept-good and
  reject-bad steps are pending; every step is pending for con-ron and con-agua).
- `scripts/render.py` 1.5.0 and `scripts/charts.py` 1.1.1, which draw the generated tables
  and the light and dark charts from the data.
