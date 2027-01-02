# Proof checking across foundations

A progress record for a hobby research project: a small proof checker for the fragment of
Lean that the Principia Mathematica derivations use, and theorems in Lean about what its yes means.
Plain ZF, Metamath's [set.mm](https://github.com/metamath/set.mm) and the ramified type theory of
Principia Mathematica itself are further goals.

**The checker is the proved core, [`proved-core/`](proved-core/README.md)**, published as alpha code. Lean proves
that what its checking function accepts follows the rules that [con-leche](docs/upstream.md), a verified checker for Lean made by others, publishes as its
proof fragment, with a few additions named below. An older
program came before it, [`checker/`](checker/README.md), of which this project has no soundness proof. That one is kept as history, with its
results.

**What a yes of the checker's command `proved-core verify` means.** This is a theorem in Lean, for every file. (There are two kinds of yes. This is about the first, by con-leche's rules; the first line of its answer begins `ACCEPTED: all`. Level values are values of universe levels.)

> If `proved-core verify` says yes to a file, the file's bytes are exactly one export, that is, what Lean's exporter
> lean4export, as this project describes it in Lean, writes for one header and one list of records, and for no other;
> its proofs, with projections, numbers and strings written out, follow con-leche's rules for Lean, to which this
> project adds that Lean's own axioms and quotient constants may be used; its declarations have a model in Mathlib's
> set theory, at a limited range of level values; no theorem of the file states one of three kinds of false statement;
> and seventeen constants that Lean's kernel computes or compares by name are Lean's own, if the file declares them.
> Lean proves this of the function that the program runs on the bytes. That the compiled program computes this
> function is trusted; the program's reader is not, any more. A yes does not say that Lean's kernel would accept every
> statement and every proof in the file, nor that the file is complete.

[The full statement, what is still trusted, and what a yes does not say](docs/progress.md#a-yes-is-about-the-bytes-of-the-file). [What a yes rests on](docs/what-a-yes-rests-on.md), in tables: what could go wrong, and what Lean's kernel does by itself.
It is not a result about plain ZF, not about Lean as a whole, and a model is not a derivation in Principia's system.
The [second kind of yes](docs/progress.md#a-second-kind-of-yes-structure-eta) adds structure eta for definitions and theorems, a rule of Lean's kernel that con-leche's proof fragment does not have. The exit code is 0 for both kinds.

**Who has read it.** AI reviewers from two families of models have read these pages, the statements of the main theorems and parts of the code. No expert has reviewed this repository: no logician, no set theorist, and none of Lean's or con-leche's authors, as far as we know. Corrections, issues and pull requests are welcome.

Checking a proof in Lean means trusting Lean's kernel. The aim here is a much smaller
checker, covering only what those derivations actually use, whose soundness is itself
proved, and proved in more than one system, so that no single checker is the only thing
vouching for the result. The subject is the Lean development of Principia Mathematica in
[principia-mathematica-lean](https://github.com/willmcginnis/principia-mathematica-lean), and
the checking work of its roadmap is tracked here,
on [docs/progress.md](docs/progress.md#checking-work-for-the-principia-formalization).
A companion project checks digital transcriptions of the printed text against scans of the
printed books:
[principia-mathematica-text-audit](https://github.com/willmcginnis/principia-mathematica-text-audit).

**Since release 0.22.0 a file can have opaque constants** (milestone EF11).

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

[The statement in full, and what it does not say](docs/progress.md#opaque-constants).

**All numbered propositions that one release of the Principia formalization proves** (milestone EF12, release 0.22.0).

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

[The statement in full, the premises, and what it does not say](docs/progress.md#all-numbered-propositions-of-one-release-with-a-proof-that-leans-own-kernel-checked).

**The propositions of ✱2 to ✱5 over ZF-style axioms stated in Lean** (milestone U2, release 0.23.0).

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

[The statement in full, and what it does not say](docs/progress.md#the-188-propositions-of-2-to-5-over-the-same-laws).

**Related results**, each with its statement, its conditions and its limits:

- two tests that the program makes after a yes: [does another reading of the file cover more](docs/progress.md#what-a-yes-covers-and-how-projections-are-written-out), and [do the file's definitions of the operations that Lean's kernel computes by name give the right values](docs/progress.md#the-arithmetic-of-leans-kernel);
- how much of [the Principia formalization](docs/progress.md#release-1800-of-the-principia-formalization) and of [Lean's own library](docs/progress.md#leans-own-library) has a yes: measured, by runs of the compiled program. At the usual work budget one file with a yes by con-leche's rules alone has, matched by name, all 6,027 numbered propositions of volumes I and II that release 18.0.0 of the formalization counts as proved. Since release 0.24.0 `proved-core verify` says yes, with structure eta, to one file with 70,318 of the 71,839 theorems of two parts of that library, and by con-leche's rules alone to one with 38,895; in both two of Lean's notes are written out first;
- [two chapters of the formalization](docs/progress.md#two-chapters-with-a-proof-that-leans-own-kernel-checked), ✱2 and ✱54, our first for whose lists of declarations Lean's kernel checked such a proof;
- the theorems about declarations that these build on, [for every file](docs/progress.md#one-theorem-for-every-file) and [for files with Lean's own axioms](docs/progress.md#files-with-leans-own-axioms);
- [older theorems about four files](docs/progress.md#the-files-and-the-older-theorems-about-them) from ✱1 to ✱5 and ✱9, which say less than a reader could take from them ([what they leave open](docs/progress.md#what-the-older-theorems-leave-open));
- [a copy of 195 theorems of ✱1 to ✱5 within five levels of Lean's types](docs/progress.md#levels-of-leans-types-a-copy-of-195-theorems-of-1-to-5-within-five). Change con-leche's rules for Lean so that no type higher than N can be formed, N being at least 1. A file that passes the changed rules has a model in a finite tower of sets over the natural numbers, at the level numbers for which its recursors were checked. The first subject, 195 theorems of ✱1 to ✱5 with everything they use and with Lean's strings kept, passes them within 5 levels of Lean's types as a copy with other numbers in its sorts. These levels are not the orders of Principia's ramified theory.
- [one small Lean file inside a fixed-type fragment of Principia's logic](docs/progress.md#one-small-lean-file-inside-a-fixed-type-fragment-of-principias-logic). In a fixed-type fragment of Principia's logic, with the axiom of reducibility assumed for every formula and the axiom of infinity as a premise, the declarations of one small Lean file have a nontrivial interpretation by numbers and relations on numbers. No rule of it tests the order of a formula.
- [the first subject over "ZF-style axioms stated in Lean"](zf-stages/README.md) (milestone U), which is **not a result in plain ZF**.

This repository holds the plan's milestones, the upstream projects the work builds on and
compares against, the record of checking upstream's claims for ourselves, and alpha code,
published as work in progress:

- [`proved-core/`](proved-core/README.md): the checker, proved against con-leche's
  fragment, and the command `verify` that the theorems for every file are about. For its command `check`
  (which takes no axioms or quotient constants), if all declarations its reader produces are accepted, they have a model at every level value in any instance of con-leche's
  set-theory interface. Neither con-leche's pinned fragment nor this project supplies one, only bounded versions of con-leche's classes, for the bounds 3 and 4 (`bounded-chain/`);
- [`checker/`](checker/README.md): the older program, without a proof, and its results;
- [`bounded-chain/`](bounded-chain/README.md): bounded versions of con-leche's set-theory
  classes, with instances in Mathlib's `ZFSet` for the bounds 3 and 4;
- [`bounded-fragment/`](bounded-fragment/README.md): an edited copy of con-leche's proof
  fragment over those classes, the same with structure eta added, the theorems about the bytes of every file and its opaque constants, those about declarations they build on, and the older theorems for the three files, each on condition that
  the proved core accepts the file. The edited copy is this
  project's, without upstream endorsement;
- [`kernel-acceptance/`](kernel-acceptance/README.md): the same theorems without that condition,
  those about all 28 propositions of ✱9 (✱9·31 only under the definitions as printed), and [EF1's points 1 to 4](docs/progress.md#one-theorem-for-every-file) for the four files, two chapters of the formalization and all numbered propositions of one of its releases, without assuming a program's verdict;
- [`zf-stages/`](zf-stages/README.md): the first subject over stages of the cumulative hierarchy,
  labelled "ZF-style axioms stated in Lean";
- [`zf-wider/`](zf-wider/README.md): the 188 propositions of ✱2 to ✱5 over the same laws, with the same label;
- [`finite-tower/`](finite-tower/README.md): con-leche's rules changed so that no type higher than N can be formed, for N at least 1, and the theorem that a file that passes them has a model in a finite tower of sets, at the level numbers for which its recursors were checked;
- [`finite-tower-acceptance/`](finite-tower-acceptance/README.md): files of ✱1 to ✱5 that these rules accept, or a copy of them;
- [`pm-ramified-interpretation/`](pm-ramified-interpretation/README.md): the 364 declarations of one small Lean file on ✱1 to ✱5, read inside a fixed-type fragment of Principia's logic, in Metamath;
- [`derivation-certificates/`](derivation-certificates/README.md): a small checker for
  derivation certificates, proved sound, and with it 195 theorem statements from ✱1 to ✱5
  proved with no axiom (193 from certificates, 2 by induction from those), and the 28
  propositions of ✱9 re-derived under one reading (a reading fixes which definitions of "or"
  for quantified propositions are used, and which extra rule, if any, is added to ✱9's own).
  These are results about the statements,
  not about the proved core;
- [`proof-slice/`](proof-slice/README.md): a small proof experiment;
- [`metamath-harness/`](metamath-harness/README.md): scripts that run six Metamath verifiers;
- [`speed-test/`](speed-test/README.md): the script that timed five Lean checkers, and its runs;
- [`verify-tests/`](verify-tests/README.md): tests of `proved-core verify` on small files made for it;
- [`tools/verify-bytes/`](tools/verify-bytes/README.md): a program that rewrites a file as the exporter writes it, the parts of Lean's library that a yes compares with, and programs that write test files;
- [`principia-file/`](principia-file/README.md): the programs and the steps to make the file with the theorems of the Principia formalization again from public sources, and to check it.

None of it is a verified checker for Lean.
[`scripts/render.py`](scripts/render.py) and [`scripts/charts.py`](scripts/charts.py) draw
the tables and charts from the files under [`data/`](data).

<!-- generated:chart-milestones:start -->
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/charts/milestones-dark.svg">
  <img alt="Milestone chart: tiles show each of the 51 milestones in the order set, by its state now (38 met); a step line counts milestones by the date each was first met. Every milestone is also in the table of docs/progress.md." src="docs/charts/milestones-light.svg" width="880">
</picture>
<!-- generated:chart-milestones:end -->

## Where it stands

<!-- generated:readme-milestones:start -->
**38 of the 51 milestones** set so far are met.

The most recently met:

- **FT1**: For N at least 1, a file that passes con-leche's rules for Lean, changed so that no type higher than N can be formed, has a model in a finite tower of sets over the natural numbers, at the level numbers for which its recursors were checked
- **FT2**: The first subject, 195 theorems of ✱1 to ✱5 with everything they use, passes the rules of FT1 within 5 levels of Lean's types, as a copy with other numbers in its sorts
- **P2**: Lane P: the 364 declarations of one small Lean file on ✱1 to ✱5 have a nontrivial interpretation in a fixed-type fragment of Principia's logic, with reducibility assumed and infinity as a premise

In progress:

- **A**: The soundness contract chosen
- **S2**: Lane S: matching Principia's statements of ✱1 to ✱5 with assertions of set.mm
- **B1**: Speed: the checkers timed on the same inputs

Not started (10): K.1, K.2, K.3, K.4, K.5, K.6, Z, P1, T1, P.

Pass conditions and dates: [docs/progress.md](docs/progress.md#milestones).

<sub>Generated from `data/milestones.json` by `scripts/render.py`.</sub>
<!-- generated:readme-milestones:end -->

**The current figures are on [docs/progress.md](docs/progress.md).** That page, the other
pages under `docs/` and the charts take each routine update; this page's hand-written text
normally changes only at a major milestone, when a code directory is first published, or to correct an error
([docs/maintaining.md](docs/maintaining.md)).

## The pages

| Page | What it holds | Changes |
|---|---|---|
| [docs/progress.md](docs/progress.md) | Where it stands, a summary table, and every milestone with its pass condition | each update |
| [docs/upstream.md](docs/upstream.md) | The verified checkers and related projects, what each repository states and trusts, and the Lean Kernel Arena by code family | each update |
| [docs/verification.md](docs/verification.md) | Building upstream's verified checkers and printing the axioms their main theorems rest on | each update |
| [docs/what-a-yes-rests-on.md](docs/what-a-yes-rests-on.md) | What could still go wrong with a yes of `proved-core verify`: three tables | when the program changes |
| [docs/speed.md](docs/speed.md) | Five Lean checkers timed on the same files, with the conditions | rarely |
| [docs/zf-laws.md](docs/zf-laws.md) | The argument on paper that ZF proves the laws `zf-stages/` and `zf-wider/` start from | rarely |
| [docs/approach.md](docs/approach.md) | The four lanes of the plan, why a fragment rather than all of Lean, and where trust stops | rarely |
| [docs/maintaining.md](docs/maintaining.md) | How the tables and charts are regenerated, and what a routine update touches | rarely |
| [CHANGELOG.md](CHANGELOG.md) | What changed in each update | each update |

## What this is not

- It is not affiliated with the Lean FRO or with any project listed on
  [docs/upstream.md](docs/upstream.md). What those projects prove is stated there as their
  repositories state it. Our three build and test reports are on [docs/verification.md](docs/verification.md).
- It is not a verified checker for Lean, and nothing here should be relied on as one. Other projects have
  verified checkers that read all of Mathlib, and two of these come with Lean ([docs/upstream.md](docs/upstream.md)). (The
  certificate checker in `derivation-certificates/` is proved sound for its own small
  certificate format; milestone DC1 uses neither `checker/` nor `proved-core/`.)

## Repository layout

The directories with code are listed near the top of this page. Beside them:

```
data/              the figures, as JSON, for the generated tables and charts (the timings are in speed-test/)
docs/              the pages that take routine updates, and the notes that explain them
docs/charts/       the charts, one SVG for GitHub's light theme and one for its dark theme
scripts/           render.py and charts.py, which build the tables and charts
subjects/          two chapters of the Principia formalization, and all numbered propositions of one of its releases, as parts of its exports
```

## Licence

The material written for this project is licensed under **MIT OR Apache-2.0**
([MIT](LICENSE-MIT), [Apache-2.0](LICENSE-APACHE)), at your option.

These files are under Apache-2.0 only, not under the MIT option, as each file's header
says: the 32 modules under `bounded-fragment/BoundedFragment/` that are edited copies of
con-leche's fragment; `Src.lean` and `Tgt.lean` in
`bounded-fragment/BoundedFragmentTests/GateFixture/`; `BoundedChain/Classes.lean`,
`BoundedChain/Facts.lean` and `BoundedChainTests/ClassShapeControl.lean` in
`bounded-chain/`; `checker/Checker/Induct.lean` and `proved-core/ProvedCore/InductSpec.lean`,
which hold three functions adapted from con-leche; `proved-core/ProvedCore/Induct.lean`,
`proved-core/ProvedCore/IndModel/TupleTag.lean`, `bounded-fragment/BoundedFragment/Census.lean`, `StaysBelow.lean`, `ConstructorsApart.lean`, `Axioms/CoveredRec.lean`, `Axioms/Sparing.lean` and `Axioms/SparingStatement.lean` in `bounded-fragment/link/BoundedFragmentLink/`, and
`ProjField.lean`, `Axioms/Given.lean`, `Axioms/Layer.lean`, `Quot/Install.lean`, `Quot/Laws.lean`, `Quot/Model.lean` and `Choice/All.lean` in `bounded-fragment/BoundedFragment/`, which restate parts of con-leche's text; `checker/Checker/NatPin.lean` and
`proved-core/ProvedCore/NatPin.lean`, and `StrPin.lean`, `Numbers/Stored.lean`, `Numbers/Pieces/Stored.lean`, `LeansLibrary_4_34_1.lean` and `LeansLibrary_4_36_0.lean` in the same directory, which hold the text of definitions of Lean's own library; `Axioms/LeansOwn.lean`, `Quot/Decls.lean` and `Choice/Decls.lean` in `bounded-fragment/BoundedFragment/`, `BoundedFragmentTests/QuotPins.lean` and `ChoicePins.lean` in `bounded-fragment/`, `propext_files.py` and `quot_files.py` in `verify-tests/`, and `handmade.py`, `structure_files.py` and `kernel_files.py` in `tools/verify-bytes/`, which restate types and statements of that library; `Weaken.lean` and `RenameRules.lean` in `proved-core/ProvedCore/`, made from the text of con-leche's rules, `Numbers/Steps.lean`, with one of its lemmas, modified, `SparingDefs.lean`, which restates some of these rules, modified, and `Switch/Rules.lean`, `Switch/Decl.lean` and `Switch/Contains.lean`, which hold them with structure eta added; the 14 files of `bounded-fragment/BoundedFragment/Eta/` and the 8 of `bounded-fragment/link/BoundedFragmentLink/Eta/` whose headers say so, among them `BoundedFragment/Eta/Rules.lean`, con-leche's list of rules with one more; and in `zf-stages/`, every module of
`ZfStages/`, both files of `ZfStagesTests/`, `EndToEnd.lean` and `TypesHaveValues.lean` in `subject/ZfStagesSubject/`,
`link/ZfStagesLinkTests/StageSetControls.lean` and the ten files of `MustFail/`, which copy, adapt or restate con-leche's fragment; in `zf-wider/`, every module of
`ZfWider/`, and `Meaning.lean` in `subject/ZfWiderSubject/`, most of which adapt parts of `zf-stages/`;
in `finite-tower/`, the 31 modules of `FiniteTower/Model/`, and `Rules.lean`, `Checks.lean`, `Laws.lean`, `First.lean`, `Main.lean` and `Tower/Instance.lean`, which change, adapt or follow con-leche's fragment;
and `proof-slice/ProofSlice/EndToEnd.lean`, `NoProofOfFalse.lean`, `NoProofOfFalseRun.lean`, `EveryFile.lean`, `Axioms/GoodWith.lean` and `Axioms/OneModel.lean` in
`bounded-fragment/link/BoundedFragmentLink/`, and `kernel-acceptance/link/KernelAcceptanceLink/General.lean`,
in each of which one step of a proof is con-leche's, modified (in `EveryFile.lean`, `GoodWith.lean` and `OneModel.lean` more: part of its proof of `model_exists`).
Three files in `proved-core/ProvedCoreTests/Numbers/`, two in `verify-tests/` and two in `tools/verify-bytes/` hold parts of Lean's own library, Apache-2.0 only (`NOTICE.txt` in each of the three).

Five of the seven generated files named `Decls.lean` under
`bounded-fragment/link/BoundedFragmentLink/` also hold definitions of Lean's own library,
written out as data. Those definitions are under Lean's licence, Apache-2.0; the MIT option
in the files' headers does not cover them. The other two, in `PStar2/` and `PStar54/`, and the three packed files in `subjects/` hold more of it, and are under Apache-2.0 only as whole files (`NOTICE.txt` in each of the two directories there), as is the packed file in `zf-wider/subject/export/`, and as are the six in `finite-tower-acceptance/files/`. The same holds wherever a test or another file writes out a type of that library in a few lines, such as `Nat` or `Eq`.

In `checker/corpus/corpus.tsv` and `checker/corpus/check-corpus.tsv`, the `set`,
`expected` and `file` columns are taken from the test lists of
[con-leche](https://github.com/leanprover/con-leche) and are under con-leche's licence,
Apache-2.0, not under the MIT option. The file names of its `arena` rows come originally
from the [Lean Kernel Arena](https://github.com/leanprover/lean-kernel-arena)'s tutorial
tests, which con-leche vendors.

The code in `checker/` and `proof-slice/` imports con-leche; their builds fetch it at the
pinned commit. `proved-core/` builds from an unchanged copy of the part
of con-leche it uses, at con-leche's commit `4d39834`, in
`proved-core/vendor/con-leche-fragment-4d39834/`: those 74 files are con-leche's, under
its licence, Apache-2.0, not under the MIT option, with its `LICENSE` file beside them
(the separate package `proved-core/bridge-mathlib/` still fetches con-leche when built).
con-leche's `whitepaper/Fragment` has no stability guarantee upstream; what this project
builds on is that pinned commit. This project is not affiliated with or endorsed by
con-leche's authors, who do not maintain that copy.
