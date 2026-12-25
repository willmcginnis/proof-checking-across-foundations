# Proof checking across foundations

A progress record for a hobby research project: a small proof checker for the fragment of
Lean that the Principia Mathematica derivations use, and proofs that it is sound. The first
proof is planned on the base that [con-leche](docs/upstream.md)'s proof uses (ZF without
infinity and choice plus an ω-chain of Grothendieck universes, as its README states); plain
ZF, Metamath's [set.mm](https://github.com/metamath/set.mm) and the ramified type theory of
Principia Mathematica itself are the further goals.

The subject is the Lean development of Principia Mathematica in
[principia-mathematica-lean](https://github.com/willmcginnis/principia-mathematica-lean).
A companion project checks digital transcriptions of the printed text against scans of the
printed books:
[principia-mathematica-text-audit](https://github.com/willmcginnis/principia-mathematica-text-audit).
Checking a proof in Lean means trusting Lean's kernel. The aim here is a much smaller
checker, covering only what those derivations actually use, whose soundness is itself
proved, and proved in more than one system, so that no single checker is the only thing
vouching for the result. The checking work of that formalization's roadmap is tracked here,
on [docs/progress.md](docs/progress.md#checking-work-for-the-principia-formalization).

**The small checker is published as alpha code, and this project has no soundness proof of
it yet.** What is proved is about a second program, which began as a re-implementation of the
checker's checks. What that program accepts is proved to follow the rules of con-leche's proof fragment, with one rule more
for definitions and theorems in the second kind of yes that it has since release 0.21.0. The first line of its answer says which kind it is; the exit code is 0 for both. Since release 0.16.0 it accepts more than the
checker does: of 1,012 test files, the 264 that the checker accepts and 14 more, which con-leche and nanoda, another
checker, accept too. That was measured, not proved.

**Since release 0.18.0 a yes of this program's command `proved-core verify` is about the bytes of the file.** This is a theorem in Lean, for every file. (This is about the first kind, a yes by con-leche's rules; the first line of its answer begins `ACCEPTED: all`. The second comes next.)

> If `proved-core verify` says yes to a file, the file's bytes are exactly one export, that is, what Lean's exporter
> lean4export writes for one header and one list of records, and for no other; its proofs, with projections, numbers
> and strings written out, follow con-leche's rules for Lean, to which this project adds that Lean's own axioms and
> quotient constants may be used; its declarations have a model in Mathlib's set theory, at a limited range of level
> values; no theorem of the file states one of three kinds of false statement; and seventeen constants that Lean's
> kernel computes or compares by name are Lean's own, if the file declares them. Lean proves this of the function that
> the program runs on the bytes. That the compiled program computes this function is trusted; the program's reader is
> not, any more. A yes does not say that Lean's kernel would accept every statement and every proof in the file, nor
> that the file is complete.

[The full statement, what is still trusted, and what a yes does not say](docs/progress.md#a-yes-is-about-the-bytes-of-the-file). [What a yes rests on](docs/what-a-yes-rests-on.md), in three tables: every choice of the code that is not proved, what Lean's kernel does by itself, and the names that it knows. After a yes the program makes two tests more and reports them: [does another reading of the file cover more](docs/progress.md#what-a-yes-covers-and-how-projections-are-written-out), and [do the file's definitions of the operations that Lean's kernel computes by name give the right values](docs/progress.md#the-arithmetic-of-leans-kernel).
It is not a result about plain ZF, not about Lean as a whole, and a model is not a derivation in Principia's system.

**Since release 0.21.0 there is a second kind of yes, with structure eta** (milestone EF9).

> Lean's kernel has a rule that con-leche's proof fragment has not, structure eta: a value of a structure is its
> constructor at its fields. `proved-core verify` now has a second kind of yes, for a file that con-leche's rules alone
> do not settle and that passes with this rule beside them. The first line of the answer tells the two kinds apart: this
> one begins `ACCEPTED: yes, with structure eta:`. Its meaning is a theorem in Lean, for every file, about the function
> that the program runs; that the compiled program computes it is trusted. The theorem says of the bytes of the file
> what the theorem about the other kind says, but that the proofs and the definitions follow con-leche's rules together
> with structure eta. Inductive types are still checked by con-leche's rules alone. The rule as used here is this
> project's addition, narrower than Lean's, with a proof that it is sound; con-leche's authors have not endorsed it. A
> yes by con-leche's rules means what it meant before, and a file that has one keeps it.

[The statement in full, the rule, and what it brings](docs/progress.md#a-second-kind-of-yes-structure-eta).

**With ten times the usual work budget it says yes, with structure eta, to one file with 8,482 of the 8,531 theorems of the Principia formalization's release 14.0.0, and yes by con-leche's rules alone to one with 8,465 of them**; all 2,214 numbered propositions of volume I that this release proves, by its own count, are in both. That is measured, by runs of the compiled program. At the usual budget it declines the larger file.
The theorems are the theorem records in the release's export, with lemmas that Lean generates and the formalization's checks of itself. [What is counted, and which are left out](docs/progress.md#release-1400-of-the-principia-formalization).

**Since release 0.19.0 Lean's own kernel has checked a proof that two chapters of the formalization pass con-leche's rules.**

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

[The statement in full, and what it does not say](docs/progress.md#two-chapters-with-a-proof-that-leans-own-kernel-checked).

<details>
<summary>What it builds on, in the words of the releases before: the theorem for every file (0.15.0), files with Lean's own axioms and 6,532 theorems (0.17.0), 2,231 theorems (0.16.0)</summary>

These texts are of their releases. Where they say that the file is read right is trusted, that is no longer so.

**Since release 0.15.0 there is one theorem about every file with neither an axiom nor a quotient constant that this program's command `proved-core verify` says yes to.**

> If `proved-core verify` says yes to a file, its proofs follow con-leche's rules for Lean, its declarations have a
> model in Mathlib's set theory at a limited range of level values, and none of its theorems states `∀ p : Prop, p`, an
> inductive type of the file that has no constructor, or one of certain false equations, such as
> `Nat.zero = Nat.succ Nat.zero` with Lean's own `Nat` and `Eq`. Lean proves this of the checking function; that the
> compiled program computes it, and that the file is read right, is trusted. This short form leaves out which level values and which equations are meant, what is said of
> proofs that are not in the file, and what the model rests on.

The [full statement](docs/progress.md#one-theorem-for-every-file) says all of this, and what a yes does not say: for example, that Lean's own kernel would accept the file. For files with either see the next result. It is not a result about plain ZF, and
not about Lean as a whole. The same is proved of the four files below with no program involved.

**Since release 0.17.0 that command also takes files with Lean's three standard axioms and its quotient constants, and with ten times the usual work budget it says yes to a file with 6,532 of the 6,599 theorems of the Principia formalization's release 11.0.0.**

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

[The full statement, what is left out, how it was checked, and what this does not say](docs/progress.md#files-with-leans-own-axioms).

**Release 0.16.0 measured an earlier release of the formalization, without axioms.**

> `proved-core verify` says yes, at the bound 4 (universe levels below 4), to a file with 2,231 of the 2,282 theorems whose
> names begin with `PM.` in release 3.0.0 of the Principia formalization, so the theorem for every file applies to it. The
> 2,231 count theorem records, with helper theorems, lemmas that Lean generates, self-checks and restated copies; all 744
> numbered propositions of volume I that this release proves, by its own count, are among them. The file holds these theorems
> and everything they use, each record as in the release's full export. The other 51 theorems are left out: 14 because they
> need, or use a theorem that needs, a rule that the proved core lacks, and 37 because they use axioms of Lean's. The run used
> ten times the usual work budget; at the usual one, `verify` says yes to a smaller file, cut in the same way, with 2,224 of
> these theorems. A yes gives a model, not a derivation in Principia's system. The compiled program and its reader are
> trusted. Later releases of the formalization are larger, and this measurement does not cover them.

[What is in the file, what is left out, how it was checked, and what this does not say](docs/progress.md#2231-theorems-of-the-principia-formalization-in-one-file).

</details>

**A correction.** Two earlier results about named files say less than a reader could take from them, and this page did not point that out. They are the
two statements that come next: a model, and no proof of `False`. By themselves they do not exclude a false equation such as `0 = 1`. Both are true as stated
([what they leave open, and why](docs/progress.md#what-the-older-theorems-leave-open)).

For three files cut from the Principia derivations (195 of the 218 theorems of ✱1 to ✱5,
once with `String` swapped for `Nat` and once with `String` kept; and 27 of ✱9's 28
propositions, with ✱9·31 absent in every form and `String` swapped for `Nat`), Lean also
proves two statements:

- the file has a model in Mathlib's `ZFSet.{3}`, in which constants with level parameters are
  covered only at listed level values;
- after the file, no closed term within a stated bound (sorts below 3, constants only at those listed
  values) proves `False`.

In releases up to 0.11.0 both had a condition: that the compiled re-implementation accepts the
file, which was established by running it, outside Lean. **Since release 0.12.0 they are also
proved without that condition.** In its place Lean proves, for each file, that its declarations
follow the rules of con-leche's fragment, and that the file's records of every inductive type
agree with the ones generated from its description, on the fields listed in [`proved-core/`](proved-core/README.md) (in the
file with `String` kept, for six types only after Lean's binder annotation `outParam` is
removed). It is **not** proved that the re-implementation, or the checker, accepts the files.
Still outside Lean: that the Lean term is the file's content; how the files were cut from the
Principia derivations, and the swap of `String`; and that what the reader puts in place of
projections and number literals means the same. Lean's own kernel is trusted.

**Release 0.14.0 adds a fourth file: all 28 propositions of ✱9**, with `String` swapped for
`Nat`, ✱9·31 only under the definitions of "or" as printed. Lean proved the same two statements about it with no
condition about a program, and with the same limits; three of its inductive types agree only after `outParam` is removed. For
these three, as for the six above, that the file's own recursor type is definitionally equal to the generated one is not proved. Until
release 0.16.0 the re-implementation did not accept this file. Now it does, and `proved-core verify` says yes to it at the bound 3.

A model is not a derivation: these results do not show that a statement in the file can be
derived in Principia's system. They are not about plain ZF or about Lean as a whole.
Exact statements and limits: [docs/progress.md](docs/progress.md#new-in-release-0120), and
[its section on the fourth file](docs/progress.md#new-in-release-0140).

**For the first of these files, with `String` swapped, Lean also proves that it has a model over "ZF-style axioms stated in
Lean"** (milestone U, release 0.13.0): 28 laws about stages of the cumulative hierarchy, with no inaccessible cardinal, no
replacement and no choice among them. This is **not a result in plain ZF**.
That ZF proves each of the 28 is an argument on paper that no proof checker has checked, and the proof
from them uses Lean's own logic, which is stronger than ZF. It is about this one file:
[`zf-stages/`](zf-stages/README.md).

This repository holds the plan's milestones, the upstream projects the work builds on and
compares against, the record of checking upstream's claims for ourselves, and alpha code,
published as work in progress:

- [`checker/`](checker/README.md): the small checker;
- [`proved-core/`](proved-core/README.md): the second program, proved against con-leche's
  fragment, and the command `verify` that the theorems for every file are about. An older statement, that any file its command `check` accepts
  (which takes no axioms and no quotient constants) has a model whatever universe levels it reaches, assumes an
  instance of con-leche's set-theory interface that neither con-leche's fragment at the
  pinned commit nor this project supplies;
- [`bounded-chain/`](bounded-chain/README.md): bounded versions of con-leche's set-theory
  classes, with instances in Mathlib's `ZFSet` for the bounds 3 and 4;
- [`bounded-fragment/`](bounded-fragment/README.md): an edited copy of con-leche's proof
  fragment over those classes, the same with structure eta added, the theorems about the bytes of every file, those about declarations they build on, and the older theorems for the three files, each on condition that
  the re-implementation accepts the file. The edited copy is this
  project's, without upstream endorsement;
- [`kernel-acceptance/`](kernel-acceptance/README.md): the same theorems without that condition,
  those about all 28 propositions of ✱9 (✱9·31 only under the definitions as printed), and [EF1's points 1 to 4](docs/progress.md#one-theorem-for-every-file) for the four files and two chapters of the formalization, without assuming a program's verdict;
- [`zf-stages/`](zf-stages/README.md): the first subject over stages of the cumulative hierarchy,
  labelled "ZF-style axioms stated in Lean";
- [`derivation-certificates/`](derivation-certificates/README.md): a small checker for
  derivation certificates, proved sound, and with it 195 theorem statements from ✱1 to ✱5
  proved with no axiom (193 from certificates, 2 by induction from those), and the 28
  propositions of ✱9 re-derived under one reading (a reading fixes which definitions of "or"
  for quantified propositions are used, and which extra rule, if any, is added to ✱9's own).
  These are results about the statements,
  not about the checker in `checker/`;
- [`proof-slice/`](proof-slice/README.md): a small proof experiment;
- [`metamath-harness/`](metamath-harness/README.md): scripts that run six Metamath verifiers;
- [`speed-test/`](speed-test/README.md): the script that timed five Lean checkers, and its runs of 2026-12-22;
- [`verify-tests/`](verify-tests/README.md): tests of `proved-core verify` on small files made for it;
- [`tools/verify-bytes/`](tools/verify-bytes/README.md): a program that rewrites a file as the exporter writes it, the parts of Lean's library that a yes compares with, and programs that write test files;
- [`principia-file/`](principia-file/README.md): the programs and the steps to make the file with the theorems of the Principia formalization again from public sources, and to check it.

None of it is a verified checker for Lean.
[`scripts/render.py`](scripts/render.py) and [`scripts/charts.py`](scripts/charts.py) draw
the tables and charts from the files under [`data/`](data).

<!-- generated:chart-milestones:start -->
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/charts/milestones-dark.svg">
  <img alt="Milestone chart: tiles show each of the 45 milestones in the order set, by its state now (32 met); a step line counts milestones by the date each was first met. Every milestone is also in the table of docs/progress.md." src="docs/charts/milestones-light.svg" width="880">
</picture>
<!-- generated:chart-milestones:end -->

## Where it stands

<!-- generated:readme-milestones:start -->
**32 of the 45 milestones** set so far are met.

The most recent, first met on 2026-12-25:

- **EF9**: A second kind of yes, for files that need structure eta, a rule of Lean's kernel that con-leche's fragment does not have
- **EF10**: No other accepted reading of a file covers more level values than the one that was checked, for a file with a yes that passes a test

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
changes only at a major milestone, when a code directory is first published, or to correct an error
([docs/maintaining.md](docs/maintaining.md)).

## The pages

| Page | What it holds | Changes |
|---|---|---|
| [docs/progress.md](docs/progress.md) | Where it stands, a summary table, and every milestone with its pass condition | each update |
| [docs/upstream.md](docs/upstream.md) | The verified checkers and related projects, what each repository states and trusts, and the Lean Kernel Arena by code family | each update |
| [docs/verification.md](docs/verification.md) | Building upstream's verified checkers and printing the axioms their main theorems rest on | each update |
| [docs/what-a-yes-rests-on.md](docs/what-a-yes-rests-on.md) | What could still go wrong with a yes of `proved-core verify`: three tables | when the program changes |
| [docs/speed.md](docs/speed.md) | Five Lean checkers timed on the same files, with the conditions | rarely |
| [docs/zf-laws.md](docs/zf-laws.md) | The argument on paper that ZF proves the laws `zf-stages/` starts from | rarely |
| [docs/approach.md](docs/approach.md) | The four lanes of the plan, why a fragment rather than all of Lean, and where trust stops | rarely |
| [docs/maintaining.md](docs/maintaining.md) | How the tables and charts are regenerated, and what a routine update touches | rarely |
| [CHANGELOG.md](CHANGELOG.md) | What changed in each update | each update |

## What this is not

- It is not affiliated with the Lean FRO or with any project listed on
  [docs/upstream.md](docs/upstream.md). What those projects prove is stated as their
  repositories state it; what we have run ourselves is on
  [docs/verification.md](docs/verification.md), except our run of con-leche-hol
  (a version of one con-leche theorem in another prover, HOL4), which is on
  [docs/upstream.md](docs/upstream.md), and the timing of five checkers, on [docs/speed.md](docs/speed.md).
- It is not a verified checker for Lean, and nothing here should be relied on as one. (The
  certificate checker in `derivation-certificates/` is proved sound for its own small
  certificate format; milestone DC1 uses neither `checker/` nor `proved-core/`.)

## Repository layout

```
data/              the figures, as JSON, for the generated tables and charts (the timings are in speed-test/)
docs/              the pages that take routine updates, and the notes that explain them
docs/charts/       the charts, one SVG for GitHub's light theme and one for its dark theme
scripts/           render.py and charts.py, which build the tables and charts
checker/           alpha: the small checker, in Lean
proof-slice/       alpha: a small proof experiment over con-leche's proof fragment
proved-core/       alpha: a second program, begun as a re-implementation of the checker's checks, proved against con-leche's fragment, and that with structure eta added
derivation-certificates/  alpha: a checker for derivation certificates, proved sound, and the first subject's 195 statements proved with it
bounded-chain/     alpha: bounded versions of con-leche's set-theory classes, with instances in Mathlib's ZFSet for bounds 3 and 4
bounded-fragment/  alpha: an edited copy of con-leche's proof fragment over those classes, the same with structure eta added, the theorems about the bytes of every file and those they build on, and the theorems for three files, given their acceptance by the proved core
kernel-acceptance/ alpha: those theorems without that condition, and those about all 28 propositions of ✱9 (✱9·31 only under the definitions as printed), from derivations that Lean's kernel checks; and EF1's points 1 to 4 for the four files and two chapters of the formalization
subjects/          the two chapters, as parts of the formalization's export
zf-stages/         alpha: the first subject over stages of the cumulative hierarchy (ZF-style axioms stated in Lean)
metamath-harness/  alpha: scripts that build and run six Metamath verifiers, and the checks of the Principia databases
speed-test/        alpha: the script that times five Lean checkers, and the runs of 2026-12-22
verify-tests/      alpha: tests of the command proved-core verify, on small files they write
tools/verify-bytes/  alpha: the writer of the export format in Python, the parts of Lean's library that a yes compares with, and programs that write test files
principia-file/    alpha: the programs that cut the file with the theorems of the Principia formalization from its export and compare it, and the steps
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
`proved-core/ProvedCore/NatPin.lean`, and `StrPin.lean`, `Numbers/Stored.lean`, `Numbers/Pieces/Stored.lean`, `LeansLibrary_4_34_1.lean` and `LeansLibrary_4_36_0.lean` in the same directory, which hold the text of definitions of Lean's own library; `Axioms/LeansOwn.lean`, `Quot/Decls.lean` and `Choice/Decls.lean` in `bounded-fragment/BoundedFragment/`, `BoundedFragmentTests/QuotPins.lean` and `ChoicePins.lean` in `bounded-fragment/`, `propext_files.py` and `quot_files.py` in `verify-tests/`, and `handmade.py`, `structure_files.py` and `kernel_files.py` in `tools/verify-bytes/`, which restate types and statements of that library; `Weaken.lean` in `proved-core/ProvedCore/`, made from the text of con-leche's rules, `Numbers/Steps.lean`, with one of its lemmas, modified, `SparingDefs.lean`, which restates some of these rules, modified, and `Switch/Rules.lean`, `Switch/Decl.lean` and `Switch/Contains.lean`, which hold them with structure eta added; the 14 files of `bounded-fragment/BoundedFragment/Eta/` and the 8 of `bounded-fragment/link/BoundedFragmentLink/Eta/` whose headers say so, among them `BoundedFragment/Eta/Rules.lean`, con-leche's list of rules with one more; and in `zf-stages/`, every module of
`ZfStages/`, both files of `ZfStagesTests/`, `EndToEnd.lean` and `TypesHaveValues.lean` in `subject/ZfStagesSubject/`,
`link/ZfStagesLinkTests/StageSetControls.lean` and the ten files of `MustFail/`, which copy, adapt or restate con-leche's fragment;
and `proof-slice/ProofSlice/EndToEnd.lean`, `NoProofOfFalse.lean`, `NoProofOfFalseRun.lean`, `EveryFile.lean`, `Axioms/GoodWith.lean` and `Axioms/OneModel.lean` in
`bounded-fragment/link/BoundedFragmentLink/`, and `kernel-acceptance/link/KernelAcceptanceLink/General.lean`,
in each of which one step of a proof is con-leche's, modified (in `EveryFile.lean`, `GoodWith.lean` and `OneModel.lean` more: part of its proof of `model_exists`).
Three files in `proved-core/ProvedCoreTests/Numbers/`, two in `verify-tests/` and two in `tools/verify-bytes/` hold parts of Lean's own library, Apache-2.0 only (`NOTICE.txt` in each of the three).

Five of the seven generated files named `Decls.lean` under
`bounded-fragment/link/BoundedFragmentLink/` also hold definitions of Lean's own library,
written out as data. Those definitions are under Lean's licence, Apache-2.0; the MIT option
in the files' headers does not cover them. The other two, in `PStar2/` and `PStar54/`, and the two files in `subjects/` that they were read from, hold more of it, and are under Apache-2.0 only as whole files (`subjects/principia-11.0.0-8d0f35b/NOTICE.txt`). The same holds wherever a test or another file writes out a type of that library in a few lines, such as `Nat` or `Eq`.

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
