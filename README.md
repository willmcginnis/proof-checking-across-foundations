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

**A first version of the checker is published as alpha code; this project has no soundness proof of it yet.** This repository holds the plan's milestones, the
upstream projects the work builds on and compares against, and the record of checking
upstream's claims for ourselves. It also holds alpha code, published as work in progress:
the small checker in [`checker/`](checker/README.md); a small proof experiment in
[`proof-slice/`](proof-slice/README.md); in [`proved-core/`](proved-core/README.md), a
re-implementation of the checker's checks, proved against con-leche's fragment (not a
proof about the checker in `checker/`; its agreement with that checker was measured on
the comparison sets its README describes, not proved; and its statement that a model exists assumes an
instance of con-leche's set-theory interface that neither con-leche's fragment at the
pinned commit nor this project supplies); in
[`derivation-certificates/`](derivation-certificates/README.md), a small checker for
derivation certificates, proved sound, and with it the first subject's 195 theorem
statements proved with no axiom (193 from certificates, 2 by induction from those; a result about those statements, not about the checker
in `checker/`); in [`bounded-chain/`](bounded-chain/README.md), bounded versions of con-leche's set-theory classes, with instances in Mathlib's `ZFSet` for the bounds 3 and 4;
in [`bounded-fragment/`](bounded-fragment/README.md), an edited copy of con-leche's proof fragment over those classes and, given the first subject's acceptance by the proved core (established by running it, outside Lean; outside Lean, the build also regenerates the theorem's Lean term from the subject's file, rewrites its generated header comment, compares the result byte for byte with the committed file, and checks a serialization round trip), a model of that subject in `ZFSet.{3}`, on the bound-3 instance built in Lean (a model, not a derivation; its 382 constants without level parameters get the unrestricted clause, the 17 others only 32 listed valuations; not about the checker in `checker/`, and not about plain ZF; the edited copy is this project's, without upstream endorsement);
and the Metamath harness in [`metamath-harness/`](metamath-harness/README.md).
None of it is a verified checker for Lean.
[`scripts/render.py`](scripts/render.py) and [`scripts/charts.py`](scripts/charts.py) draw
the tables and charts from the files under [`data/`](data).

<!-- generated:chart-milestones:start -->
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="docs/charts/milestones-dark.svg">
  <img alt="Milestone chart: tiles show each of the 30 milestones in the order set, by its state now (14 met); a step line counts milestones by the date each was first met. Every milestone is also in the table of docs/progress.md." src="docs/charts/milestones-light.svg" width="880">
</picture>
<!-- generated:chart-milestones:end -->

## Where it stands

<!-- generated:readme-milestones:start -->
**14 of the 30 milestones** set so far are met.

The most recent, first met on 2026-12-03:

- **BF1**: The first subject has a model in ZFSet.{3} at bounded level valuations, given its acceptance by the compiled proved core

In progress:

- **E2**: Upstream claims verified by build and axiom print
- **A**: The soundness contract chosen

Not started (14): S1, K.1, K.2, K.3, K.4, K.5, K.6, U, Z, S2, P1, B1, T1, P.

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
| [docs/approach.md](docs/approach.md) | The four lanes of the plan, why a fragment rather than all of Lean, and where trust stops | rarely |
| [docs/maintaining.md](docs/maintaining.md) | How the tables and charts are regenerated, and what a routine update touches | rarely |
| [CHANGELOG.md](CHANGELOG.md) | What changed in each update | each update |

## What this is not

- It is not affiliated with the Lean FRO or with any project listed on
  [docs/upstream.md](docs/upstream.md). What those projects prove is stated as their
  repositories state it, until the rows of [docs/verification.md](docs/verification.md)
  are filled in from our own runs.
- It is not a verified checker for Lean, and nothing here should be relied on as one. (The
  certificate checker in `derivation-certificates/` is proved sound for its own small
  certificate format; milestone DC1 uses neither `checker/` nor `proved-core/`.)

## Repository layout

```
data/              the figures, as JSON; every generated table and chart is drawn from these
docs/              the pages that take routine updates, and the notes that explain them
docs/charts/       the charts, one SVG for GitHub's light theme and one for its dark theme
scripts/           render.py and charts.py, which build the tables and charts
checker/           alpha: the small checker, in Lean
proof-slice/       alpha: a small proof experiment over con-leche's proof fragment
proved-core/       alpha: a re-implementation of the checker's checks, proved against con-leche's fragment
derivation-certificates/  alpha: a checker for derivation certificates, proved sound, and the first subject's 195 statements proved with it
bounded-chain/     alpha: bounded versions of con-leche's set-theory classes, with instances in Mathlib's ZFSet for bounds 3 and 4
bounded-fragment/  alpha: an edited copy of con-leche's proof fragment over those classes, and a model of the first subject given its acceptance by the proved core
metamath-harness/  alpha: scripts that build and run six Metamath verifiers, and the pm.mm check
```

## Licence

The material written for this project is licensed under **MIT OR Apache-2.0**
([MIT](LICENSE-MIT), [Apache-2.0](LICENSE-APACHE)), at your option.

These files are under Apache-2.0 only, not under the MIT option, as each file's header
says: the 32 modules under `bounded-fragment/BoundedFragment/` that are edited copies of
con-leche's fragment; `Src.lean` and `Tgt.lean` in
`bounded-fragment/BoundedFragmentTests/GateFixture/`; and `BoundedChain/Classes.lean`,
`BoundedChain/Facts.lean` and `BoundedChainTests/ClassShapeControl.lean` in
`bounded-chain/`.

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
