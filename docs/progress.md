# Progress

[&larr; back to the README](../README.md)

The current figures of this record. This page, the other pages under `docs/` and the charts
take each routine update; the README changes only at a major milestone
([docs/maintaining.md](maintaining.md)).

<!-- generated:chart-milestones:start -->
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="charts/milestones-dark.svg">
  <img alt="Milestone chart: tiles show each of the 20 milestones in the order set, by its state now (6 met); a step line counts milestones by the date each was first met. Every milestone is also in the table of docs/progress.md." src="charts/milestones-light.svg" width="880">
</picture>
<!-- generated:chart-milestones:end -->

## Where it stands

As of **2026-11-29**. No checker of ours exists yet, and no proof of ours has been written.

What was measured, all on 2026-10-15, while the plan was made:

- **The subject.** The Principia Mathematica derivations use no axioms, so the target is
  ZF rather than ZFC. They reach at most universe level 2 and use no quotients.
- **The kernel features they need**, found by switching each feature off in an
  instrumented nanoda: eta for functions (17 declarations); K-like reduction (only through
  `eq_of_heq`); proof irrelevance (only through `String`); structure eta or unit (2 test
  theorems); Nat literal arithmetic.
- **The Metamath side.** All six verifiers in set.mm's own CI accept set.mm at `405ce88`
  and reject a planted bad proof. The 346 set.mm theorems that cite Principia use only
  logic and ZF: no axiom of infinity, no choice. Two programs agree on that.
- **con-leche**, the Lean FRO's verified checker, accepted all 167,603 declarations of the
  Principia build, at the formalization's commit `8dbf6e2` (whose export is byte-identical to that of the subject pin `6b95af9`), in that formalization's own
  release check, which its `docs/VERIFICATION.md` documents. This is separate from this project's
  2026-11-29 verification run, whose run on the Principia export is still pending.

Measured 2026-11-28: the upstream projects were surveyed again ([docs/upstream.md](upstream.md)).
con-leche now has two siblings, con-ron (Rust) and con-agua (x86-64 assembly), each with a
Lean theorem tying it back to con-leche, by their READMEs. The models their theorems state
assume more than plain ZF. What each theorem covers, and under which assumptions, is in each
project's own README and OVERVIEW.

Run 2026-11-29: con-leche built at `4d39834`; Lean printed only `propext`,
`Classical.choice` and `Quot.sound` for the four theorems named in
[docs/verification.md](verification.md). A malformed file gave its exit 3 (error), which is
not the rejection the reject-bad step asks for.

In progress: running con-leche on the Principia export and on a well-formed export holding
an invalid declaration, and building con-ron and con-agua,
printing the axioms of their main theorems, and running each on the Principia export and on
a known-bad input ([docs/verification.md](verification.md)).

Not decided yet: the exact statement the checker's soundness theorem will prove
(milestone A). The lanes and where trust stops: [docs/approach.md](approach.md).

## Summary

<!-- generated:progress-status:start -->
As of **2026-11-29**.

| What | Count | Breakdown | Detail |
|---|---|---|---|
| Milestones | 20 | 6 done, 1 in progress, 13 not started | [docs/progress.md](progress.md#milestones) |
| Checks of upstream's claims (step results across 3 checkers) | 12 | 10 pending, 2 pass | [docs/verification.md](verification.md) |
| Related projects followed | 9 | 1 build on, 4 compare against, 4 background | [docs/upstream.md](upstream.md) |
| Lean Kernel Arena checkers | 36 | 5 with a proof about the checker, 1 partial verification, 30 differential only | [docs/upstream.md](upstream.md#the-lean-kernel-arena) |

<sub>Generated from `data/milestones.json`, `data/verification.json`, `data/upstream.json` by `scripts/render.py`.</sub>
<!-- generated:progress-status:end -->

## Milestones

<!-- generated:progress-milestones:start -->
Milestones, in the order they were set. A date in First met is when the pass condition was first met; Started is when work on an open milestone began. A pass condition marked as not worded yet is written down before the work on it starts.

|  | Milestone | Pass condition | State | First met | Started | Evidence | Notes |
|---|---|---|---|---|---|---|---|
| N1 | The subject fixed | What the Principia Mathematica derivations rely on is measured: axioms used, the highest universe level, quotients | done | 2026-10-15 | - | measured | Measured 2026-10-15: the derivations use no axioms, so the target is ZF rather than ZFC; they reach at most universe level 2; they use no quotients. |
| N2 | Kernel features measured, first pass | Each kernel feature is switched off in an instrumented checker, and what then fails is recorded | done | 2026-10-15 | - | measured | Measured 2026-10-15 with an instrumented nanoda: eta for functions (17 declarations); K-like reduction (only through eq_of_heq); proof irrelevance (only through String); structure eta or unit (2 test theorems); Nat literal arithmetic. |
| M1 | Metamath harness: six verifiers on set.mm | Every verifier in set.mm's own CI accepts set.mm at a pinned commit and rejects a planted bad proof | done | 2026-10-15 | - | measured | All six accepted set.mm at 405ce88 and rejected the planted bad proof. |
| M2 | Axiom audit of the set.mm theorems citing Principia | Every set.mm theorem that cites Principia has its full axiom list read, by two programs that agree | done | 2026-10-15 | - | measured | The 346 theorems use only logic and ZF: no axiom of infinity, no choice. Two programs agree. |
| C1 | con-leche accepts the Principia build | con-leche, the verified Lean checker, accepts every declaration of the Principia Lean build | done | 2026-10-15 | - | measured | All 167,603 declarations accepted, measured 2026-10-15 at the formalization's commit 8dbf6e2 (whose export is byte-identical to that of the subject pin 6b95af9) by that formalization's own release check (its docs/VERIFICATION.md); separate from this project's 2026-11-29 verification run, whose run on the Principia export is still pending. |
| E1 | Upstream survey re-measured | Each related project's last commit and licence read again; the stated claims of con-leche, con-ron, con-agua, metalean and Lean4Lean read again from their own text; the Lean Kernel Arena's checker list counted | done | 2026-11-28 | - | measured | 36 arena checker files, against 26 in October. lean4lean-model, MetaRocq, CakeML and Metamath Zero were read as metadata only: last commit and licence. Metamath Zero's licence was read again on 2026-11-29. Read only: nothing built or run. docs/upstream.md. |
| E2 | Upstream claims verified by build and axiom print | con-leche, con-ron and con-agua each built at a recorded commit, the axioms of each main theorem printed, and each run on the Principia export and on a known-bad input | in progress | - | 2026-11-28 | partially measured: one of the three checkers built | con-leche built at 4d39834 on 2026-11-29 and its axioms printed; its runs on the Principia export and on a well-formed export holding an invalid declaration, and con-ron and con-agua, are still to do. Results go to docs/verification.md. |
| A | The soundness contract chosen | One statement chosen for what the checker's acceptance must prove | not started | - | - | not measured | The options run from never accepting a proof of False, to everything accepted being true in a model, to also proving that the accepted file holds exactly the Principia statements, unchanged. |
| N3 | The slicer | Not worded yet | not started | - | - | not measured | - |
| S1 | Lane S: a first statement matches | Not worded yet | not started | - | - | not measured | - |
| K.1 | Checker coverage: Π types and β-reduction | Not worded yet | not started | - | - | not measured | - |
| K.2 | Checker coverage: proof irrelevance | Not worded yet | not started | - | - | not measured | - |
| K.3 | Checker coverage: structures | Not worded yet | not started | - | - | not measured | - |
| K.4 | Checker coverage: inductive families | Not worded yet | not started | - | - | not measured | - |
| K.5 | Checker coverage: universe levels | Not worded yet | not started | - | - | not measured | - |
| K.6 | Checker coverage: literals | Not worded yet | not started | - | - | not measured | - |
| U | Gate U: the fragment's types and universes built from plain ZF | Not worded yet | not started | - | - | not measured | The plan's riskiest step. The models stated by con-leche, con-agua and metalean assume more than plain ZF: a chain of universes or of inaccessible cardinals (docs/upstream.md). |
| Z | Lane Z: the main theorem, soundness against plain ZF | Not worded yet | not started | - | - | not measured | - |
| S2 | Lane S: ✱1 to ✱5 certified in set.mm | Not worded yet | not started | - | - | not measured | - |
| P1 | Lane P: boundary experiment at ✱13·101 | Not worded yet | not started | - | - | not measured | - |

<sub>Generated from `data/milestones.json` by `scripts/render.py`.</sub>
<!-- generated:progress-milestones:end -->
