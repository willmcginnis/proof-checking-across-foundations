# Changelog

Notable changes to this record. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and versions are
[semantic](https://semver.org/): for a record of measurements, a **major** change means a
claim was withdrawn or a state went backwards, a **minor** change means new rows, new pages
or new results, and a **patch** change means corrections and wording.

The dates in [docs/progress.md](docs/progress.md) are the history of the work; this file
records only changes to the published record.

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
