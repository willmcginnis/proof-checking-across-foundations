# The Metamath harness (alpha)

[&larr; back to the README](../README.md)

**ALPHA: scripts as this project uses them, published as they stand.** They are not a
verifier of their own: every verdict comes from the six programs they build. Five of those
six are fetched from their default branches, not from pinned versions (see *Known gaps*).

## What it does

- `build_verifiers.sh WORK_DIR` fetches and builds the six independent Metamath verifiers
  that [set.mm](https://github.com/metamath/set.mm)'s CI used at commit `405ce88` (its
  `.github/workflows/verifiers.yml` at that commit): checkmm, metamath.exe, smetamath,
  metamath-knife, mmj2 and mmverify.py, with a Zulu JDK 11 for mmj2, and fetches set.mm
  itself at that commit, which is pinned in the script. It exits 0 only if every step
  succeeded.
- `run_verifiers.sh WORK_DIR [DB ...]` runs each verifier on two fixtures and on each
  database given (by default the set.mm it fetched), and reads each verdict by the
  harness's own rules (*How a verdict is read*, below).
  `fixtures/good.mm`, a tiny valid database, must be accepted by every verifier;
  `fixtures/bad.mm`, the same database with one wrong proof, must be rejected by every
  verifier; every database given must be accepted. It writes a `results.tsv` and one log per
  verifier and input under `WORK_DIR/results/` (named after the input's file name: see
  *Known gaps*), and exits 1 if any surviving result row records a mismatch (a row can be
  overwritten: see *Known gaps*).

They need bash, git, curl, gcc and g++, a Rust toolchain (cargo), Python 3 and `column`.
They download and build code from the network: run them in a throwaway machine or
container.

## How a verdict is read

Three of the six exit 0 even when they find an error (observed on `fixtures/bad.mm` in a
run of these scripts on their two fixtures on 2026-11-29), so their verdict is read from
their output. These are the harness's own rules, as `run_verifiers.sh` implements them; a
verifier's output means its standard output and standard error together:

| Verifier | The harness counts a rejection when |
|---|---|
| checkmm | it exits non-zero |
| metamath.exe | its output contains `?Error` anywhere, or has a line starting `?Warning` (its exit status is not read) |
| smetamath | its output contains `:Error:` or `:Warning:` (its exit status is not read) |
| metamath-knife | it exits non-zero. For a database whose path ends in `/set.mm` it is run with `--verify-usage` and `--verify-markup` as well; if that run succeeds, the harness runs metamath-knife again with `-D` and requires the list of discouraged statements it writes to equal the `discouraged` file beside that database |
| mmj2 | a line of its output contains `Exception` or matches the pattern `.-..-[0-9]{4}` (a message code such as `E-PR-0007`), unless that line also contains `I-UT-0015` or `I-MA-0001` (its exit status is not read) |
| mmverify.py | it exits non-zero |

## What was measured with it

Milestone M1 ([docs/progress.md](../docs/progress.md#milestones)): *every verifier in
set.mm's own CI accepts set.mm at a pinned commit and rejects a planted bad proof*. Met on
2026-10-15: all six accepted set.mm at `405ce88` and rejected the planted bad proof. The
two scripts and the fixtures here are the versions that made that run; only comment lines
differ (checked against the project's work repository on 2026-11-29). Apart from the
fixture run named above, the scripts were not re-run for this release.

## Known gaps

- **Versions are not pinned.** checkmm, metamath.exe, metamath-knife, mmj2 (its jar and
  macros) and mmverify.py are fetched from their default branches. For metamath.exe and
  metamath-knife the scripts log the commit they built; for checkmm, mmj2 and mmverify.py
  nothing records which version was built, so a later run may not be using the same
  programs. smetamath is pinned to version 3.0.0 on crates.io.
- None of the harness's own direct downloads is checked against a checksum. The JDK
  archive's SHA-256 is logged, not compared with a known value.
- **Give absolute paths, and a distinct name to each database.** `build_verifiers.sh`
  changes into `WORK_DIR` and then uses the path as given, so a relative `WORK_DIR` breaks
  it. mmj2 is run from inside `WORK_DIR/mmj2`, so a relative `DB` path is resolved from
  there. Logs and result rows are named after each database's file name without `.mm`, so
  two databases with the same file name overwrite each other's, and a database named
  `fixture-good.mm` or `fixture-bad.mm` overwrites a fixture's. The scripts do not check
  for any of this.

## Licence

These scripts and fixtures are licensed under MIT OR Apache-2.0, at your option, as is all
material written for this project (the repository README's *Licence* section). The programs they fetch carry their own licences, and none of their code is
in this directory.
