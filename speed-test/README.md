# The speed test's script and its runs (alpha)

[&larr; back to the README](../README.md)

**The results, with their conditions, are on [docs/speed.md](../docs/speed.md).** This directory
holds what they were made with:

- `time_checkers.py` runs five Lean checkers on the same export files and prints one line per run. Its head
  says what is timed and how;
- `summarize.py` computes the medians and ranges from those lines;
- `runs-2026-12-22.tsv`: the runs, one line each;
- `summary-2026-12-22.tsv`: what `summarize.py` makes of them.

The run was made by version 1.0.0 of the first script, in which the programs' and the files' places were
fixed paths of this project's test container. In version 1.1.0, here, they are options. What is run, in what order,
and how it is timed have not changed. The new version was tried on the first subject with two rounds.

The runs are of `proved-core/` at version 0.7.0. The version in this repository now is another, rebuilt one; it has not been timed with this script
([docs/speed.md](../docs/speed.md#the-proved-core-since-release-0160)).

## What a reader can and cannot repeat

To compute the table again from the runs:

```sh
python3 -I summarize.py runs-2026-12-22.tsv
```

To time the programs again you need Python 3.11 or later, GNU time as `/usr/bin/time`, and:

- **the programs**: `checker/`, the older program, called "our checker" in the script's output, and `proved-core/` of this repository, built as their READMEs say;
  [con-leche](https://github.com/leanprover/con-leche) at `4d39834` and
  [nanoda](https://github.com/ammkrn/nanoda_lib) at `0da9f98`; and `leanchecker` of Lean 4.36.0;
- **the files**: the one-definition file for the start-up time (`--tiny`, 367 bytes, sha256 `82023f63efe0d75e…`) is the kernel
  arena's test `good/tutorial/001_basicDef.ndjson`, in con-leche's repository at `4d39834` inside
  `tests/arena/lean-arena-tests.tar.gz`. The Principia export can be made from the public repository
  [principia-mathematica-lean](https://github.com/willmcginnis/principia-mathematica-lean) at commit `11fd166` with
  [lean4export](https://github.com/leanprover/lean4export), as that repository's own
  `scripts/external_checkers.py` does (modules `PM` and `Checks.PinnedStatements`). The first subject and the version with `String`
  kept are [in this repository](../finite-tower-acceptance/files/NOTICE.txt) since release 0.27.0 (`star1-5-195.ndjson` and `star1-5-195-strings.ndjson`). **The ✱9 file is not published.** The tool that cut it is, since release 0.16.0 ([`principia-file/`](../principia-file/README.md)); the list of theorems it was given is not. So the runs on
  that one cannot be repeated outside this project.

```
python3 -I time_checkers.py --checker CHECKER --proved-core PROVED_CORE --con-leche CON_LECHE \
  --nanoda NANODA_BIN --leanchecker LEANCHECKER --principia FILE --work DIR > runs.tsv
```

Each file is an option of its own (`--help`), and one that is not given is left out.

## Licence

MIT OR Apache-2.0, at your option, as all material written for this project. The programs it times carry
their own licences, and none of their code is here.
