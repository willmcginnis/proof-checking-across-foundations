# The vendored small checker

[&larr; back to proved-core](../README.md)

`small-checker-65a990d/` is the small checker at version 0.3.2, as it stood at this
project's work-repository commit `65a990d`: the code published in this repository's
[`checker/`](../../checker/README.md). Its 22 files are that published copy's build files
(`.gitignore`, `lakefile.lean`, `lean-toolchain`, `Checker.lean`, `Checker/`, `Main.lean`,
`Tests/`), byte for byte. Their code is the code of commit `65a990d`, unchanged; some
comment lines differ, as they do in that published copy, which dropped the project's
internal labels from them. Its `README.md` and `corpus/` are not copied here.

`proved-core` uses it in two ways, as a Lake path dependency
(`require «small-checker» from "vendor/small-checker-65a990d"`):

- **the reader**: `Checker.Json`, `Export`, `Filter`, `Read` and `Translate` (the
  projection rewrite, with the level procedure it calls, `Checker.Level`). These turn a
  lean4export file into the declarations the proved core checks. No theorem of
  `proved-core` is about them.
- **the comparison**: built on its own, its `checker` and `mutate` executables run the
  unproved core on the same files as the proved one, and regenerate the 22 altered copies
  of the subject with its `Tests/Mutate.lean`. The unit tests also call its
  `Checker.Level`, and its `Checker.Check.runDecls` and `summarize`, to compare verdicts
  at small work budgets.

Do not edit anything in `small-checker-65a990d/`: a change to its code makes it no longer
the commit it names. It is pinned so that later versions of the small checker cannot
change what `proved-core` reads or what it is compared against.

The package has no `lake-manifest.json` (none was committed at `65a990d`); on the recorded
build Lake printed one warning about it, `small-checker: ignoring missing manifest`.

In tracker release 0.5.0 this directory held `small-checker-a87db5ac1/`, the small
checker at version 0.2.0, which `proved-core` 0.2.0 read with and was compared against.
Tracker release 0.6.0 replaced `proved-core` 0.2.0 with 0.3.3 and switched its vendored
reader and comparison checker to the small checker 0.3.2; the removed copy is in this
repository's history.

Licence: MIT OR Apache-2.0, at your option, as for all material written for this project;
it imports con-leche (Apache-2.0), which Lake fetches; see the
[checker's README](../../checker/README.md#credit-and-licence).
