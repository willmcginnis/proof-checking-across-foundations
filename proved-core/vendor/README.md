# The vendored copy of the older program

[&larr; back to proved-core](../README.md)

`small-checker-65a990d/` is the older program, [`checker/`](../../checker/README.md), at version 0.3.2, as it stood at this
project's work-repository commit `65a990d`: the code published in this repository's
`checker/` from release 0.5.0 to release 0.10.1. The [`checker/`](../../checker/README.md)
published now is version 0.6.0. The 22 files here are the build files of that earlier published copy
(`.gitignore`, `lakefile.lean`, `lean-toolchain`, `Checker.lean`, `Checker/`, `Main.lean`,
`Tests/`), byte for byte. Their code is the code of commit `65a990d`, unchanged; some
comment lines differ, as they do in that published copy, which dropped the project's
internal labels from them. Its `README.md` and `corpus/` are not copied here.

`proved-core` uses it in two ways, as a Lake path dependency
(`require «small-checker» from "vendor/small-checker-65a990d"`):

- **the reader**: `Checker.Json`, `Export`, `Filter`, `Read` and `Translate` (the
  projection rewrite, with the level procedure it calls, `Checker.Level`). These, inside a
  layer of `proved-core`'s own that reads number literals (`ProvedCore/Reader.lean`), turn a
  lean4export file into the declarations the proved core checks. No theorem of
  `proved-core` is about them.
- **the comparison**: built on its own, its `checker` and `mutate` executables run the
  unproved core on the same files as the proved one, and regenerate the 22 altered copies
  of the subject with its `Tests/Mutate.lean`. The unit tests also call its
  `Checker.Level`, and its `Checker.Check.runDecls` and `summarize`, to compare verdicts
  at small work budgets.

Do not edit anything in `small-checker-65a990d/`: a change to its code makes it no longer
the commit it names. It is pinned so that later versions of that program cannot
change what `proved-core` reads. (It is also compared with checker 0.6.0, which is not vendored.)

The package has no `lake-manifest.json` (none was committed at `65a990d`); on the recorded
build Lake printed one warning about it, `small-checker: ignoring missing manifest`.

Licence: MIT OR Apache-2.0, at your option, as for all material written for this project;
it imports con-leche (Apache-2.0). Built on its own it fetches con-leche, as its
`lakefile.lean` says; built as part of `proved-core` it uses the copy in
[`con-leche-fragment-4d39834/`](con-leche-fragment-4d39834/README.md). See the
[checker's README](../../checker/README.md#credit-and-licence).
