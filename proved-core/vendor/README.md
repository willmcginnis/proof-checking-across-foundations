# The vendored small checker

[&larr; back to proved-core](../README.md)

`small-checker-a87db5ac1/` is the small checker as it stood at this project's
work-repository commit `a87db5a`: the code published in this repository's `checker/` as
version 0.2.0, at tracker release 0.4.0. Its 20 files are the build files of that
published copy (`.gitignore`, `lakefile.lean`, `lean-toolchain`, `Checker.lean`,
`Checker/`, `Main.lean`, `Tests/`). Their code is the code of commit `a87db5a`, unchanged;
some comment lines differ, as they do in that published copy, which dropped the project's
internal labels from them. Its `README.md` and `corpus/` are not copied here.

`proved-core` uses it in two ways, as a Lake path dependency
(`require «small-checker» from "vendor/small-checker-a87db5ac1"`):

- **the reader**: `Checker.Json`, `Export`, `Filter`, `Read` and `Translate` (the
  projection rewrite, with the level procedure it calls, `Checker.Level`). These turn a
  lean4export file into the declarations the proved core checks. No theorem of
  `proved-core` is about them.
- **the comparison**: built on its own, its `checker` and `mutate` executables run the
  unproved core on the same files as the proved one, and regenerate the ten altered
  copies of the subject with its `Tests/Mutate.lean`.

Do not edit anything in `small-checker-a87db5ac1/`: a change to its code makes it no longer
the commit it names. It is pinned so that later versions of the small checker cannot
change what `proved-core` reads or what it is compared against.

The package has no `lake-manifest.json` (none was committed at `a87db5a`), so Lake prints
one notice, `small-checker: ignoring missing manifest`, on each build.

Licence: MIT OR Apache-2.0, at your option, as for all material written for this project;
it imports con-leche (Apache-2.0), which Lake fetches; see the
[checker's README](../../checker/README.md#credit-and-licence).
