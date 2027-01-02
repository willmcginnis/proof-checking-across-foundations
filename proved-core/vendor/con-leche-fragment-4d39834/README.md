# con-leche's proof fragment at commit 4d39834, an unchanged copy

[&larr; back to proved-core](../../README.md)

This directory is an unchanged copy of the part of
[con-leche](https://github.com/leanprover/con-leche) that `proved-core` builds on, taken at
con-leche's commit `4d3983423b57b7aa127118e1677517e5b40b959e`. Versions of `proved-core` up
to 0.4.0 fetched the same commit from GitHub when built; version 0.4.1 builds from this
copy.

**Why a copy.** con-leche's `whitepaper/Fragment` is written to check the prose of its
whitepaper, and upstream gives it no stability guarantee. Its maintainer, answering a
question from this project
([leanprover/con-leche#29](https://github.com/leanprover/con-leche/issues/29)):

> "The fragment lean has no stability guarantee, it serves only to check the prose in the white paper. If you want to build on top of it, I suggest you copy it and use it as you see fit."

So what `proved-core` is proved against is this pinned copy, not con-leche as it stands
today. con-leche's authors do not maintain this copy and have not endorsed this
project's use of it.

**Nothing here is changed.** Except this `README.md` and `SHA256SUMS`, every file is byte
for byte the file at the same path in con-leche at the commit above. If this project ever
needs a changed version, it will go in a separate directory with its own record, and this
one will stay as it is.

## What is here (74 files from upstream)

| Files | Count | Why |
|---|---|---|
| `whitepaper/Fragment/*.lean` | 56 | the proof fragment's modules that `proved-core` and the vendored copy of the older program reach by `import` (module names `Fragment.*`) |
| `ConLeche/SetTheory/**/*.lean` | 13 | `ConLeche.SetTheory.Basic` and what it imports, used by `ProvedCore/IndModel/` |
| `lakefile.lean`, `lean-toolchain`, `lake-manifest.json`, `.gitignore` | 4 | upstream's own package files, so that Lake loads this directory as the package `con-leche` with its libraries (`WhitepaperFragment`, source directory `whitepaper`; `ConLecheBase`, root `ConLeche`) and every module name stays as it was |
| `LICENSE` | 1 | upstream's licence (below) |

The set is the transitive closure of the `import` lines of `proved-core`'s sources
(`ProvedCore/`, `ProvedCoreTests/`, `ProvedCore.lean`, `ProvedCoreMain.lean`) and of the
vendored copy of the older program (`../small-checker-65a990d/`), followed through con-leche's files at
the commit above. The rest of con-leche is not copied: not its checker, its tests, the
whitepaper's text, its bridge package, or `whitepaper/Fragment.lean` and the eight
`whitepaper/Fragment/*.lean` files nothing here imports. Upstream's `lakefile.lean` still
declares libraries and executables whose files are absent; Lake builds only the modules a
dependent package imports, so they are never built.

## Licence

con-leche is licensed under the Apache License 2.0; `LICENSE` is upstream's file. Upstream
has no `NOTICE` file at this commit. The copy is redistributed under that licence,
unmodified.

## How `proved-core` uses it

`../../lakefile.lean` has `require «con-leche» from "vendor/con-leche-fragment-4d39834"`, a
local path package. The vendored copy of the older program still says `require «con-leche» from git` in
its own lakefile (unchanged); in `proved-core`'s build the root package's requirement of
the same name is the one Lake uses, so nothing of con-leche is fetched.

## How to check the copy

Here, from this directory (each of the 74 files listed has the hash recorded; the command
does not notice extra files):

    sha256sum -c --strict SHA256SUMS

Against upstream, starting in this directory:

    manifest="$PWD/SHA256SUMS"
    git clone https://github.com/leanprover/con-leche /tmp/con-leche-check
    cd /tmp/con-leche-check && git checkout 4d3983423b57b7aa127118e1677517e5b40b959e
    sha256sum -c --strict "$manifest"

Both check 74 files. The sha256 of `SHA256SUMS` itself is
`e9db8ad3ad060845c92b81f9976f894764b99a1af7009a8f6e5d206118e89ce9`.
