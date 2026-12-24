# Tests of the command `proved-core verify` (alpha)

[&larr; back to the README](../README.md)

`proved-core verify FILE` ([`proved-core/`](../proved-core/README.md#the-command-verify)) says yes or no to a file in Lean's export
format. A theorem says what a yes means; it is about the function in Lean ([progress page](../docs/progress.md#one-theorem-for-every-file)). The tests here are about the compiled program, which that
theorem does not cover. They show how it answers on a few files, and prove nothing.

`run.sh` needs bash, Python 3 and [elan](https://github.com/leanprover/elan). It builds `../proved-core/` and prints one line for each test.
In this directory:

```sh
bash run.sh
bash run.sh ARENA-DIR
```

| Test | What it does |
|---|---|
| `command` | checks with Lean that the command, as defined, answers with the function the theorem is about, and that for a file that was read and whose header was taken exit code 0 is that function's yes |
| `levels` | 14 files written by `level_files.py`. Each but the last is correct; they reach universe levels 1 to 7, so the answers are yes at 3, yes at 4, or no. The last states `∀ p : Prop, p` with a wrong proof, and is rejected |
| `shapes` | 27 files written by `shape_files.py`: types without constructors, a true and a false equation, two constructors of a proposition proved equal (rightly, so the answer is yes), a type called `Eq` that is no equality and one of `Eq`'s shape under another name, an axiom, an opaque constant, missing or wrong headers, a file cut off at the end of a line |
| `arena` | only with `ARENA-DIR`: none of the files under its `bad/` gets a yes, and at least one under its `good/` does. The directory is con-leche's `tests/arena/lean-arena-tests.tar.gz`, at its commit `4d39834`, unpacked; those tests come from the [Lean Kernel Arena](https://github.com/leanprover/lean-kernel-arena) and are not copied here |

Exit code 0 means that every test passed. A longer test run of this project, with files that are not published, is described in
[`proved-core/README.md`](../proved-core/README.md#what-was-measured).

Both commands were run as typed on a fresh copy of the published files on 2026-12-23, after the commands of `proved-core/`, and every test passed. Of the arena's 66
files under `bad/` none got a yes; of the 116 under `good/`, 83 did (78 with the version of release 0.15.0). Why the other 33 did not is not looked at by this test.

## Licence

MIT OR Apache-2.0, at your option, as all material written for this project.
