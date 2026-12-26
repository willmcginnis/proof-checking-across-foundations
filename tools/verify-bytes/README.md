# The bytes of an export file: tools and test files (alpha)

[&larr; back to the README](../../README.md)

`proved-core verify` answers for the bytes of a file ([what that means](../../docs/progress.md#a-yes-is-about-the-bytes-of-the-file)). This directory has a program that writes a file as lean4export writes it, the two parts of Lean's library that a yes compares with, and the programs that write the test files
of [`verify-tests/`](../../verify-tests/README.md). They are ordinary programs, proved by nothing. A yes does not rest on them, but for the two texts that `make_basis.py` writes, which are part of the theorem's statement.

| File | What it is |
|---|---|
| `as_exporter.py` | rewrites a hand-made export file that it can read: white space, order of keys, escapes and numbering as lean4export writes them (format 3.1.0). It leaves what the header says and the order of the records as they are. With `--is` it says whether it would leave a file unchanged |
| `make_basis.py`, `library-4.34.1.ndjson.xz`, `library-4.36.0.ndjson.xz` | makes `LeansLibrary_4_34_1.lean` and `LeansLibrary_4_36_0.lean` in [`../../proved-core/ProvedCore/`](../../proved-core/README.md#the-bytes-of-a-file) from the two exports of Lean's library beside it. With `--check` it says whether they are what it would write. Its text has the command that made the exports |
| `library_sources.py` | asks a Lean from which of its source files the constants of such an export are |
| `byte_files.py` | writes 59 copies of an export that are written otherwise, and 15 right ones |
| `structure_files.py`, `recursive-structure.ndjson`, `RecursiveStructure.lean` | files with a structure that has a recursive field, and projections of it |
| `literal_files.py` | files whose numbers or strings are over constants that are not Lean's |
| `kernel_files.py` | 43 files that try what Lean's kernel does by a constant's name, or beyond con-leche's rules, each with the answers wanted of `verify`, of Lean's kernel, of nanoda and of con-leche |
| `opaque_files.py` | 61 tests of opaque constants, comparisons with `def` among them, each with the answers wanted of the same four |
| `handmade.py` | a module that three of these use |
| `official-lean.lean` | gives the declarations of a file one by one to the kernel of the Lean that runs it. The kernel makes the recursors itself. An axiom is given as it stands, whether it is Lean's or not; of the quotient constants the kernel makes its own, and the file's records are compared with them |

[`run.sh`](../../verify-tests/run.sh) runs all of these but `library_sources.py`. To use the first alone, in this directory:

```sh
python3 -I as_exporter.py --is ../../verify-tests/lean-funext.ndjson
python3 -I make_basis.py --check ../../proved-core/ProvedCore
```

## Licence

MIT OR Apache-2.0, at your option, but for these, which are Apache-2.0 only: the two exports, which are Lean's text (`NOTICE.txt`), and `handmade.py`, `structure_files.py` and `kernel_files.py`, which restate the type `Nat` of Lean's library, and the last one `Bool` too, beside much that is ours.
