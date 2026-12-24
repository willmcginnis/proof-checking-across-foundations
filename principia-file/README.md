# The file with 2,231 theorems of the Principia formalization: how to make it again (alpha)

[&larr; back to the README](../README.md)

`proved-core verify` says yes to a file with 2,231 of the 2,282 theorems whose names begin with `PM.` in release 3.0.0 of the
[Principia formalization](https://github.com/willmcginnis/principia-mathematica-lean/tree/11fd166) (commit `11fd166`). What that yes means,
what it does not say, and the 51 theorems left out are on the
[progress page](../docs/progress.md#2231-theorems-of-the-principia-formalization-in-one-file). The file itself is not here. This directory holds the programs that
cut it from the formalization's export and compare it with that export, so that a reader can make it and run the check.

| File | What it is |
|---|---|
| `theorems-2245.txt` | the names of those 2,245 of the 2,282 theorems that need no axiom and nothing else that the reader declines, one a line. The program that found them is not published. The names of the other 37, with what each needs, are on the progress page |
| `lean_export_slice.py` | cuts an export down to a list of theorems and everything they use. It copies the records it keeps, in their order, and numbers them again. It can also swap `String` for `Nat`, as in this project's smaller files; that is not used here |
| `test_lean_export_slice.py` | its tests, on small exports they make themselves |
| `roots_without.py` | takes a list of theorems and some names, and gives the theorems that do not use any of these |
| `same_statements.py` | compares every record of the cut file with the record of that name in the full export: kind, name, type, value, constructors, recursors, and every smaller field. It can also list the theorems whose names begin with given letters, here `PM.` |
| `book_propositions.py` | counts the numbered propositions of volume I among a list of theorems, by the formalization's own rule and data |

## The steps

You need Python 3.11 or later, git, [elan](https://github.com/leanprover/elan), the command `sha256sum`, several GB of disk, and 4 GB of memory. In this directory, each line by itself:

```sh
python3 -m unittest -q test_lean_export_slice
git clone -q https://github.com/willmcginnis/principia-mathematica-lean work/pm
git -C work/pm checkout -q 11fd166823105404d8e94f741ab4c41e7b71204f
git clone -q https://github.com/leanprover/lean4export work/lean4export
git -C work/lean4export checkout -q 076e8e57707e813375e8f9da8bf989799ace9680
cp work/pm/lean-toolchain work/lean4export/lean-toolchain
(cd work/lean4export && lake build)
(cd work/pm && lake build PM Checks.PinnedStatements)
(cd work/pm && lake env ../lean4export/.lake/build/bin/lean4export PM Checks.PinnedStatements) > work/export.ndjson
echo "63c1f8c3ba467be038cc473db8ad1fb3e20e3e36a60be1e433968b17bd9d699e  work/export.ndjson" | sha256sum -c
python3 -I lean_export_slice.py slice --export work/export.ndjson --roots theorems-2245.txt --out work/2245.ndjson --pin 11fd166
python3 -I roots_without.py work/2245.ndjson theorems-2245.txt PM.lvl_iff_order PM.lvlArg_iff_orderArg PM.trap_unit PM.trap_unit_compr > work/theorems-2231.txt
python3 -I lean_export_slice.py slice --export work/2245.ndjson --roots work/theorems-2231.txt --out work/2231.ndjson --pin 11fd166
echo "c2d46798d386c3ffbb0a3e2d3d9f7a6f72346b8d847c56a3be0e5bfcf888d4b7  work/2231.ndjson" | sha256sum -c
(cd ../proved-core && lake build proved-core)
../proved-core/.lake/build/bin/proved-core verify --budget 200000000 work/2231.ndjson
python3 -I same_statements.py --theorems PM. work/theorems-2282.txt work/export.ndjson work/2231.ndjson
python3 -I book_propositions.py work/pm/data/vol1_items.json work/pm/data/progress.json release=work/theorems-2282.txt file=work/theorems-2231.txt
```

What to expect:

- The export has 773 MB and 168,558 declaration records. The commit of the exporter is the one that the formalization's own `scripts/external_checkers.py` names.
- The four names given to `roots_without.py` are the theorems that the proved core does not accept. It says which 14 of the 2,245 it leaves out: these four and the ten that use one of them. To see that it
  is these four, run, also in this directory, `../proved-core/.lake/build/bin/proved-core check --list --budget 200000000 work/2245.ndjson`. It ends with exit code 2 and has a line `DECLINED theorem …` for each.
- The cut file has 20 MB and 4,164 records. `verify` answers, after some minutes,
  `ACCEPTED: all 4164 records of the file (theorems: 2389), universe levels below 4` and `bound: 4`, and ends with exit code 0. The file's 2,389 theorems are the 2,231 and 158 others that they use, most of
  them of Lean's library.
- `same_statements.py` finds 4,164 of 4,164 records the same in every field, and `book_propositions.py` counts 744 propositions in both lists and none missing.

At the usual work budget the proved core accepts six theorems fewer. The file cut without these, and so without a seventh that uses two of them, has 2,224:

```sh
python3 -I roots_without.py work/2245.ndjson theorems-2245.txt PM.lvl_iff_order PM.lvlArg_iff_orderArg PM.trap_unit PM.trap_unit_compr PM.F9.Convention.t1_5 PM.F9.Convention.t1_6 PM.F9.PrenexSwitch.t1_5 PM.F9.PrenexSwitch.t1_6 PM.F9.PrintedDrinker.t1_5 PM.F9.PrintedDrinker.t1_6 > work/theorems-2224.txt
python3 -I lean_export_slice.py slice --export work/2245.ndjson --roots work/theorems-2224.txt --out work/2224.ndjson --pin 11fd166
echo "60e846c7c6a1c49cc5e28c64d88f10b59b24a4bfe0b907810defcdfa46c46ba7  work/2224.ndjson" | sha256sum -c
../proved-core/.lake/build/bin/proved-core verify work/2224.ndjson
```

Both blocks were run as written on 2026-12-23, from the public repositories, in a fresh container with 8 processors on a busy machine. Every line came out as described. It took 26 minutes, of which building the formalization took 5, building the proved
core 6, and the larger `verify` 5 (199 seconds of processor time, 1.2 GB of memory). No step used more than 2 GB. They were run a second time later that day, with the command `check --list` above between them: again as described,
and that command gave the four lines.

## What this does not check

- The programs here are ordinary Python and are proved by nothing. A fault in the slicer cannot make a wrong yes about the file that `verify` reads; it could make that file another one than intended. That is
  what the comparison with the full export is for. The comparison trusts the export.
- That the export says what the formalization's source says rests on Lean and on lean4export.
- Whether a Lean statement says what the printed proposition says was not looked at here.

## Licence

MIT OR Apache-2.0, at your option, as all material written for this project. `theorems-2245.txt` is a list of names from the Principia formalization, which is under MIT OR Apache-2.0. The file made by these steps holds
parts of that formalization and of Lean's library (Apache-2.0), and is under their licences.
