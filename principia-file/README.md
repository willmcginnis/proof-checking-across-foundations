# The file with the theorems of the Principia formalization: how to make it again (alpha)

[&larr; back to the README](../README.md)

At the usual work budget `proved-core verify` says yes, with structure eta, to one file with 13,388 of the 13,453 theorems of release 16.0.0 of the
[Principia formalization](https://github.com/willmcginnis/principia-mathematica-lean/tree/b5cada2) (commit `b5cada2`), and yes by con-leche's rules alone to one with 12,819 of them ([the two kinds of yes](../docs/progress.md#a-second-kind-of-yes-structure-eta)). With ten times that budget it is 13,404 with structure eta, and 12,834 by con-leche's rules alone. All of this, with the lists and the steps below, is of version 0.18.0 of the program: to get these files and answers, follow the steps in [release 0.23.0 of this repository](https://github.com/willmcginnis/proof-checking-across-foundations/tree/ed95c0c/principia-file), which has that version. The steps below, run with version 0.19.0, give the same files and the same answers. What the yes means,
what it does not say, how a theorem is counted, and what is left out are on the
[progress page](../docs/progress.md#release-1600-of-the-principia-formalization). The files themselves are not here. This directory holds the programs that
cut them from the formalization's export and compare them with that export, so that a reader can make them and run the check.

(For release 18.0.0 of the formalization there is a [measurement](../docs/progress.md#release-1800-of-the-principia-formalization), and no steps here yet. Some of its files needed [more stack](../proved-core/README.md#what-a-run-costs) in our runs.)

(The steps for the files of earlier releases of the formalization are in this directory as earlier releases of this repository have it: for release 14.0.0 [in 0.21.0](https://github.com/willmcginnis/proof-checking-across-foundations/tree/ce60611/principia-file), for release 13.0.0 [in 0.20.0](https://github.com/willmcginnis/proof-checking-across-foundations/tree/4fcfb25/principia-file), for release 12.0.0 [in 0.19.0](https://github.com/willmcginnis/proof-checking-across-foundations/tree/46f2998/principia-file), for release 11.0.0 [in 0.17.0](https://github.com/willmcginnis/proof-checking-across-foundations/tree/6031574/principia-file), for release 3.0.0, without axioms, [in 0.16.0](https://github.com/willmcginnis/proof-checking-across-foundations/tree/24c51e0/principia-file).)

| File | What it is |
|---|---|
| `theorem_kinds.lean` | run in the formalization's build, lists the theorems that its own modules define, and says of each whether it is written in a source file or made by Lean |
| `count_kinds.py` | gives the names of those that are in the export, and counts them by kind: made by Lean, the formalization's checks of itself, and the others |
| `not_read.py` | lists the declarations of an export that the proved core's reader takes in no file, such as nested inductive types |
| `lean_export_slice.py` | cuts an export down to a list of theorems and everything they use. It copies the records it keeps, in their order, and numbers them again. It can also swap `String` for `Nat`, as in this project's smaller files; that is not used here |
| `roots_without.py` | takes a list of theorems and some names, and gives the theorems that do not use any of these |
| `same_statements.py` | compares every declaration record of the cut file with the one of that name in the full export, once the numbers by which records refer to each other are looked up: kind, name, type, value, constructors, recursors, and every smaller field |
| `judge_answer.py` | reads a whole answer of `verify --list` and says whether it is the one wanted: which kind of yes, the bound, the axioms, and every theorem asked for, or exactly the declarations named as declined |
| `declined.txt` | names of the two declarations that the program declines at ten times the usual budget, with structure eta too, and that are left out of every file with a yes, with all that uses them |
| `needs-eta.txt` | names of the 49 declarations that it declines by con-leche's rules and accepts with structure eta |
| `not-at-the-usual-budget.txt` | names of the ten declarations for which the usual budget is not enough, and ten times that budget is |
| `book_propositions.py` | counts the numbered propositions of volume I among a list of theorems, by the formalization's own rule and data |
| `test_….py` | tests of four of these, on small exports and answers |

## The steps

You need Python 3.11 or later, git, [elan](https://github.com/leanprover/elan), the command `sha256sum`, several GB of disk, and 8 GB of memory; for the last block 20 GB. In this directory, each line by itself:

```sh
mkdir work
python3 -m unittest -q test_lean_export_slice
python3 -I test_roots_without.py ../verify-tests/lean-funext.ndjson work/test-roots
python3 -I test_same_statements.py ../verify-tests/lean-em.ndjson work/test-same
python3 -I test_judge_answer.py work/test-judge
git clone -q https://github.com/willmcginnis/principia-mathematica-lean work/pm
git -C work/pm checkout -q b5cada219d63d7b4656cee4eeeeafd5abad07cf9
git clone -q https://github.com/leanprover/lean4export work/lean4export
git -C work/lean4export checkout -q 076e8e57707e813375e8f9da8bf989799ace9680
cp work/pm/lean-toolchain work/lean4export/lean-toolchain
(cd work/lean4export && lake build)
(cd work/pm && lake build PM Checks.PinnedStatements)
(cd work/pm && lake env ../lean4export/.lake/build/bin/lean4export PM Checks.PinnedStatements) > work/export.ndjson
echo "488ff0657af101f8cf9a7a51512c860eaeb5b36157620c5c6759ec5d9630fe30  work/export.ndjson" | sha256sum -c
cp theorem_kinds.lean work/pm/theorem_kinds.lean
(cd work/pm && lake env lean theorem_kinds.lean)
python3 -I count_kinds.py by-module work/pm/kinds.tsv work/export.ndjson > work/all.txt
python3 -I lean_export_slice.py slice --export work/export.ndjson --roots work/all.txt --out work/all.ndjson --pin b5cada2
python3 -I not_read.py work/all.ndjson > work/not-read.txt
python3 -I roots_without.py work/all.ndjson work/all.txt $(cut -f 1 work/not-read.txt) $(cat declined.txt not-at-the-usual-budget.txt) > work/file.txt
python3 -I lean_export_slice.py slice --export work/all.ndjson --roots work/file.txt --out work/file.ndjson --pin b5cada2
echo "bd925d41f6bbbd8fe77af738c82d9af73cad9fbcce4db68a5371fc957715cb7b  work/file.ndjson" | sha256sum -c
(cd ../proved-core && lake build proved-core)
../proved-core/.lake/build/bin/proved-core verify --list work/file.ndjson > work/answer.txt; rc=$?
python3 -I judge_answer.py yes-eta work/answer.txt "$rc" work/file.txt propext,Quot.sound,Classical.choice quotients @needs-eta.txt
grep -v '^theorem: ' work/answer.txt
python3 -I same_statements.py work/export.ndjson work/file.ndjson
python3 -I count_kinds.py count work/pm/kinds.tsv all=work/all.txt file=work/file.txt
python3 -I book_propositions.py work/pm/data/vol1_items.json work/pm/data/progress.json release=work/all.txt file=work/file.txt
```

What to expect:

- The export has 985 MB. The commit of the exporter is the one that the formalization's own `scripts/external_checkers.py` names.
- `count_kinds.py by-module` finds 13,453 theorems of the formalization in the export. `roots_without.py` leaves out 65 of them. 43 rest on a declaration that `not_read.py` lists, nested inductive types of Lean's own.
  22 are or use one of the twelve declarations in `declined.txt` and `not-at-the-usual-budget.txt`, which the proved core does not accept at the usual budget.
- The cut file has 214 MB and 21,409 declaration records. `verify` took 20 minutes of processor time for it in our run of these steps, 36 in another on a busier machine, and 3.1 GB of memory. It answers `ACCEPTED: yes, with structure eta: all 21409 declaration records of the file (theorems: 13645; axioms: propext, Quot.sound, Classical.choice; with Lean's quotient constants), universe levels below 4`.
  The 13,645 are the 13,388 and 257 others that they use, most of them of Lean's library. A line of the answer names the 49 declarations that need structure eta, one begins `with the widest cover:`, and one says that the file declares 8 of the 14 operations that Lean's kernel computes by name, and that each gives the right values. `judge_answer.py` ends its line with `as wanted`.
- `same_statements.py` finds 21,409 of 21,409 declaration records the same in every field, `count_kinds.py count` gives the numbers of theorems by kind, and `book_propositions.py` counts 3,090 propositions in both lists and none missing.

The part that has a yes by con-leche's rules alone: without the 49 declarations of `needs-eta.txt` and the 569 theorems that are or use one of them.

```sh
python3 -I roots_without.py work/file.ndjson work/file.txt $(cat needs-eta.txt) > work/first-kind.txt
python3 -I lean_export_slice.py slice --export work/file.ndjson --roots work/first-kind.txt --out work/first-kind.ndjson --pin b5cada2
echo "4dc0518eecf928cd9cac449d6bd9d681e97e0fce877f7029fed084d247b2abbb  work/first-kind.ndjson" | sha256sum -c
../proved-core/.lake/build/bin/proved-core verify --list work/first-kind.ndjson > work/answer-first-kind.txt; rc=$?
python3 -I judge_answer.py yes work/answer-first-kind.txt "$rc" work/first-kind.txt propext,Quot.sound,Classical.choice quotients
python3 -I book_propositions.py work/pm/data/vol1_items.json work/pm/data/progress.json release=work/all.txt first-kind=work/first-kind.txt
```

With ten times the usual budget: the file with 13,404 theorems, and its part with a yes by con-leche's rules alone, 12,834.

```sh
python3 -I roots_without.py work/all.ndjson work/all.txt $(cut -f 1 work/not-read.txt) $(cat declined.txt) > work/ten.txt
python3 -I lean_export_slice.py slice --export work/all.ndjson --roots work/ten.txt --out work/ten.ndjson --pin b5cada2
echo "41bc960683bc179aa7e8a8b86cb0c0d9581b80fff486d0ec7cf9cdbfd2d50de8  work/ten.ndjson" | sha256sum -c
../proved-core/.lake/build/bin/proved-core verify --list --budget 200000000 work/ten.ndjson > work/answer-ten.txt; rc=$?
python3 -I judge_answer.py yes-eta work/answer-ten.txt "$rc" work/ten.txt propext,Quot.sound,Classical.choice quotients @needs-eta.txt
python3 -I roots_without.py work/ten.ndjson work/ten.txt $(cat needs-eta.txt) > work/ten-first-kind.txt
python3 -I lean_export_slice.py slice --export work/ten.ndjson --roots work/ten-first-kind.txt --out work/ten-first-kind.ndjson --pin b5cada2
echo "0f00126abdbc4fb47f2be25c767290e229e77dd6353d82c09a55ab6690e56a14  work/ten-first-kind.ndjson" | sha256sum -c
../proved-core/.lake/build/bin/proved-core verify --list --budget 200000000 work/ten-first-kind.ndjson > work/answer-ten-first-kind.txt; rc=$?
python3 -I judge_answer.py yes work/answer-ten-first-kind.txt "$rc" work/ten-first-kind.txt propext,Quot.sound,Classical.choice quotients
```

The file with everything that the reader takes, 13,410 theorems, at the same larger budget. It is declined, and the answer names the 51 declarations of `declined.txt` and `needs-eta.txt`: a no lists what con-leche's rules alone do not settle. `verify` needed about 16 GB of memory for it in our run:

```sh
python3 -I roots_without.py work/all.ndjson work/all.txt $(cut -f 1 work/not-read.txt) > work/read.txt
python3 -I lean_export_slice.py slice --export work/all.ndjson --roots work/read.txt --out work/read.ndjson --pin b5cada2
../proved-core/.lake/build/bin/proved-core verify --list --budget 200000000 work/read.ndjson > work/answer-read.txt; rc=$?  # exit code 2: declined
python3 -I judge_answer.py declines work/answer-read.txt "$rc" "$(cat declined.txt needs-eta.txt)" any
```

The four blocks were run as they are written here, with version 0.19.0 of the program, on three fresh machines: the first two blocks on one, the third and the fourth on one each, after the lines of the first that they need. Every line came out as described. The memory was measured in an earlier run, with version 0.18.0: the largest single process of the first block used 6.9 GB, that of the second 4.9, of the third 5.6 and of the fourth, the check, 15.7 GB; the container about 15.1 GiB.

## What this does not check

- The programs here are ordinary programs and are proved by nothing. A fault in the slicer cannot make a wrong yes about the file that `verify` reads; it could make that file another one than intended. That is
  what the comparison with the full export is for. The comparison trusts the export.
- Which lemmas are said to be made by Lean follows a rule of ours about places in the source files (`theorem_kinds.lean` states it). It is not a mark that Lean keeps.
- That the export says what the formalization's source says rests on Lean and on lean4export.
- Whether a Lean statement says what the printed proposition says was not looked at here.

## Licence

MIT OR Apache-2.0, at your option, as all material written for this project. The file made by these steps holds
parts of the Principia formalization (MIT OR Apache-2.0) and of Lean's library (Apache-2.0), and is under their licences.
