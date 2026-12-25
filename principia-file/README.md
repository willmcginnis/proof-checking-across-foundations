# The file with the theorems of the Principia formalization: how to make it again (alpha)

[&larr; back to the README](../README.md)

With ten times the usual work budget `proved-core verify` says yes, with structure eta, to one file with 8,482 of the 8,531 theorems of release 14.0.0 of the
[Principia formalization](https://github.com/willmcginnis/principia-mathematica-lean/tree/01c1c9f) (commit `01c1c9f`), and yes by con-leche's rules alone to one with 8,465 of them ([the two kinds of yes](../docs/progress.md#a-second-kind-of-yes-structure-eta)). At the usual budget it declines the larger one. What the yes means,
what it does not say, how a theorem is counted, and what is left out are on the
[progress page](../docs/progress.md#release-1400-of-the-principia-formalization). The files themselves are not here. This directory holds the programs that
cut them from the formalization's export and compare them with that export, so that a reader can make them and run the check.

(The steps for the files of earlier releases of the formalization are in this directory as earlier releases of this repository have it: for release 13.0.0 [in 0.20.0](https://github.com/willmcginnis/proof-checking-across-foundations/tree/4fcfb25/principia-file), for release 12.0.0 [in 0.19.0](https://github.com/willmcginnis/proof-checking-across-foundations/tree/46f2998/principia-file), for release 11.0.0 [in 0.17.0](https://github.com/willmcginnis/proof-checking-across-foundations/tree/6031574/principia-file), for release 3.0.0, without axioms, [in 0.16.0](https://github.com/willmcginnis/proof-checking-across-foundations/tree/24c51e0/principia-file).)

| File | What it is |
|---|---|
| `theorem_kinds.lean` | run in the formalization's build, lists the theorems that its own modules define, and says of each whether it is written in a source file or made by Lean |
| `count_kinds.py` | gives the names of those that are in the export, and counts them by kind: made by Lean, the formalization's checks of itself, and the others |
| `not_read.py` | lists the declarations of an export that the proved core's reader takes in no file, such as nested inductive types and opaque constants |
| `lean_export_slice.py` | cuts an export down to a list of theorems and everything they use. It copies the records it keeps, in their order, and numbers them again. It can also swap `String` for `Nat`, as in this project's smaller files; that is not used here |
| `roots_without.py` | takes a list of theorems and some names, and gives the theorems that do not use any of these |
| `same_statements.py` | compares every declaration record of the cut file with the one of that name in the full export, once the numbers by which records refer to each other are looked up: kind, name, type, value, constructors, recursors, and every smaller field |
| `judge_answer.py` | reads a whole answer of `verify --list` and says whether it is the one wanted: which kind of yes, the bound, the axioms, and every theorem asked for, or exactly the declarations named as declined |
| `declined.txt` | names of two declarations that the program declines, and that are left out with all that uses them |
| `needs-eta.txt` | names of the five declarations that it declines by con-leche's rules and accepts with structure eta |
| `not-at-the-usual-budget.txt` | names for the last block below |
| `book_propositions.py` | counts the numbered propositions of volume I among a list of theorems, by the formalization's own rule and data |
| `test_….py` | tests of four of these, on small exports and answers |

## The steps

You need Python 3.11 or later, git, [elan](https://github.com/leanprover/elan), the command `sha256sum`, several GB of disk, and 8 GB of memory; for the third block 20 GB. In this directory, each line by itself:

```sh
mkdir work
python3 -m unittest -q test_lean_export_slice
python3 -I test_roots_without.py ../verify-tests/lean-funext.ndjson work/test-roots
python3 -I test_same_statements.py ../verify-tests/lean-em.ndjson work/test-same
python3 -I test_judge_answer.py work/test-judge
git clone -q https://github.com/willmcginnis/principia-mathematica-lean work/pm
git -C work/pm checkout -q 01c1c9fc08b1c13c3cf3c657e5f9617046d3588a
git clone -q https://github.com/leanprover/lean4export work/lean4export
git -C work/lean4export checkout -q 076e8e57707e813375e8f9da8bf989799ace9680
cp work/pm/lean-toolchain work/lean4export/lean-toolchain
(cd work/lean4export && lake build)
(cd work/pm && lake build PM Checks.PinnedStatements)
(cd work/pm && lake env ../lean4export/.lake/build/bin/lean4export PM Checks.PinnedStatements) > work/export.ndjson
echo "5a1926e5578c2af53460573b21969af16635228a3d12c6cdf00e081ffd99d2a5  work/export.ndjson" | sha256sum -c
cp theorem_kinds.lean work/pm/theorem_kinds.lean
(cd work/pm && lake env lean theorem_kinds.lean)
python3 -I count_kinds.py by-module work/pm/kinds.tsv work/export.ndjson > work/all.txt
python3 -I lean_export_slice.py slice --export work/export.ndjson --roots work/all.txt --out work/all.ndjson --pin 01c1c9f
python3 -I not_read.py work/all.ndjson > work/not-read.txt
python3 -I roots_without.py work/all.ndjson work/all.txt $(cut -f 1 work/not-read.txt) $(cat declined.txt) > work/file.txt
python3 -I lean_export_slice.py slice --export work/all.ndjson --roots work/file.txt --out work/file.ndjson --pin 01c1c9f
echo "f6cf2dcf19ba1bd2e918b7d642f624f0f5c3b17dab29858b5bf9d9f688bbd85a  work/file.ndjson" | sha256sum -c
(cd ../proved-core && lake build proved-core)
../proved-core/.lake/build/bin/proved-core verify --list --budget 200000000 work/file.ndjson > work/answer.txt
python3 -I judge_answer.py yes-eta work/answer.txt 0 work/file.txt propext,Quot.sound,Classical.choice quotients @needs-eta.txt
grep -v '^theorem: ' work/answer.txt
python3 -I same_statements.py work/export.ndjson work/file.ndjson
python3 -I count_kinds.py count work/pm/kinds.tsv all=work/all.txt file=work/file.txt
python3 -I book_propositions.py work/pm/data/vol1_items.json work/pm/data/progress.json release=work/all.txt file=work/file.txt
```

What to expect:

- The export has 888 MB. The commit of the exporter is the one that the formalization's own `scripts/external_checkers.py` names.
- `count_kinds.py by-module` finds 8,531 theorems of the formalization in the export. `roots_without.py` leaves out 49 of them. 43 rest on a declaration that `not_read.py` lists: nested inductive types and opaque constants of Lean's own.
  6 are or use one of the two declarations in `declined.txt`, which the proved core does not accept. That the program declines these two and the five of `needs-eta.txt`, and no others, is what the third block below shows.
- The cut file has 124 MB and 13,590 declaration records. `verify` answers, after some minutes, `ACCEPTED: yes, with structure eta: all 13590 declaration records of the file (theorems: 8721; axioms: propext, Quot.sound, Classical.choice; with Lean's quotient constants), universe levels below 4`.
  The 8,721 are the 8,482 and 239 others that they use, most of them of Lean's library. A line of the answer names the five declarations that need structure eta, one begins `with the widest cover:`, and one says that the file declares 8 of the 14 operations that Lean's kernel computes by name, and that each gives the right values. `judge_answer.py` ends its line with `as wanted`.
- `same_statements.py` finds 13,590 of 13,590 declaration records the same in every field, `count_kinds.py count` gives the numbers of theorems by kind, and `book_propositions.py` counts 2,214 propositions in both lists and none missing.

The part that has a yes by con-leche's rules alone: without the five declarations and the 17 theorems that are or use one of them.

```sh
python3 -I roots_without.py work/file.ndjson work/file.txt $(cat needs-eta.txt) > work/first-kind.txt
python3 -I lean_export_slice.py slice --export work/file.ndjson --roots work/first-kind.txt --out work/first-kind.ndjson --pin 01c1c9f
echo "ad34524670206a874c0b1f00bbae581cfdfc4f9fea750c2e6b4c902d0aff29e8  work/first-kind.ndjson" | sha256sum -c
../proved-core/.lake/build/bin/proved-core verify --list --budget 200000000 work/first-kind.ndjson > work/answer-first-kind.txt
python3 -I judge_answer.py yes work/answer-first-kind.txt 0 work/first-kind.txt propext,Quot.sound,Classical.choice quotients
```

The file with everything that the reader takes, 8,488 theorems, which is declined. The answer names the seven declarations of both lists: a no lists what con-leche's rules alone do not settle. `verify` needed about 15 GB of memory for it in our run:

```sh
python3 -I roots_without.py work/all.ndjson work/all.txt $(cut -f 1 work/not-read.txt) > work/read.txt
python3 -I lean_export_slice.py slice --export work/all.ndjson --roots work/read.txt --out work/read.ndjson --pin 01c1c9f
../proved-core/.lake/build/bin/proved-core verify --list --budget 200000000 work/read.ndjson > work/answer-read.txt  # exit code 2: declined
python3 -I judge_answer.py declines work/answer-read.txt 2 "$(cat declined.txt needs-eta.txt)" any
```

At the usual work budget `verify` declines the file with 8,482 theorems, because writing out its projections costs more than the limit allows. Without 267 of them it gets a yes there, with structure eta. `not-at-the-usual-budget.txt` names 66 of them; the other 201 use some of these:

```sh
python3 -I roots_without.py work/file.ndjson work/file.txt $(cat not-at-the-usual-budget.txt) > work/usual.txt
python3 -I lean_export_slice.py slice --export work/file.ndjson --roots work/usual.txt --out work/usual.ndjson --pin 01c1c9f
echo "e274a1479cded979ef4b72f6a6e2f0e9eed77dde6abd5e94cb1dd7b4655182d5  work/usual.ndjson" | sha256sum -c
../proved-core/.lake/build/bin/proved-core verify --list work/usual.ndjson > work/answer-usual.txt
python3 -I judge_answer.py yes-eta work/answer-usual.txt 0 work/usual.txt propext,Quot.sound,Classical.choice quotients PM.Signif.nums_sup._f,PM.Signif.nums_reduced,PM.Signif.samePattern_mem._f
```

Ten of the 66 run out of the budget for a declaration. The other 56 are left out for the limit on projections: a solver chose which. We do not say that no file could hold more.

The four blocks were run as written on 2026-12-25, from the public repositories, in a fresh container with 8 processors. Every line came out as described. The largest single process of the first, the second and the fourth block used about 5.0 GB of memory, the check in the third block 15.3 GB, and the container about 14.4 GiB.

## What this does not check

- The programs here are ordinary programs and are proved by nothing. A fault in the slicer cannot make a wrong yes about the file that `verify` reads; it could make that file another one than intended. That is
  what the comparison with the full export is for. The comparison trusts the export.
- Which lemmas are said to be made by Lean follows a rule of ours about places in the source files (`theorem_kinds.lean` states it). It is not a mark that Lean keeps.
- That the export says what the formalization's source says rests on Lean and on lean4export.
- Whether a Lean statement says what the printed proposition says was not looked at here.

## Licence

MIT OR Apache-2.0, at your option, as all material written for this project. The file made by these steps holds
parts of the Principia formalization (MIT OR Apache-2.0) and of Lean's library (Apache-2.0), and is under their licences.
