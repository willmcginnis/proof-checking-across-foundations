# The file with the theorems of the Principia formalization: how to make it again (alpha)

[&larr; back to the README](../README.md)

`proved-core verify` says yes to one file with 6,532 of the 6,599 theorems of release 11.0.0 of the
[Principia formalization](https://github.com/willmcginnis/principia-mathematica-lean/tree/8d0f35b) (commit `8d0f35b`). What that yes means,
what it does not say, how a theorem is counted, and what is left out are on the
[progress page](../docs/progress.md#files-with-leans-own-axioms). The file itself is not here. This directory holds the programs that
cut it from the formalization's export and compare it with that export, so that a reader can make it and run the check.

(The steps for the smaller file of release 3.0.0, without axioms, are in this directory [as release 0.16.0 of this repository has it](https://github.com/willmcginnis/proof-checking-across-foundations/tree/24c51e0/principia-file).)

| File | What it is |
|---|---|
| `theorem_kinds.lean` | run in the formalization's build, lists the theorems that its own modules define, and says of each whether it is written in a source file or made by Lean |
| `count_kinds.py` | gives the names of those that are in the export, and counts them by kind: made by Lean, the formalization's checks of itself, and the others |
| `not_read.py` | lists the declarations of an export that the proved core's reader takes in no file, such as nested inductive types and opaque constants |
| `lean_export_slice.py` | cuts an export down to a list of theorems and everything they use. It copies the records it keeps, in their order, and numbers them again. It can also swap `String` for `Nat`, as in this project's smaller files; that is not used here |
| `roots_without.py` | takes a list of theorems and some names, and gives the theorems that do not use any of these |
| `same_statements.py` | compares every record of the cut file with the record of that name in the full export: kind, name, type, value, constructors, recursors, and every smaller field |
| `judge_answer.py` | reads a whole answer of `verify --list` and says whether it is the one wanted: the bound, the axioms, and every theorem asked for, or exactly the declarations named as declined |
| `book_propositions.py` | counts the numbered propositions of volume I among a list of theorems, by the formalization's own rule and data |
| `test_….py` | tests of four of these, on small exports and answers |

## The steps

You need Python 3.11 or later, git, [elan](https://github.com/leanprover/elan), the command `sha256sum`, several GB of disk, and 6 GB of memory. In this directory, each line by itself:

```sh
mkdir work
python3 -m unittest -q test_lean_export_slice
python3 -I test_roots_without.py ../verify-tests/lean-funext.ndjson work/test-roots
python3 -I test_same_statements.py ../verify-tests/lean-em.ndjson work/test-same
python3 -I test_judge_answer.py work/test-judge
git clone -q https://github.com/willmcginnis/principia-mathematica-lean work/pm
git -C work/pm checkout -q 8d0f35b8b9766ccb324606e19866467c3e337d9b
git clone -q https://github.com/leanprover/lean4export work/lean4export
git -C work/lean4export checkout -q 076e8e57707e813375e8f9da8bf989799ace9680
cp work/pm/lean-toolchain work/lean4export/lean-toolchain
(cd work/lean4export && lake build)
(cd work/pm && lake build PM Checks.PinnedStatements)
(cd work/pm && lake env ../lean4export/.lake/build/bin/lean4export PM Checks.PinnedStatements) > work/export.ndjson
echo "c41b5fc89ebac7f45b38e893aab3a96451c620ff5705031ffb5bb603016220ec  work/export.ndjson" | sha256sum -c
cp theorem_kinds.lean work/pm/theorem_kinds.lean
(cd work/pm && lake env lean theorem_kinds.lean)
python3 -I count_kinds.py by-module work/pm/kinds.tsv work/export.ndjson > work/all.txt
python3 -I lean_export_slice.py slice --export work/export.ndjson --roots work/all.txt --out work/all.ndjson --pin 8d0f35b
python3 -I not_read.py work/all.ndjson > work/not-read.txt
python3 -I roots_without.py work/all.ndjson work/all.txt $(cut -f 1 work/not-read.txt) PM.Arity.two PM.WithoutRed.Entries.no_all2 PM.Arity.rep_raise2 PM.combines_two PM.QModel.relabel._proof_6 PM.QModel.relabel PM.nth_apart_at_thinned PM.comb_red2_iff_agree2 PM.qthm_relabel PM.red2_of_generated PM.red2_of_comb_dec PM.nthAx_of_full PM.WithoutRed.Tagged.even_ > work/file.txt
python3 -I lean_export_slice.py slice --export work/all.ndjson --roots work/file.txt --out work/file.ndjson --pin 8d0f35b
echo "88f4a346acff23a48baae4d3201e855847c0ff529f88bf44087b923364d939ef  work/file.ndjson" | sha256sum -c
(cd ../proved-core && lake build proved-core)
../proved-core/.lake/build/bin/proved-core verify --list --budget 200000000 work/file.ndjson > work/answer.txt
python3 -I judge_answer.py yes work/answer.txt 0 work/file.txt propext,Quot.sound,Classical.choice quotients
grep -v '^theorem: ' work/answer.txt
python3 -I same_statements.py work/export.ndjson work/file.ndjson
python3 -I count_kinds.py count work/pm/kinds.tsv all=work/all.txt file=work/file.txt
python3 -I book_propositions.py work/pm/data/vol1_items.json work/pm/data/progress.json release=work/all.txt file=work/file.txt
```

What to expect:

- The export has 836 MB. The commit of the exporter is the one that the formalization's own `scripts/external_checkers.py` names.
- `count_kinds.py by-module` finds 6,599 theorems of the formalization in the export. `roots_without.py` leaves out 67 of them. 43 rest on a declaration that `not_read.py` lists: nested inductive types and opaque constants of Lean's own.
  The 13 names in its command are the declarations that the proved core does not accept; the other 24 are among these or use them. That it is these 13 and no others is what the second block below shows.
- The cut file has 75 MB and 10,233 records. `verify` answers, after some minutes, `ACCEPTED: all 10233 records of the file (theorems: 6740; axioms: propext, Quot.sound, Classical.choice; with Lean's quotient constants), universe levels below 4`.
  The 6,740 are the 6,532 and 208 others that they use, most of them of Lean's library. `judge_answer.py` ends its line with `as wanted`.
- `same_statements.py` finds 10,233 of 10,233 records the same in every field, `count_kinds.py count` gives the numbers of theorems by kind, and `book_propositions.py` counts 1,725 propositions in both lists and none missing.

The file with the 13 declarations as well, which is declined; and the file for the usual work budget, without six theorems that run out of it and a seventh that uses two of them:

```sh
python3 -I roots_without.py work/all.ndjson work/all.txt $(cut -f 1 work/not-read.txt) > work/read.txt
python3 -I lean_export_slice.py slice --export work/all.ndjson --roots work/read.txt --out work/read.ndjson --pin 8d0f35b
../proved-core/.lake/build/bin/proved-core verify --list --budget 200000000 work/read.ndjson > work/answer-read.txt  # exit code 2: declined
python3 -I judge_answer.py declines work/answer-read.txt 2 "PM.Arity.two PM.WithoutRed.Entries.no_all2 PM.Arity.rep_raise2 PM.combines_two PM.QModel.relabel._proof_6 PM.QModel.relabel PM.nth_apart_at_thinned PM.comb_red2_iff_agree2 PM.qthm_relabel PM.red2_of_generated PM.red2_of_comb_dec PM.nthAx_of_full PM.WithoutRed.Tagged.even_" any
python3 -I roots_without.py work/file.ndjson work/file.txt PM.F9.Convention.t1_5 PM.F9.Convention.t1_6 PM.F9.PrenexSwitch.t1_5 PM.F9.PrenexSwitch.t1_6 PM.F9.PrintedDrinker.t1_5 PM.F9.PrintedDrinker.t1_6 > work/usual.txt
python3 -I lean_export_slice.py slice --export work/file.ndjson --roots work/usual.txt --out work/usual.ndjson --pin 8d0f35b
../proved-core/.lake/build/bin/proved-core verify --list work/usual.ndjson > work/answer-usual.txt
python3 -I judge_answer.py yes work/answer-usual.txt 0 work/usual.txt propext,Quot.sound,Classical.choice quotients
```

Both blocks were run as written on 2026-12-24, from the public repositories, in a fresh container with 8 processors. Every line came out as described. The largest single process used about 3.5 GB of memory, and the container at most 5.5 GiB.

## What this does not check

- The programs here are ordinary programs and are proved by nothing. A fault in the slicer cannot make a wrong yes about the file that `verify` reads; it could make that file another one than intended. That is
  what the comparison with the full export is for. The comparison trusts the export.
- Which lemmas are said to be made by Lean follows a rule of ours about places in the source files (`theorem_kinds.lean` states it). It is not a mark that Lean keeps.
- That the export says what the formalization's source says rests on Lean and on lean4export.
- Whether a Lean statement says what the printed proposition says was not looked at here.

## Licence

MIT OR Apache-2.0, at your option, as all material written for this project. The file made by these steps holds
parts of the Principia formalization (MIT OR Apache-2.0) and of Lean's library (Apache-2.0), and is under their licences.
