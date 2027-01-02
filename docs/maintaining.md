# Maintaining this record

[&larr; back to the README](../README.md)

Notes for whoever updates the record. They say which files an update touches, so that the
README stays a stable front page and the pages under `docs/` carry the figures.

## Regenerating the tables and charts

The pages listed in `TARGETS` in `scripts/render.py` (`README.md`, `docs/progress.md`,
`docs/upstream.md` and `docs/verification.md`) are generated and checked: each table between
a pair of markers on them, and every chart under `docs/charts/`, is drawn from
`data/*.json`. A marker pair on any other page would be neither generated nor checked, so on
any other Markdown page at the repository root or under `docs/`, a line beginning
`<!-- generated:` outside a fenced code block is an error (exit 2). The markers are:

```
<!-- generated:NAME:start -->
...replaced on every render...
<!-- generated:NAME:end -->
```

Text outside the markers is hand-written and is never touched. From the repository root:

```sh
python3 scripts/render.py              # rewrite every generated region and chart
python3 -B scripts/render.py --check   # write nothing; exit 1 if anything is stale
```

Both need only Python 3 and its standard library. Run the check with `-B`: `--check`
itself writes no page or chart, and `-B` stops Python from writing a `__pycache__`
directory when it imports `scripts/charts.py`, so the check leaves the tree exactly as it
found it. The output depends on nothing but the data files and the hand-written text, so it
is the same on any machine. `--check` exits 0 when everything matches, 1 when a page or
chart differs from what the data says, and 2 on a data or marker error: a missing or
unexpected key, a key repeated within one object, a verification state that
`meta.states` does not declare, a value of the wrong type (the string `"false"` is not a
boolean), a date that is not `YYYY-MM-DD` or is before the year 2000, a milestone id in the
`covered_by` or `related` lists of `data/checking-taken-in.json` that
`data/milestones.json` does not have, a taken-in milestone id listed twice in
`data/checking-taken-in.json`, a section heading of the taken-in work on
`docs/progress.md` (or its parent heading) whose GitHub anchor is another `#`-style
heading's on the page, a line that begins
`<!-- generated:` but is not a complete start or end marker, a nested or repeated start
marker, or an end marker that does not match its start. On exit 1 it prints a diff for
each page that differs and the file name of each chart that differs.

## A routine update

A routine update is new figures: a milestone met or started, a verification step run, an
upstream project re-measured. It normally touches only:

- `data/*.json`;
- the hand-written prose of [docs/progress.md](progress.md) (its *Where it stands*
  section), and of any other page under `docs/` whose subject changed;
- the generated regions and the charts, by running `python3 scripts/render.py`;
- [CHANGELOG.md](../CHANGELOG.md).

It normally does **not** touch `README.md`'s hand-written text (that changes in the cases
the next section names). Before committing,
`python3 -B scripts/render.py --check` must pass.

## A major milestone

The README's hand-written text normally changes only at a major milestone, to correct an error (as in 0.10.1) or what it leaves out (as in 0.25.0), or when a
code directory is first published (as in 0.4.0, which added `checker/`, `proof-slice/` and `metamath-harness/` and rewrote
the README's hand-written text to point to them, 0.5.0, which added `proved-core/`, and 0.8.0, which added `derivation-certificates/`). Release 0.11.0 changed it for a major milestone, the wider
proved core and the theorems for three files, and release 0.12.0 for another, those theorems without their
acceptance condition, with the new directory `kernel-acceptance/`. Release 0.13.0 changed it for milestone U and two new
directories, `zf-stages/` and `speed-test/`. Release 0.14.0 changed it for milestone BF5, the theorems about all 28 propositions of ✱9 (✱9·31 only under the definitions as printed). Release 0.15.0 changed it for milestones EF1 and EF2, a theorem for every file, for a correction to
what it said of the older theorems, and for a new directory, `verify-tests/`. Release 0.16.0 changed it for milestone EF3, a yes for 2,231 theorems of the Principia formalization in one file, and for a new directory, `principia-file/`. Release 0.17.0 changed it for milestone EF4, files with Lean's own axioms. Release 0.18.0 changed it for milestones EF5 and EF6, a yes that is about the bytes of the file and, with ten times the usual work budget, a yes to a file with 7,190 of the 7,235 theorems of the formalization's release 12.0.0, and for a new directory, `tools/verify-bytes/`. Release 0.19.0 changed it for milestone EF7, two chapters with a proof that Lean's own kernel checked, and for a new directory, `subjects/`. Release 0.20.0 changed it for the measurement of the formalization's release 13.0.0, and for a link to what is proved of the kernel's arithmetic. Release 0.21.0 changed it for milestone EF9, a second kind of yes, and for the formalization's release 14.0.0. Release 0.22.0 made it shorter, with pointers for the older results, and changed it for milestones EF11 and EF12, opaque constants and all numbered propositions of a release with a proof that Lean's own kernel checked. Release 0.23.0 changed it for milestone U2, the propositions of ✱2 to ✱5 over the laws of milestone U, and for a new directory, `zf-wider/`. Release 0.24.0 changed it for the measurement of Lean's own library, and its list of licences. Release 0.26.0 changed it for the measurement of the formalization's release 18.0.0. Release 0.27.0 changed it for milestones FT1, FT2 and P2, and for three new directories, `finite-tower/`, `finite-tower-acceptance/` and `pm-ramified-interpretation/`. Release 0.28.0 changed it to call one program, the proved core, this project's checker, and to say who has read this repository. Its generated milestone block shows how
many milestones are met out of how many set, the most recently met, those
in progress and the IDs of those not started, so that block changes exactly when one of
those changes in `data/milestones.json`.
`render.py --check` fails until it is re-rendered, which is the signal. The README's chart
is a file of its own, so it follows every update without `README.md` changing.

## The code directories

`checker/`, `proof-slice/`, `proved-core/`, `derivation-certificates/` (with
`derivation-certificates/star9/`), `bounded-chain/`, `bounded-fragment/` (with `bounded-fragment/link/`), `kernel-acceptance/` (with `kernel-acceptance/link/`), `zf-stages/` (with `zf-stages/subject/` and `zf-stages/link/`), `zf-wider/` (with `zf-wider/subject/` and `zf-wider/link/`), `finite-tower/`, `finite-tower-acceptance/`, `pm-ramified-interpretation/`, `speed-test/`, `verify-tests/`, `tools/verify-bytes/`, `principia-file/` and `metamath-harness/` hold alpha code, each
with a README of its own. They are not drawn from `data/`, and `scripts/render.py` neither renders nor
checks them. A figure stated in one of those READMEs names the run it came from; when the
code changes, its README changes in the same update, and so does any page under `docs/`
that repeats the figure. `subjects/` holds the input files of `kernel-acceptance/` that are published, a directory with a `NOTICE.txt` for each of two releases of the Principia formalization; `zf-wider/subject/export/` holds a part of one of them, with a `NOTICE.txt` too. `finite-tower-acceptance/files/` holds the two files of the first subject, which `kernel-acceptance/` is about too, and parts and copies of them, with a `NOTICE.txt`.

## Rules for the text

- No dates in running prose or headings: the git history says when something changed. A date may stand in the
  changelog, in a table cell, or where it identifies a source. A fact that was measured names what it was
  measured with: the version of the program, the release, the commit, the machine.
- Dates are ISO (`YYYY-MM-DD`). Dates from release 0.5.0 on are California dates;
  some entries give the UTC date beside them where it differs, and the changelog's headings and the milestone
  dates give the California date alone. Earlier entries are UTC dates and are not re-dated.
- What an upstream project proves is stated as its repository states it, until our own run
  in [docs/verification.md](verification.md) has checked it.
- A milestone's pass condition is written down before the milestone is marked started. Where a condition was worded only after the result, it says so in its first words, as those of EF11, EF12, U2, FT1, FT2, P2 and K.1 to K.6 do.
  K.1 to K.6 are about the proved core. What they say about coverage rests on named files, so when that program changes, `bash run.sh ARENA-DIR` in `verify-tests/` is run again. It prints the answers to the arena's files and to the two for β by name; of the other tests it says whether every answer is the one expected. Not part of it, and given to `verify` by themselves, are the six altered copies of the first subject that the conditions and notes name, the files for 2 + 2 and those with long numbers.

## Versions

[CHANGELOG.md](../CHANGELOG.md) follows semantic versioning for a record: **major** when a
claim is withdrawn or a state goes backwards, **minor** for new rows, pages or results,
**patch** for corrections and wording.
