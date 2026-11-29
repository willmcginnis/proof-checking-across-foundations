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
boolean), a date that is not `YYYY-MM-DD` or is before 2000-01-01, a milestone id in the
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
upstream project re-measured. It touches only:

- `data/*.json`;
- the hand-written prose of [docs/progress.md](progress.md) (its *Where it stands* section
  and its date), and of any other page under `docs/` whose subject changed;
- the generated regions and the charts, by running `python3 scripts/render.py`;
- [CHANGELOG.md](../CHANGELOG.md).

It does **not** touch `README.md`'s hand-written text. Before committing,
`python3 -B scripts/render.py --check` must pass.

## A major milestone

The README changes only at a major milestone. Its generated block shows how many milestones
are met out of how many set, the most recently met with their date, and those in progress,
so the README's text changes exactly when one of those changes in `data/milestones.json`.
`render.py --check` fails until it is re-rendered, which is the signal. The README's chart
is a file of its own, so it follows every update without `README.md` changing.

## Rules for the text

- Dates are ISO and UTC (`2026-11-28`). A fact that was measured says when: "measured 2026-11-28".
- What an upstream project proves is stated as its repository states it, until our own run
  in [docs/verification.md](verification.md) has checked it.
- A milestone's pass condition is written down before the work on it starts.

## Versions

[CHANGELOG.md](../CHANGELOG.md) follows semantic versioning for a record: **major** when a
claim is withdrawn or a state goes backwards, **minor** for new rows, pages or results,
**patch** for corrections and wording.
