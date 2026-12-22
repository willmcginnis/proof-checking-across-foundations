# The Metamath harness (alpha)

[&larr; back to the README](../README.md)

**ALPHA: scripts as this project uses them, published as they stand.** They are not a
verifier of their own: every verdict comes from the six programs they build. Five of those
six are fetched from their default branches, not from pinned versions (see *Known gaps*).

## What it does

- `build_verifiers.sh WORK_DIR` fetches and builds the six independent Metamath verifiers
  that [set.mm](https://github.com/metamath/set.mm)'s CI used at commit `405ce88` (its
  `.github/workflows/verifiers.yml` at that commit): checkmm, metamath.exe, smetamath,
  metamath-knife, mmj2 and mmverify.py, with a Zulu JDK 11 for mmj2, and fetches set.mm
  itself at that commit, which is pinned in the script. It exits 0 only if every step
  succeeded.
- `run_verifiers.sh WORK_DIR [DB ...]` runs each verifier on two fixtures and on each
  database given (by default the set.mm it fetched), and reads each verdict by the
  harness's own rules (*How a verdict is read*, below).
  `fixtures/good.mm`, a tiny valid database, must be accepted by every verifier;
  `fixtures/bad.mm`, the same database with one wrong proof, must be rejected by every
  verifier; every database given must be accepted. It writes a `results.tsv` and one log per
  verifier and input under `WORK_DIR/results/` (named after the input's file name: see
  *Known gaps*), and exits 1 if any surviving result row records a mismatch (a row can be
  overwritten: see *Known gaps*).

They need bash, git, curl, gcc and g++, a Rust toolchain (cargo), Python 3 and `column`.
They download and build code from the network: run them in a throwaway machine or
container.

## The pm.mm check scripts

Six more scripts, written for an independent check of `pm.mm`, the Metamath database of
Principia Mathematica ✱1 to ✱5 that the companion project
[principia-mathematica-lean](https://github.com/willmcginnis/principia-mathematica-lean)
publishes (*What was measured with it*, below). They need Python 3 (standard library
only) and bash; `axiom_audit.py` also runs metamath.exe and metamath-knife, as built by
`build_verifiers.sh`. Run these scripts inside a throwaway container. The script that ran
them together in the container is not published.

- `verify_matrix.sh WORK_DIR OUT_DIR TAG:EXPECT:ABS_PATH ...` runs the six verifiers built
  by `build_verifiers.sh` on each input, with the verdict expected for it (`accept` or
  `reject`), and writes `OUT_DIR/results.tsv`: per verifier and input, the verdict, the
  verifier's own exit code, the seconds taken and the first error line of its log. Exit 0
  means every recorded row matched its expected verdict; the script does not check that
  every verifier and input produced a row, so check the row count of `results.tsv` (one per
  verifier and input) for completeness. Its verdict rules are
  `run_verifiers.sh`'s for a database not named `set.mm` (*How a verdict is read*), made
  stricter for metamath.exe, smetamath and mmj2 in its version 0.2.0 (below that table).
  Give an absolute output directory (mmj2 is run from inside `WORK_DIR/mmj2`, so a relative
  `OUT_DIR` breaks its parameter file), absolute input paths, and a distinct tag for each
  input, as in *Known gaps*.
- `mmlib.py` is a small Metamath reader used by the other Python scripts. It reads a
  database with no file inclusion and no `$d` statements (it stops at a `$d`), works out
  each assertion's mandatory hypotheses, and turns a proof, compressed or normal, into a
  tree of steps. It checks nothing about validity: the six verifiers do that.
- `axiom_audit.py PM_MM INDEX_JSON METAMATH_EXE METAMATH_KNIFE OUT_DIR` lists, for every
  theorem of `pm.mm`, the `$a` statements its proof rests on, directly and through the
  theorems it cites, and puts each `$a` statement in a class by comparing its text with
  the expected text (PM's rule, primitive propositions and definitions; formula
  building; not from PM; anything else). It compares its lists with metamath.exe's
  `show trace_back … /axioms`, with metamath-knife's axiom-use file (which lists only the
  `ax-` statements) and with the `axioms` field of the companion project's index, and
  exits 1 if any comparison disagrees or a statement lands in no known class. All 21
  expected texts are typed into the script; the nine for PM's own assumptions were read
  against PM as the companion project's comments quote it. The script does not read PM.
- `make_mutants.py PM_MM OUT_DIR` writes seven altered copies of `pm.mm`, each with one
  fault in one proof or statement that keeps the file well formed (a wrong step label,
  swapped premises, a changed symbol in a statement, a deleted step, a wrong variable, one
  theorem's proof under another's statement, a wrong definition cited), and one more copy,
  `d1-false-scaffold`, that every verifier is expected to accept: it adds a false rule and
  proves a contradiction of ✱2·11 with it, to show what acceptance cannot see. It makes no
  fault in a disjoint-variable condition, since `pm.mm` has none.
- `unfold_db.py PM_MM OUT_MM` writes a second database from `pm.mm` with every defined
  sign (⊃, the dot, ≡) written out by PM's definitions ✱1·01, ✱3·01 and ✱4·01, and every
  definitional step dropped: its only assumptions are the two formula-building rules for
  ∼ and ∨, PM's rule ✱1·1 and its primitive propositions ✱1·2 to ✱1·6. The statements are
  written from the original statements, not from the translated proofs, so a translated
  proof that does not prove its restated statement makes the verifiers reject. A different
  valid proof of that statement would pass, so acceptance shows derivability and leaves
  step-for-step correspondence with `pm.mm`'s proof unchecked. What is trusted is the
  `unfold` function and the eight assumptions the script writes out. It stops if it meets a
  definitional step it cannot drop.
- `unfolded_control.py PM_UNFOLDED_MM OUT_MM` writes one altered copy of the unfolded
  database (the same fault as the first altered copy of `pm.mm`), the negative control
  for it.

These six are the versions of the run of 2026-11-29 (2026-11-30 in UTC) named below (`verify_matrix.sh` 0.2.0;
the other five are the versions the earlier run used too), except for comment lines and
for the text of two Metamath comments the scripts write into their output (the header of
`unfold_db.py`'s database, and one comment in `make_mutants.py`'s `d1` copy), all changed
for publication; no check reads those comments.

## How a verdict is read

Three of the six exit 0 even when they find an error (observed on `fixtures/bad.mm` in a
run of these scripts on their two fixtures on 2026-11-29), so their verdict is read from
their output. These are the harness's own rules, as `run_verifiers.sh` implements them; a
verifier's output means its standard output and standard error together:

| Verifier | The harness counts a rejection when |
|---|---|
| checkmm | it exits non-zero |
| metamath.exe | its output contains `?Error` anywhere, or has a line starting `?Warning` (its exit status is not read) |
| smetamath | its output contains `:Error:` or `:Warning:` (its exit status is not read) |
| metamath-knife | it exits non-zero. For a database whose path ends in `/set.mm` it is run with `--verify-usage` and `--verify-markup` as well; if that run succeeds, the harness runs metamath-knife again with `-D` and requires the list of discouraged statements it writes to equal the `discouraged` file beside that database |
| mmj2 | a line of its output contains `Exception` or matches the pattern `.-..-[0-9]{4}` (a message code such as `E-PR-0007`), unless that line also contains `I-UT-0015` or `I-MA-0001` (its exit status is not read) |
| mmverify.py | it exits non-zero |

`verify_matrix.sh` 0.2.0 reads the same rules with one addition for the three verifiers whose
exit status the harness does not read: an accept also needs exit status 0, and for two of
them the line that shows the run finished. For metamath.exe that is `All proofs in the
database were verified in`, and for smetamath its `verify <N>ms` timing line (it is run with
`--timing`); both are printed after errors too, so they mark a finished run, not an accept.
mmj2 prints no such line in these runs (its last output on an accepted run is the echo of
its last command, printed before that command runs), so for mmj2 only exit status 0 is
added. A metamath.exe or smetamath run that crashed or never started, printing no error
line, now reads as a rejection; for mmj2, only one that exits non-zero does.
`run_verifiers.sh` is unchanged.

## What was measured with it

Milestone M1 ([docs/progress.md](../docs/progress.md#milestones)): *every verifier in
set.mm's own CI accepts set.mm at a pinned commit and rejects a planted bad proof*. Met on
2026-10-15: all six accepted set.mm at `405ce88` and rejected the planted bad proof. The
two scripts and the fixtures here are the versions that made that run; only comment lines
differ (checked against the project's work repository on 2026-11-29). Apart from the
fixture run named above and the pm.mm check below, the scripts were not re-run.

**An independent check of pm.mm**, run by this project in throwaway containers. The
subject is `metamath/pm.mm` of
[principia-mathematica-lean](https://github.com/willmcginnis/principia-mathematica-lean)
at its public commit
[`7c9b1fa`](https://github.com/willmcginnis/principia-mathematica-lean/blob/7c9b1fa/metamath/pm.mm)
(sha256 `84943fbd748c1c01cb602b6985003e47bd4f3493155a321c3e27e0f7f04c97e1`, 113,369 bytes),
checked on 2026-11-29 (2026-11-30 in UTC) with every script below. An earlier run on 2026-11-29, on the
file at the companion project's commit `4aae893` (sha256 `67f37849…2a9b4b`), gave the same
78 verdicts and exit codes under the older verdict rule. The two files have the same 8,334
tokens outside `$( … $)` comments, in the same order. The verdicts and the other figures of
the run are entered by hand from that run's log and result tables (not published). The two
token counts on this page, 8,334 here and 8,109 below, are not in that log: each comes from
a separate text comparison made for this check, outside the container run and recorded
apart from it (not published).

- The six verifiers, built by `build_verifiers.sh` and run by `verify_matrix.sh` 0.2.0,
  accepted `pm.mm`, rejected `fixtures/bad.mm` and accepted `fixtures/good.mm`, and rejected
  each of the seven altered copies written by `make_mutants.py`. They accepted the unfolded
  database written by `unfold_db.py` (all 193 theorems) and rejected its control from
  `unfolded_control.py`. They also accepted `d1-false-scaffold`, as expected: they check
  proofs against whatever is assumed. 78 of 78 verdicts were the ones expected.
- Those 78 verdicts were read with the stricter rule of `verify_matrix.sh` 0.2.0 (*How a
  verdict is read*); none differs from the earlier run's. No input made a verifier crash,
  so the rule's new clauses were not seen to turn a run into a rejection; for mmj2 the rule
  adds only exit status 0.
- The companion project's own `metamath/pm-unfolded.mm` at `7c9b1fa` (sha256
  `7d73941c…cb0c87f`), written by its own tool rather than by `unfold_db.py`, was compared
  with the one `unfold_db.py` writes from the public `pm.mm`. The two are not byte-equal:
  the first difference is at byte 20, in the header comment. Outside comments their proofs
  are encoded differently (the first difference is in the proof of `t2_06`), but with
  comments and proofs set aside they are the same 8,109 tokens in the same order: the same
  statements, with the same labels, in the same order, and the same eight assumptions. The
  six verifiers accepted the companion project's file too (6 of 6). A verifier accepts any
  valid proof of a statement, so this does not show that its proofs are a step-for-step
  translation of `pm.mm`'s.
- `axiom_audit.py`: `pm.mm` makes 21 assumptions: 9 are PM's (the rule ✱1·1, the primitive
  propositions ✱1·2 to ✱1·6, the definitions ✱1·01, ✱3·01, ✱4·01), 5 build formulas, and 7
  are not from PM (the machinery that states and uses definitions); none fell outside the
  known classes. For all 193 theorems its lists of what each theorem rests on equal
  metamath.exe's full lists (syntax statements included), metamath-knife's on the `ax-`
  part (knife lists only those), and the companion project's index on the assertions with
  typecode `⊢` (`|-`): the `axioms` fields compared matched that subset.
- What this does and does not show: that each proof follows step by step from the
  database's own assumptions, and that all six verifiers accepted proofs of the 193
  unfolded statements from the two formula-building rules and PM's ✱1·1 to ✱1·6, with the
  definitions written out. Acceptance shows derivability; it leaves step-for-step
  correspondence between the unfolded proofs and `pm.mm`'s unchecked. It does not show that the
  assumptions or the theorems' statements are PM's as printed. The script compared each
  of the 21 assumptions with an expected text typed into it. For the nine that are PM's,
  those texts were read against PM as the companion project's comments quote it; the other
  twelve are formula-building rules and the machinery for definitions, with no quoted PM
  text behind them. No page images were opened, and the theorems' statements were not
  compared with PM here.
- As in *Known gaps*, checkmm, mmj2's jar and mmverify.py were fetched from their default
  branches, and their file hashes were not recorded in this run.

## Known gaps

- **Versions are not pinned.** checkmm, metamath.exe, metamath-knife, mmj2 (its jar and
  macros) and mmverify.py are fetched from their default branches. For metamath.exe and
  metamath-knife the scripts log the commit they built; for checkmm, mmj2 and mmverify.py
  nothing records which version was built, so a later run may not be using the same
  programs. smetamath is pinned to version 3.0.0 on crates.io.
- None of the harness's own direct downloads is checked against a checksum. The JDK
  archive's SHA-256 is logged, not compared with a known value.
- **Give absolute paths, and a distinct name to each database.** `build_verifiers.sh`
  changes into `WORK_DIR` and then uses the path as given, so a relative `WORK_DIR` breaks
  it. mmj2 is run from inside `WORK_DIR/mmj2`, so a relative `DB` path is resolved from
  there. Logs and result rows are named after each database's file name without `.mm`, so
  two databases with the same file name overwrite each other's, and a database named
  `fixture-good.mm` or `fixture-bad.mm` overwrites a fixture's. The scripts do not check
  for any of this.

## Licence

These scripts and fixtures are licensed under MIT OR Apache-2.0, at your option, as is all
material written for this project (the repository README's *Licence* section). The programs they fetch carry their own licences, and none of their code is
in this directory.
