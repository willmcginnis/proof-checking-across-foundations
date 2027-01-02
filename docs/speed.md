# Speed: five checkers on the same files

[&larr; back to the README](../README.md)

Five programs that check Lean export files, run on the same four files (milestone B1). Each was timed on the
files it accepts; two of the five decline the fourth.

**The proved core timed here is version 0.7.0. The one published now is a rebuilt one** (rebuilt as 0.9.3 in release 0.16.0, and then much faster on the ✱9 file; now 0.19.0). It has not been run
with this script; what was measured of it is [below](#the-proved-core-since-release-0160).

**The other program of this project in the tables is the older one, [`checker/`](../checker/README.md).** The project's checker is the proved core.

**Read the tables with these conditions.**

- **The programs do different work, and different things are proved about them**
  ([below](#what-each-program-checks)). Accepting a file faster says nothing about being right.
- **The machine was shared and busy.** So compare processor time, not wall time, and do not read
  anything into a difference under about 20%.
- **Threads: only con-leche and nanoda were asked for one thread.** The other three have no such option. Nothing in the
  source of this project's two programs starts a second thread, and `leanchecker`'s source (Lean 4.36.0) checks an export
  file's declarations one after another. con-leche and nanoda can use more; their runs with 8 are in the raw data.
- **Peak memory below about 7 MiB is not reliable.** That is every figure for nanoda but the last one.
- **This project's two programs are slow where a proof needs much computing, and they decline the whole
  Principia.** On the ✱9 file the older program takes 63 times con-leche's processor time, and the proved core, in version 0.7.0, 72 times.
- All four files come from one project, the Principia formalization. They say little about other mathematics.

Each time is the middle value of the runs, with the lowest and highest in brackets. Processor
time is the program's own and the system's together. Every time includes starting the program, and a few thousandths of
a second for the timing tool (GNU time). The first table, for a file with one definition, shows roughly how much that is.
Memory is the middle value of the runs' peaks.

**Start-up: a file with one definition**

| Program | Runs | Processor time, s | Wall time, s | Peak memory, MiB |
|---|---|---|---|---|
| this project's older program 0.6.0 | 15 | 0.006 (0.005 to 0.276) | 0.014 (0.008 to 0.361) | 19 |
| this project's proved core 0.7.0 | 15 | 0.006 (0.005 to 0.023) | 0.011 (0.005 to 0.035) | 19 |
| con-leche `4d39834`, `--verified` | 15 | 0.009 (0.008 to 0.129) | 0.023 (0.010 to 0.169) | 19 |
| nanoda `0da9f98` | 15 | 0.003 (0.002 to 0.006) | 0.005 (0.002 to 0.013) | 2 |
| official Lean 4.36.0, `leanchecker` | 15 | 0.036 (0.032 to 0.123) | 0.069 (0.037 to 0.297) | 43 |

**The first subject** (399 declarations)

| Program | Runs | Processor time, s | Wall time, s | Peak memory, MiB |
|---|---|---|---|---|
| this project's older program 0.6.0 | 15 | 0.068 (0.066 to 0.094) | 0.109 (0.072 to 0.155) | 25 |
| this project's proved core 0.7.0 | 15 | 0.076 (0.074 to 0.557) | 0.122 (0.079 to 1.06) | 25 |
| con-leche `4d39834`, `--verified` | 15 | 0.027 (0.024 to 0.050) | 0.048 (0.030 to 0.110) | 23 |
| nanoda `0da9f98` | 15 | 0.016 (0.016 to 0.017) | 0.021 (0.017 to 0.054) | 3 |
| official Lean 4.36.0, `leanchecker` | 15 | 0.069 (0.064 to 0.479) | 0.110 (0.069 to 1.36) | 45 |

**The first subject with `String` kept** (726 declarations)

| Program | Runs | Processor time, s | Wall time, s | Peak memory, MiB |
|---|---|---|---|---|
| this project's older program 0.6.0 | 15 | 0.288 (0.279 to 1.23) | 0.407 (0.322 to 2.34) | 41 |
| this project's proved core 0.7.0 | 15 | 0.346 (0.328 to 0.985) | 0.492 (0.349 to 1.50) | 41 |
| con-leche `4d39834`, `--verified` | 15 | 0.070 (0.066 to 0.594) | 0.097 (0.068 to 0.751) | 25 |
| nanoda `0da9f98` | 15 | 0.034 (0.031 to 0.037) | 0.048 (0.035 to 0.088) | 3 |
| official Lean 4.36.0, `leanchecker` | 15 | 0.098 (0.094 to 0.666) | 0.129 (0.099 to 0.925) | 47 |

**The ✱9 file** (361 declarations)

| Program | Runs | Processor time, s | Wall time, s | Peak memory, MiB |
|---|---|---|---|---|
| this project's older program 0.6.0 | 7 | 6.17 (5.79 to 6.85) | 7.90 (6.68 to 10.6) | 33 |
| this project's proved core 0.7.0 | 7 | 6.98 (6.72 to 7.08) | 8.86 (7.83 to 10.8) | 33 |
| con-leche `4d39834`, `--verified` | 15 | 0.098 (0.093 to 0.107) | 0.138 (0.108 to 0.248) | 25 |
| nanoda `0da9f98` | 15 | 0.065 (0.063 to 0.076) | 0.099 (0.074 to 0.154) | 4 |
| official Lean 4.36.0, `leanchecker` | 15 | 0.152 (0.135 to 0.499) | 0.197 (0.160 to 1.15) | 49 |

**The whole Principia export** (release 3.0.0, 773 MB)

| Program | Runs | Processor time, s | Wall time, s | Peak memory, MiB |
|---|---|---|---|---|
| this project's older program 0.6.0 | - | no time: it declines the file | - | - |
| this project's proved core 0.7.0 | - | no time: it declines the file | - | - |
| con-leche `4d39834`, `--verified` | 5 | 79.3 (70.6 to 100.0) | 111.5 (90.4 to 150.4) | 592 |
| nanoda `0da9f98` | 5 | 93.4 (90.5 to 95.3) | 125.4 (120.6 to 138.3) | 753 |
| official Lean 4.36.0, `leanchecker` | 5 | 154.6 (149.6 to 160.1) | 213.6 (199.2 to 219.7) | 1,112 |

<sub>Computed by [`speed-test/summarize.py`](../speed-test/summarize.py) from
[the runs](../speed-test/runs-2026-12-22.tsv), one line per run.</sub>

con-leche counts 237 records in the ✱9 file, where this project's programs and nanoda count 361
declarations: they count each constructor and recursor by itself.

Both of this project's programs read the whole Principia export before they decline it: it uses axioms,
mutual and nested inductive types, opaque constants, quotients and string literals, which they do not
cover (the proved core has taken string literals since release 0.16.0, and its command `verify` Lean's axioms and quotients since 0.17.0). The kernel arena, a public set of test files, has 16 valid files made to test speed. With
one file of Lean's own library beside them, con-leche and nanoda accept all 17. This project's proved core 0.7.0 accepted 4 of them,
with a limit of 200,000,000 steps a declaration. Version 0.9.3 accepts 6, with the same limit.

Why these two programs are slower was not tested. One known difference is that neither remembers a
type or a comparison it has already worked out. The rebuilt proved core does.

## The proved core since release 0.16.0

These figures are of version 0.9.3 and of other runs than the tables above, made on the same machine, also shared and busy. So set them beside the tables only roughly.

| File | Runs | Work budget, steps a declaration | Processor time of `check`, s | Peak memory, MiB |
|---|---|---|---|---|
| the first subject | 3 | 20,000,000, the usual one | 0.08 (0.07 to 0.08) | 12 |
| the first subject with `String` kept | 3 | 20,000,000 | 0.20 (0.20 to 0.20) | 17 |
| the ✱9 file | 3 | 20,000,000 | 1.03 (0.94 to 1.14) | 30 |
| all 28 propositions of ✱9 | 3 | 20,000,000 | 1.45 (1.37 to 1.46) | 41 |

The two versions of the first subject are too small to say more than that the new core is not slower. On the ✱9 file it takes about a seventh of what version 0.7.0 took, and still some ten times con-leche's
processor time in the table above.

On the file with 2,231 theorems of the Principia formalization's release 3.0.0, `verify`, with ten times the usual work budget, took 181 seconds of processor time and con-leche 4.9, one run each, some 37 times as long
([docs/progress.md](progress.md#2231-theorems-of-the-principia-formalization-in-one-file)). The whole export of that release it still declines. No times are given for release 11.0.0.

To one file with 70,318 theorems of `Init` and `Std`, with `autoParam` and `optParam` written out ([Lean's own library](progress.md#leans-own-library)), `verify` of version 0.19.0 says yes, with structure eta, at the usual budget. It took 2,362 seconds of processor time and con-leche 91, one run each, some 26 times as long.

## What each program checks

| Program | What it does with the file | What is proved about it |
|---|---|---|
| this project's older program 0.6.0 | Reads the file, rewrites projections and number literals into plain terms, checks every definition, theorem and inductive type; declines a file that uses parts of Lean it lacks | This project has no soundness proof for it. Its verdicts were compared with the proved core's, not proved equal |
| this project's proved core, 0.7.0 in the tables | The same, with separate code for the checks | Whatever the core of version 0.7.0 accepts follows the rules of con-leche's fragment, and since release 0.15.0 a yes of its command `verify` has [a theorem](progress.md#one-theorem-for-every-file) ([proved-core/](../proved-core/README.md)). Not covered in 0.7.0: reading the file, the rewriting, the compiled program. (Since release 0.18.0 a yes of `verify` is [about the bytes of the file](progress.md#a-yes-is-about-the-bytes-of-the-file); the compiled program is still trusted) |
| con-leche `4d39834`, with `--verified` | Reads the file and checks every record. This mode makes some extra comparisons that its proof needs | As its README states: given a suitable set theory, the declarations of an accepted file have a model ([docs/upstream.md](upstream.md)). What it trusts is listed there. Its theorem is stated for the command without `--jobs=1`, which was added here |
| nanoda `0da9f98` | Reads the file and checks every declaration | Nothing that we know of |
| official Lean 4.36.0, `leanchecker --from-export` | Reads the file with Lean's reader and hands each definition, theorem and inductive type to Lean's own kernel, except declarations marked unsafe or partial, which it skips. It takes any axiom a file declares as an assumption | Nothing that we know of. It is the reference the others are compared with |

## How it was timed

- **Files**, by the first 16 digits of their sha256: the first subject `6fd53cecd4b17387`, the first
  subject with `String` kept `a3e70c8abdbf1548`, the ✱9 file `c22754433a8b4079`, the Principia export
  `63c1f8c3ba467be0`. What the first three hold is in [docs/progress.md](progress.md#the-files-and-the-older-theorems-about-them). The start-up file,
  `82023f63efe0d75e`, is not this project's: it is a test of the kernel arena that con-leche's repository carries
  ([speed-test/](../speed-test/README.md#what-a-reader-can-and-cannot-repeat)).
- **Order.** One run of each program on each file to warm up, then 15 rounds in shuffled order. A program that took more
  than 2 seconds to warm up on a file was run 7 times on it, and one that took more than 20 seconds 5 times.
- **A refusal gets no time.** A program is timed on a file only if it accepts it in the warm-up, and every timed run
  accepted again. The raw data keeps the warm-up runs too, the refusals among them.
- **Options.** This project's two programs had a limit of 200,000,000 steps a declaration on the ✱9 file and their default
  of 20,000,000 elsewhere; con-leche `--verified --jobs=1`; nanoda with one thread and the extensions for number and
  string literals on; `leanchecker --from-export`. On the Principia export nanoda was also allowed the axiom `Lean.trustCompiler`; without it, it stops at a
  function of core Lean that names it.
- **Machine.** An AMD Ryzen Threadripper PRO 5945WX, 24 hardware threads, in a container. Its load average,
  read just before each timed run, was between 24 and 111; read once a minute while they ran (that log is
  not published), it was between 24 and 125. Two fixed jobs were timed among the others: their middle processor time
  was within 5% of their lowest, and their highest 25 to 32% above their middle.

The older program is the version published here. The proved core 0.7.0 was published in releases 0.11.0 to 0.14.0 and is in this repository's history. con-leche and nanoda were built by this project from
the commits named.

## Milestone B1

B1 is **in progress**. Its pass condition ([docs/progress.md](progress.md#milestones)) was worded after these results
were seen, so meeting it shows less than it would have otherwise. These runs meet it except for one clause: it says that
the script asks each program for one thread, and three of the five have no option for that.

The condition does not ask that others can repeat the runs, and for one of the four files they cannot. The script is
published ([speed-test/](../speed-test/README.md)), and so are, since release 0.27.0, [the first subject and the version with `String` kept](../finite-tower-acceptance/files/NOTICE.txt), but the ✱9 file
is not in this repository. The tool that cut it is, since release 0.16.0 ([principia-file/](../principia-file/README.md)); the list of theorems it was given is not.
