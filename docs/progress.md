# Progress

[&larr; back to the README](../README.md)

The current figures of this record. This page, the other pages under `docs/` and the charts
take each routine update; the README changes only at a major milestone, or when a code
directory is first published ([docs/maintaining.md](maintaining.md)).

<!-- generated:chart-milestones:start -->
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="charts/milestones-dark.svg">
  <img alt="Milestone chart: tiles show each of the 23 milestones in the order set, by its state now (8 met); a step line counts milestones by the date each was first met. Every milestone is also in the table of docs/progress.md." src="charts/milestones-light.svg" width="880">
</picture>
<!-- generated:chart-milestones:end -->

## Where it stands

As of **2026-11-29**. Dates from release 0.5.0 on are California dates, with the UTC date
beside them where it differs; earlier entries are UTC dates. The small
checker is published as alpha code, version 0.3.2; no
soundness proof of it exists. A re-implementation of checker 0.2.0's definition and
theorem checks is proved against con-leche's proof fragment (milestone PC1). The first proof is planned on the base that con-leche's proof uses (ZF without infinity and
choice plus an ω-chain of Grothendieck universes, as its README states); plain ZF, set.mm
and the ramified theory of Principia Mathematica are the further goals.

What was measured, all on 2026-10-15, while the plan was made:

- **The subject.** The Principia Mathematica derivations use no axioms, so the target is
  ZF rather than ZFC. They reach at most universe level 2 and use no quotients.
- **The kernel features they need**, found by switching each feature off in an
  instrumented nanoda: eta for functions (17 declarations); K-like reduction (only through
  `eq_of_heq`); proof irrelevance (only through `String`); structure eta or unit (2 test
  theorems); Nat literal arithmetic.
- **The Metamath side.** All six verifiers in set.mm's own CI accept set.mm at `405ce88`
  and reject a planted bad proof. The 346 set.mm theorems that cite Principia use only
  logic and ZF: no axiom of infinity, no choice. Two programs agree on that.
- **con-leche**, the Lean FRO's verified checker, accepted all 167,603 declarations of the
  Principia build, at the formalization's commit `8dbf6e2` (whose export is byte-identical to that of the subject pin `6b95af9`), in that formalization's own
  release check, which its `docs/VERIFICATION.md` documents. This is separate from this project's
  2026-11-29 verification run, whose run on the Principia export is still pending.

Measured 2026-11-28: the upstream projects were surveyed again ([docs/upstream.md](upstream.md)).
con-leche now has two siblings, con-ron (Rust) and con-agua (x86-64 assembly), each with a
Lean theorem tying it back to con-leche, by their READMEs. The models their theorems state
assume more than plain ZF. What each theorem covers, and under which assumptions, is in each
project's own README and OVERVIEW.

Run 2026-11-29: con-leche at `4d39834`, con-ron at `62cd8ab` and con-agua at `472e4a8`
each built, had the axioms of the theorems named in the verification table printed, and rejected a known-bad input
([docs/verification.md](verification.md)). For con-leche and con-agua, Lean printed only
`propext`, `Classical.choice` and `Quot.sound`. For con-ron it also printed the fourth
axiom that con-ron's OVERVIEW documents, so that step is marked *differs*: it matches
con-ron's own account and not this project's stricter criterion.

Done 2026-11-29: the slicer (milestone N3), a tool that cuts a self-contained export holding
exactly the declarations a chosen set of theorems depends on. Its slices of ✱1 to ✱5 were
accepted by con-leche and by nanoda.

Published 2026-11-29 as alpha code, work in progress: the small checker, then at version
0.2.0, with a small proof experiment over con-leche's proof fragment
([proof-slice/](../proof-slice/README.md)) and the Metamath harness that measured
milestone M1 ([metamath-harness/](../metamath-harness/README.md)).

The small checker now published is version 0.3.2 ([checker/](../checker/README.md)). It
checks inductive blocks, computing for each the conditions of con-leche's fragment, and
implements ι-reduction; no proof connects that code to the fragment. On one run, started
2026-11-29 (2026-11-30 in UTC), on the first subject (the slice of the 195
theorems of ✱1 to ✱5 whose slice does not reach the hypothesis rule, with `String`
swapped out: 399 declarations), it accepted all 399: the 195 theorems, the 177
definitions and the 27 members of the six inductive blocks; the file exits 0. Each of 19
deliberately broken variants of the subject was rejected, and 3 correct controls were
accepted; 106 of 106 checks of that run passed. Four independent reviews read the code of
versions 0.3.0 to 0.3.2; none of them is a proof. Of the two that read 0.3.0, the first
reported no finding and the second found three defects. Version 0.3.1 fixed the first two,
and the third for the case found; a review of it found the first two fixed and two narrower
routes to the third, on which one declaration's own verdict could be wrong while the file
still exited 2. Version 0.3.2 closes both routes, and a review of it found them closed and
reported no new finding. Each fix has a test (the
checker's README). No soundness proof of the checker exists. The checker implements parts of K.1
(Π types, β-reduction), K.2 (proof irrelevance), K.3 (structures: projections), K.4
(inductive types: single blocks, not mutual, nested or reflexive, and ι) and K.5
(universe levels). K.1 to K.6 are recorded as "not started". Each needs a written pass
condition before it can be marked started.

Done 2026-11-29: milestone PC1, a re-implementation of checker 0.2.0's definition and
theorem checks, proved against con-leche's fragment
([proved-core/](../proved-core/README.md)). For any declaration list the trusted reader
produces, every definition and theorem the re-implementation marks accepted satisfies
con-leche's `DefOk`/`ThmOk` against the declarations before it; inductive-block members and
declined declarations are unchecked assumptions. The proof is not about checker 0.3.2.
On the first subject it accepts 367 of the 372 definitions and theorems, 192 of the 195
theorems, and exits 2. Its agreement with checker 0.2.0's core was measured, not proved:
on the subject the 399 per-declaration lines are identical, and on 11 altered and control
files the output and exit code are identical. Its statement
that a model exists needs an instance of con-leche's `IndLib` that neither con-leche's
fragment at the pinned commit nor this development supplies.

Run 2026-11-29 (2026-11-30 in UTC): an independent check of `pm.mm`, the Metamath database of ✱1 to ✱5
that the Principia formalization's project makes, as published at that project's commit
`7c9b1fa` (sha256 `84943fbd…f04c97e1`). Six Metamath verifiers accepted it, each of seven
altered copies was rejected by all six, and an unfolded copy whose only assumptions, beside
the two rules that build formulas, are PM's ✱1·1 to ✱1·6 was accepted by all six: 78 of 78
verdicts as expected (`verify_matrix.sh` 0.2.0, which for three of the verifiers now also
needs exit status 0 and, for two of them, the line that shows the run finished). That
project's own unfolded database at the same commit has the same statements as ours and
differently written proofs, and all six accepted it too. An earlier run, on the file at
commit `4aae893`, gave the same verdicts; outside comments the two files are the same. This
shows that each proof follows from the database's assumptions, not that the statements are
PM's as printed. Details: [metamath-harness/](../metamath-harness/README.md).

In progress: running each of the three checkers on the Principia export
([docs/verification.md](verification.md)).

Added 2026-11-29: two milestones beside the main work, neither of them a gate: B1, timing
the checkers on the same inputs, and T1, a proof about nanoda itself. Also from 2026-11-29,
the checking tasks of the Principia formalization's roadmap are tracked on this page
([below](#checking-work-for-the-principia-formalization)), with the states that roadmap
records.

Not decided yet: the exact statement the checker's soundness theorem will prove
(milestone A). The lanes and where trust stops: [docs/approach.md](approach.md).

## Summary

<!-- generated:progress-status:start -->
As of **2026-11-29**.

| What | Count | Breakdown | Detail |
|---|---|---|---|
| Milestones | 23 | 8 done, 1 in progress, 14 not started | [docs/progress.md](progress.md#milestones) |
| Checks of upstream's claims (step results across 3 checkers) | 12 | 3 pending, 8 pass, 1 differs | [docs/verification.md](verification.md) |
| Related projects followed | 9 | 1 build on, 4 compare against, 4 background | [docs/upstream.md](upstream.md) |
| Lean Kernel Arena checkers | 36 | 5 with a proof about the checker, 1 partial verification, 30 differential only | [docs/upstream.md](upstream.md#the-lean-kernel-arena) |
| Checking tasks of the Principia formalization tracked here (states as its roadmap records them at `e17bcd9`) | 23 | 2 done, 21 not started | [docs/progress.md](progress.md#checking-work-for-the-principia-formalization) |

<sub>Generated from `data/milestones.json`, `data/verification.json`, `data/upstream.json`, `data/checking-taken-in.json` by `scripts/render.py`.</sub>
<!-- generated:progress-status:end -->

## Milestones

<!-- generated:progress-milestones:start -->
Milestones, in the order they were set. A date in First met is when the pass condition was first met; Started is when an open milestone was marked started. A pass condition marked as not worded yet is written down before the milestone is marked started; code for it may come earlier.

|  | Milestone | Pass condition | State | First met | Started | Evidence | Notes |
|---|---|---|---|---|---|---|---|
| N1 | The subject fixed | What the Principia Mathematica derivations rely on is measured: axioms used, the highest universe level, quotients | done | 2026-10-15 | - | measured | Measured 2026-10-15: the derivations use no axioms, so the target is ZF rather than ZFC; they reach at most universe level 2; they use no quotients. |
| N2 | Kernel features measured, first pass | Each kernel feature is switched off in an instrumented checker, and what then fails is recorded | done | 2026-10-15 | - | measured | Measured 2026-10-15 with an instrumented nanoda: eta for functions (17 declarations); K-like reduction (only through eq_of_heq); proof irrelevance (only through String); structure eta or unit (2 test theorems); Nat literal arithmetic. |
| M1 | Metamath harness: six verifiers on set.mm | Every verifier in set.mm's own CI accepts set.mm at a pinned commit and rejects a planted bad proof | done | 2026-10-15 | - | measured | All six accepted set.mm at 405ce88 and rejected the planted bad proof. |
| M2 | Axiom audit of the set.mm theorems citing Principia | Every set.mm theorem that cites Principia has its full axiom list read, by two programs that agree | done | 2026-10-15 | - | measured | The 346 theorems use only logic and ZF: no axiom of infinity, no choice. Two programs agree. |
| C1 | con-leche accepts the Principia build | con-leche, the verified Lean checker, accepts every declaration of the Principia Lean build | done | 2026-10-15 | - | measured | All 167,603 declarations accepted, measured 2026-10-15 at the formalization's commit 8dbf6e2 (whose export is byte-identical to that of the subject pin 6b95af9) by that formalization's own release check (its docs/VERIFICATION.md); separate from this project's 2026-11-29 verification run, whose run on the Principia export is still pending. |
| E1 | Upstream survey re-measured | Each related project's last commit and licence read again; the stated claims of con-leche, con-ron, con-agua, metalean and Lean4Lean read again from their own text; the Lean Kernel Arena's checker list counted | done | 2026-11-28 | - | measured | 36 arena checker files, against 26 in October. lean4lean-model, MetaRocq, CakeML and Metamath Zero were read as metadata only: last commit and licence. Metamath Zero's licence was read again on 2026-11-29. Read only: nothing built or run. docs/upstream.md. |
| E2 | Upstream claims verified by build and axiom print | con-leche, con-ron and con-agua each built at a recorded commit, the axioms of each main theorem printed, and each run on the Principia export and on a known-bad input | in progress | - | 2026-11-28 | partially measured: all three built and the axioms of the theorems named in the verification table printed; other main theorems and the Principia export runs not done | Run on 2026-11-29: con-leche at 4d39834, con-ron at 62cd8ab and con-agua at 472e4a8 each built, had the axioms of the theorems named in the verification table printed, and rejected a known-bad input. con-ron's axioms include the fourth one its OVERVIEW documents, so that step is marked differs. Printing the axioms of each remaining main theorem, and the run of each on the Principia export, are still to do. Results go to docs/verification.md. |
| A | The soundness contract chosen | One statement chosen for what the checker's acceptance must prove | not started | - | - | not measured | The options run from never accepting a proof of False, to everything accepted being true in a model, to also proving that the accepted file holds exactly the Principia statements, unchanged. |
| N3 | The slicer | A tool cuts a self-contained export for a chosen set of theorems, by following what each declaration names, and independent checkers accept the result | done | 2026-11-29 | - | measured | Measured 2026-11-29 on the formalization's ✱1 to ✱5 at its commit 6b95af9, four slices, cut from two lists of theorems drawn up by this project: 218 theorems of that part (843 declarations, and 597 with String swapped for Nat), and the 195 of them whose slice does not reach the hypothesis rule (726 and 399). Each was accepted by con-leche and by nanoda (0da9f98). Swapping back reproduces the unswapped slice byte for byte. |
| S1 | Lane S: a first statement matches | Not worded yet | not started | - | - | not measured | - |
| K.1 | Checker coverage: Π types and β-reduction | Not worded yet | not started | - | - | not measured | - |
| K.2 | Checker coverage: proof irrelevance | Not worded yet | not started | - | - | not measured | - |
| K.3 | Checker coverage: structures | Not worded yet | not started | - | - | not measured | - |
| K.4 | Checker coverage: inductive families | Not worded yet | not started | - | - | not measured | - |
| K.5 | Checker coverage: universe levels | Not worded yet | not started | - | - | not measured | - |
| K.6 | Checker coverage: literals | Not worded yet | not started | - | - | not measured | - |
| U | Gate U: the fragment's types and universes built from plain ZF | Not worded yet | not started | - | - | not measured | The plan's riskiest step. The models stated by con-leche, con-agua and metalean assume more than plain ZF: a chain of universes or of inaccessible cardinals (docs/upstream.md). |
| Z | Lane Z: soundness against plain ZF | Not worded yet | not started | - | - | not measured | - |
| S2 | Lane S: ✱1 to ✱5 certified in set.mm | Not worded yet | not started | - | - | not measured | - |
| P1 | Lane P: boundary experiment at ✱13·101 | Not worded yet | not started | - | - | not measured | - |
| B1 | Speed: the checkers timed on the same inputs | Not worded yet | not started | - | - | not measured | Beside the main work, not a gate. The aim is a checker that is both proved and fast. |
| T1 | Long tail: a proof about nanoda itself | Not worded yet | not started | - | - | not measured | nanoda is the Rust checker used here as an independent referee; we know of no proof about nanoda itself. A goal for later, never a gate. |
| PC1 | A re-implementation of checker 0.2.0's definition and theorem checks, proved against con-leche's fragment | A Lean development with no sorry and no axiom declaration re-implements checker 0.2.0's definition and theorem checks so that every definition and theorem it accepts is proved to satisfy con-leche's DefOk or ThmOk against the declarations before it, at every level oracle; and on the first subject and its altered copies it gives the same verdicts as the checker 0.2.0 core it re-implements | done | 2026-11-29 | - | measured | Met 2026-11-29 by proved-core 0.2.0, a re-implementation of checker 0.2.0's definition and theorem checks (not of checker 0.3.2), proved against con-leche's fragment. Inductive-block members and declined declarations are unchecked assumptions. On the first subject: exit 2; 367 of 372 definitions and theorems accepted, 192 of 195 theorems. Its agreement with checker 0.2.0's core was measured, not proved: on the subject all 399 per-declaration lines are identical, reasons included; on 11 altered and control files the output and exit code are identical. The model statement needs an instance of con-leche's IndLib that neither its fragment at 4d39834 nor proved-core supplies. The reader, the report and Lean's compiled code are trusted. proved-core/README.md. |

<sub>Generated from `data/milestones.json` by `scripts/render.py`.</sub>
<!-- generated:progress-milestones:end -->

## Checking work for the Principia formalization

This record is the one milestone board for the checking work of the Principia Mathematica
formalization in Lean. Its tasks are listed below as that formalization's roadmap records
them, grouped by the two milestones they reach there, with the other 14 listed under Other
checking work.

<!-- generated:progress-checking:start -->
The checking work of the Principia Mathematica formalization in Lean, tracked on this record since 2026-11-29: every task of its roadmap's group Checking underneath, and the two milestones that group reaches. The state shown is the one that roadmap records at the commit named here; nothing is upgraded. In the tables, *Covered here by* names this record's milestones that plan the same work, and *Related here* names milestones on a nearby question that are not that task.

Source: [data/roadmap.json](https://github.com/willmcginnis/principia-mathematica-lean/blob/e17bcd9/data/roadmap.json) of [principia-mathematica-lean](https://github.com/willmcginnis/principia-mathematica-lean) at commit `e17bcd9`, group [Checking underneath](https://github.com/willmcginnis/principia-mathematica-lean/blob/e17bcd9/docs/ROADMAP.md#2-checking-underneath), taken in on 2026-11-29. The milestone ids in the last columns are this record's own ([docs/progress.md](progress.md#milestones)).

### Lean's kernel fragment verified

That roadmap's milestone `ms-kernel`. As it states it, the milestone holds when:

> The kernel features this project exercises are listed; a checker with a machine-checked correctness theorem for that fragment (an existing one, or our own restricted checker) re-checks the PM derivations and, if it accepts the three standard axioms, the whole build; and what that theorem covers, and what it does not, is stated.

The tasks that reach it there:

| Task | What | Subgroup there | State there at `e17bcd9` | Covered here by | Related here | Notes |
|---|---|---|---|---|---|---|
| `lk-census` | kernel census | Lean's own kernel | done | - | N1, N2 | - |
| `lk-restricted` | existing verified checker | Lean's own kernel | done | C1 | E2 | C1 records the con-leche part of the same 2026-10-15 result. This record's own run on the Principia export (part of E2) is still to do. |
| `lk-proof` | audit of con-leche's theorem | Lean's own kernel | not started | - | E1, E2 | - |

### The derivations' fragment of Lean grounded in ZF

That roadmap's milestone `ms-fragment-zf`. As it states it, the milestone holds when:

> Our restricted checker for the fragment the derivations use re-checks them; its soundness is proved against plain ZF in Lean and in set.mm, and against PM's ramified theory with and without reducibility (or the attempt without it shows where it fails); so the fragment is consistent relative to ZF. Full Lean4Lean is not required.

That roadmap plans the ramified lane in two forks, with and without reducibility. This record plans three: with reducibility, without it, and without it plus extensionality (lane P, docs/approach.md).

The tasks that reach it there:

| Task | What | Subgroup there | State there at `e17bcd9` | Covered here by | Related here | Notes |
|---|---|---|---|---|---|---|
| `lk-consistency` | fragment consistent in ZF | Lean's own kernel | not started | - | U, Z | - |
| `lk-checker` | our restricted checker | Lean's own kernel | not started | - | K.1, K.2, K.3, K.4, K.5, K.6, PC1 | This record's alpha checker, version 0.3.2, is in checker/; no soundness proof of it exists. PC1 is a re-implementation of checker 0.2.0's definition and theorem checks, proved against con-leche's fragment; its agreement with checker 0.2.0's core was measured on the first subject and on 11 altered and control files, not proved. |
| `lk-zf-lean` | soundness in ZF, in Lean | Lean's own kernel | not started | - | Z, U | - |
| `lk-zf-setmm` | soundness in ZF, in set.mm | Lean's own kernel | not started | - | S1, S2 | - |
| `lk-ram-red` | soundness in PM, with reducibility | Lean's own kernel | not started | - | P1 | - |
| `lk-ram-nored` | soundness in PM, without reducibility | Lean's own kernel | not started | - | P1 | - |

### Other checking work

The tasks of Checking underneath that reach neither milestone above.

| Task | What | Subgroup there | State there at `e17bcd9` | Covered here by | Related here | Notes |
|---|---|---|---|---|---|---|
| `k-ci` | kernels in CI | Independent Lean kernels | not started | - | - | - |
| `mm-verify` | our Metamath verifier | Metamath and Rocq | not started | - | - | - |
| `mm-1` | pm.mm ✱1–✱5 | Metamath and Rocq | not started | - | M1, S2 | The database this task names is made by that formalization's project and is public in its repository at commit 7c9b1fa (metamath/pm.mm, metamath/pm-unfolded.mm, scripts/pm_mm/, docs/PM_MM.md), read 2026-11-29 (California time). Its roadmap still records this task as not started, at e17bcd9 and at 7c9b1fa, so the state column is not changed here. This record's own part: an independent check of the public pm.mm at 7c9b1fa, run 2026-11-29 in California time (2026-11-30 in UTC), in which six verifiers accepted it, each of seven altered copies was rejected by all six, and an unfolded database whose only assumptions, beside the two rules that build formulas, are PM's ✱1·1 to ✱1·6 was accepted by all six; that project's own pm-unfolded.mm has the same statements and was accepted by all six too (metamath-harness/README.md). An earlier run on the file at commit 4aae893, the same outside its comments, gave the same verdicts. |
| `mm-2` | pm.mm ✱9–✱14 | Metamath and Rocq | not started | - | M1 | - |
| `mm-3` | pm.mm from ✱20 | Metamath and Rocq | not started | - | M1 | - |
| `rocq` | Rocq re-check | Metamath and Rocq | not started | - | - | - |
| `sm-1` | set.mm replay ✱1–✱5 | set.mm and ZFC | not started | - | S2 | - |
| `sm-2` | ZFC model of PM's types | set.mm and ZFC | not started | - | - | - |
| `sm-3` | transfer through the model | set.mm and ZFC | not started | - | - | - |
| `lk-l4l` | Lean4Lean run | Lean's own kernel | not started | - | - | - |
| `lk-l4l-count` | instrumented checker | Lean's own kernel | not started | - | N2 | N2 (measured 2026-10-15 with an instrumented nanoda) asked a nearby question; it is not claimed to be this task. |
| `lk-translate` | per-proof Lean → set.mm | Lean's own kernel | not started | - | S1, S2 | - |
| `lz-1` | Lean proves Con(ZFC) | Lean and ZFC: relative consistency | not started | - | - | - |
| `lz-2` | ZFC + inaccessibles proves Con(Lean) | Lean and ZFC: relative consistency | not started | - | - | - |

<sub>Generated from `data/checking-taken-in.json` by `scripts/render.py`.</sub>
<!-- generated:progress-checking:end -->
