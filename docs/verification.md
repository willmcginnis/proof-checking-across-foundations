# Verifying upstream's claims

[&larr; back to the README](../README.md)

The verified checkers on [docs/upstream.md](upstream.md) state what they prove. Reading a
repository is not the same as checking it, so this project built and ran each of the three
checkers this work leans on, and had Lean print the axioms of its main theorems. This runs
their code; it writes none of ours.

Each run builds the repository at a recorded commit in a fresh, throwaway container, and
the run's log is kept. A step moves from *pending* only when that log has been read.

<!-- generated:verification-table:start -->
| Step | Pass condition |
|---|---|
| build | The repository builds at the recorded commit, from a clean container. |
| axioms | Lean prints the axioms of the main theorem. Pass: only propext, Classical.choice and Quot.sound. Any sorryAx is a fail. |
| accept-good | The built checker accepts the Principia Lean export. |
| reject-bad | The built checker rejects a well-formed export that holds an invalid declaration: for con-leche, exit 1 (rejected), not exit 3 (error), which is what a malformed file gives. |

| State | Means |
|---|---|
| pending | not run yet, or run and not yet read |
| pass | run, and the pass condition met |
| differs | run; the result matches upstream's own documentation but not this project's criterion |
| fail | run, and the pass condition not met |

| Checker | Main theorem | Commit | build | axioms | accept-good | reject-bad | Notes |
|---|---|---|---|---|---|---|---|
| [con-leche](https://github.com/leanprover/con-leche) | main_no_False | `4d39834` | pass | pass | pass | pass | Built on 2026-11-29. On 2026-12-21 Lean printed only propext, Classical.choice and Quot.sound for all ten theorems of `ConLeche/MainTheorem.lean`, and for `model_exists` and `solution_model_exists`, the two theorems about the checking function which that file points to. The built checker accepted all 168,558 declarations of the Principia export (formalization release 3.0.0, commit `11fd166`; sha256 of the export `63c1f8c3ba467be038cc473db8ad1fb3e20e3e36a60be1e433968b17bd9d699e`). It rejected (exit 1) a copy of that export in which one theorem was given another theorem's proof, and (exit 1) `tests/e2e/basis_nat_rule_bad.ndjson`, one of con-leche's own fixtures whose expected verdict there is reject. |
| [con-ron](https://github.com/leanprover/con-ron) | main_no_False | `62cd8ab` | pass | differs | pass | pass | Built on 2026-11-29, at the second full attempt. On 2026-12-21 Lean printed, for all ten theorems of `ConRon/MainTheorem.lean`, propext, Classical.choice and Quot.sound, and also `ConRon.Generated.kernel.pins_text.PINS_TEXT._native.decide.ax_1`. That matches § 3 of [its OVERVIEW](https://github.com/leanprover/con-ron/blob/62cd8ab/OVERVIEW.md), which states that the main theorems depend on those three and on `PINS_TEXT._native.decide.ax_1`, "the one Aeneas spends on the definition of the embedded pin text, and on nothing else". It does not meet this project's stricter criterion of those three only, so the step is marked differs. This is not a defect report. Upstream removed that axiom on 2026-12-02 (commit `e64ccbe`); the version without it was not built by us. On 2026-12-21 the built checker accepted all 168,558 declarations of the same Principia export as in the con-leche row, and rejected (exit 1) the same altered copy and con-leche's fixture `tests/e2e/basis_nat_rule_bad.ndjson`. |
| [con-agua](https://github.com/leanprover/con-agua) | the end-to-end theorem in ConAgua/Final/EndToEnd.lean | `472e4a8` | pass | pass | pass | pass | Built on 2026-11-29, when its `make regen-check` also passed: the committed `checker.s` matched what its build regenerates. On 2026-12-21 Lean printed only propext, Classical.choice and Quot.sound for all nine theorems of `ConAgua/Final/EndToEnd.lean` and all four of `ConAgua/Final/Compare.lean`. The built checker accepted the same Principia export as in the con-leche row (it prints a verdict, not a count), and rejected (exit 1) the same altered copy and con-leche's fixture `tests/e2e/basis_nat_rule_bad.ndjson`. |

<sub>Generated from `data/verification.json` by `scripts/render.py`.</sub>
<!-- generated:verification-table:end -->

What a pass on all four steps would and would not show:

- It would show that the published proof builds, that Lean printed only `propext`,
  `Classical.choice` and `Quot.sound` as the axioms of the named theorems (so no
  `sorryAx`), and that the binary behaves as stated on one good input and two bad ones.
- It would not discharge the hypotheses the theorems take. For example, con-leche's
  README states `main_no_False` with a `[SetTheory V]` instance among its arguments; an
  axiom print does not supply one.
- It would not show that the theorem's statement means what its README says; that is read,
  not run. Nor would it remove what each project says it trusts (the "What it trusts"
  column of [docs/upstream.md](upstream.md)).
