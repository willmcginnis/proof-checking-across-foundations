# Verifying upstream's claims

[&larr; back to the README](../README.md)

The verified checkers on [docs/upstream.md](upstream.md) state what they prove. Reading a
repository is not the same as checking it, so the plan is to build and run each of the
three checkers this work leans on, and to have Lean print the axioms of its main theorems.
The build column below shows which have been built so far. This runs their code; it writes
none of ours.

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
| [con-leche](https://github.com/leanprover/con-leche) | main_no_False | `4d39834` | pass | pass | pending | pass | Run on 2026-11-29. Lean printed only propext, Classical.choice and Quot.sound for `main_no_False`, `main_json_model`, `main_oleans` and `main_modular`. The built checker accepted its own small prelude export, and rejected (exit 1) `tests/e2e/basis_nat_rule_bad.ndjson`, one of con-leche's own fixtures whose expected verdict there is reject. The run on the Principia export has not been done, so accept-good stays pending. |
| [con-ron](https://github.com/leanprover/con-ron) | main_no_False | `62cd8ab` | pass | differs | pending | pass | Run on 2026-11-29. It built at the second full attempt. For `main_no_False`, `main_json_model`, `main_oleans` and `main_modular`, Lean printed propext, Classical.choice and Quot.sound, and also `ConRon.Generated.kernel.pins_text.PINS_TEXT._native.decide.ax_1`. That matches § 3 of [its OVERVIEW](https://github.com/leanprover/con-ron/blob/62cd8ab/OVERVIEW.md), which states that the main theorems depend on those three and on `PINS_TEXT._native.decide.ax_1`, "the one Aeneas spends on the definition of the embedded pin text, and on nothing else". It does not meet this project's stricter criterion of those three only, so the step is marked differs. This is not a defect report. Upstream removed that axiom on 2026-12-02 (commit `e64ccbe`); the version without it was not built by us. The built checker rejected (exit 1) con-leche's fixture `tests/e2e/basis_nat_rule_bad.ndjson`. The run on the Principia export has not been done. |
| [con-agua](https://github.com/leanprover/con-agua) | the end-to-end theorem in ConAgua/Final/EndToEnd.lean | `472e4a8` | pass | pass | pending | pass | Run on 2026-11-29. Its Lean library built, and its `make regen-check` passed: the committed `checker.s` matched what its build regenerates. Lean printed only propext, Classical.choice and Quot.sound for `ConAgua.Final.checkerFile_no_False`, `checkerFile_model_exists` and `checkerFile_threads_no_False`. The built checker accepted a small prelude export, and rejected (exit 1) con-leche's fixture `tests/e2e/basis_nat_rule_bad.ndjson`. The run on the Principia export has not been done. |

<sub>Generated from `data/verification.json` by `scripts/render.py`.</sub>
<!-- generated:verification-table:end -->

What a pass on all four steps would and would not show:

- It would show that the published proof builds, that Lean printed only `propext`,
  `Classical.choice` and `Quot.sound` as the axioms of the named theorems (so no
  `sorryAx`), and that the binary behaves as stated on one good and one bad input.
- It would not discharge the hypotheses the theorems take. For example, con-leche's
  README states `main_no_False` with a `[SetTheory V]` instance among its arguments; an
  axiom print does not supply one.
- It would not show that the theorem's statement means what its README says; that is read,
  not run. Nor would it remove what each project says it trusts (the "What it trusts"
  column of [docs/upstream.md](upstream.md)).
