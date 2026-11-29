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
| fail | run, and the pass condition not met |

As of **2026-11-29**.

| Checker | Main theorem | Commit | build | axioms | accept-good | reject-bad | Notes |
|---|---|---|---|---|---|---|---|
| [con-leche](https://github.com/leanprover/con-leche) | main_no_False | `4d39834` | pass | pass | pending | pending | Run on 2026-11-29. Lean printed only propext, Classical.choice and Quot.sound for `main_no_False`, `main_json_model`, `main_oleans` and `main_modular`. The built checker accepted its own small prelude export. A malformed file gave exit 3 (error), which is not the rejection reject-bad asks for; the rejection run, on a well-formed export holding an invalid declaration (exit 1), is still to do. The run on the Principia export has not been done either, so both of those steps stay pending. |
| [con-ron](https://github.com/leanprover/con-ron) | main_no_False | - | pending | pending | pending | pending | Its full proof needs Aeneas and Mathlib. Its OVERVIEW states that its main theorems also depend on `PINS_TEXT._native.decide.ax_1`, an axiom Aeneas spends on the embedded pin text, so if that holds, this step's criterion (this project's, not con-ron's) is not met as written; how to judge that axiom is open, and the step stays pending until the run is read. |
| [con-agua](https://github.com/leanprover/con-agua) | the end-to-end theorem in ConAgua/Final/EndToEnd.lean | - | pending | pending | pending | pending | - |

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
