# The proved core (alpha)

[&larr; back to the README](../README.md)

**ALPHA: work in progress, published as it stands.** This is version 0.2.0 of a Lean
development: a re-implementation of checker 0.2.0's definition and theorem checks, proved
against con-leche's fragment. Every definition or theorem the logical run accepts has a
derivation in con-leche's proof fragment, relative to the preceding environment; a
rejection or a decline carries no derivation. **It is not about the small checker now in
[`checker/`](../checker/README.md)** (version 0.3.2): it re-implements the checks of
version 0.2.0 (published here in `checker/` at tracker release 0.4.0), which checks
definitions and theorems only, does not check inductive blocks and has no ι-reduction. Its
agreement with the 0.2.0 core was measured on the first subject and on 11 altered and
control files, not proved (*What was measured*, below). Nothing here is a verified
checker, and nothing it prints should be relied on as a proof check.

## What is proved

For any declaration list the trusted reader produces, every definition and theorem this
core marks accepted satisfies con-leche's `DefOk`/`ThmOk` against the declarations before
it. Inductive-block members and declined declarations enter that environment only as
unchecked assumptions of their given types. When every declaration is accepted, so the
file has no inductive blocks, the whole list passes con-leche's `Checks`, and so has a
model in any `V` with `IndLib V`, an instance that neither con-leche's fragment (at the
pinned commit) nor this development supplies.

`DefOk`, `ThmOk`, `Checks`, `IndLib` and the theorem that gives the model
(`Fragment.model_exists`) are con-leche's, in its `whitepaper/Fragment/`, imported unchanged
at commit `4d39834`; what they say is in
[con-leche's own documents](https://github.com/leanprover/con-leche/tree/4d3983423b57b7aa127118e1677517e5b40b959e/whitepaper),
not restated here.

The Lean names:

| Lean name | In words |
|---|---|
| `ProvedCore.accepted_thm_ok`, `ProvedCore.accepted_defn_ok` | a theorem (or definition) the run accepted satisfies the fragment's `ThmOk` (or `DefOk`), with its value stored for a definition, in the environment the declarations before it leave, at every level oracle |
| `ProvedCore.run_checksH` | the declarations the run stands for pass this development's own relation `ChecksH`: the fragment's `Decl.Ok` for every definition and theorem, and for each assumption a fresh name and a type in scope. It holds of every run, one that declines everything included; `accepted_thm_ok` and `accepted_defn_ok` are what tie one accepted declaration to its judgement |
| `ProvedCore.run_accepts`, `ProvedCore.run_checks` | if every declaration the run handled was accepted (so no inductive block, no decline, no reject), the whole input passes the fragment's own `Checks` from the empty environment |
| `ProvedCore.run_model` | ... and its constants have a model in any `V` with `[IndLib V]`, through the fragment's `model_exists` |
| `ProvedCore.run_model_solution` | with assumptions: given `[IndLib V]`, a list of declarations that passes the fragment's `Checks` and justifies every assumption (the fragment's `Justified`), the stored constants have a model in `V`, through the fragment's `solution_model_exists`. This project has built no such list for any file |
| `ProvedCore.Level.le_sound`, `eq_sound` | the small checker's level procedure, copied unchanged into `ProvedCore/LevelDefs.lean`, answers `true` only when the comparison holds at every valuation |

**On the first subject** (the slice of ✱1 to ✱5 described in the
[checker's README](../checker/README.md#what-was-measured)), with this core: exit 2; 367 of
the 372 definitions and theorems accepted, 192 of the 195 theorems; the other 5 declined,
each because it needs ι; the 27 members of the six inductive blocks stored as assumptions;
none rejected. So the statement above holds for those 367, relative to 32 assumptions: the
27 block members and the 5 declined declarations, three of which are theorem statements
with no checked proof (`PM.ofPf`, `PM.Pf.dist`, `PM.Pf.self_ctx`). An accepted theorem
that uses one of them is conditional on it. Measured on the export, none of the 192
accepted theorems reaches any of the five declined declarations, directly or through other
declarations (`ProvedCoreTests/hole-deps.jq`); the measurement starts from those five
only, so it says nothing about which theorems use the 27 block members.

**What is trusted, outside every theorem**: the reader (the vendored small checker's code
that turns the file into declarations, including the projection rewrite, so an accepted
theorem's statement is the rewritten one; on the subject the rewrite touches no
statement); the report (the step from an accepted declaration to a printed ACCEPTED line,
and the exit code); and Lean's compiled code and runtime, since the theorems are about the
logical `run`, not the executable.

**What is not covered**: η, structure η, inductive-block checks (`IndOk`), ι, the reader,
the report, the projection judge of the small checker (`Check.judgeProj`, not ported: here
the declarations before such a projection are checked and the file is declined), and
completeness (nothing says this core accepts everything Lean accepts). The models are
stated for every `V` with `[IndLib V]`, and neither con-leche's fragment at the pinned
commit nor this development supplies an instance, so until one is given those two
theorems say nothing about any particular set theory.

## What was measured

One run on 2026-11-29, by this project, in a throwaway Linux container. The figures are
entered by hand from that run's log, `proved-core-build.log` (not published), with the name
of each check beside it.

- **Build** (`build`, `no-warnings`, `no-sorry`, `no-axiom-declarations`): `lake build`
  succeeded with no Lean source warnings (Lake printed one notice, about the vendored
  copy's missing `lake-manifest.json`); the sources contain no `sorry` and declare no
  axiom.
- **Axioms** (`axioms`): Lean printed the axioms of 22 declarations (the level theorems,
  the functions that carry derivations, the theorems above, and the fragment's
  `model_exists` and `solution_model_exists`); every list is Lean's standard three,
  `propext`, `Classical.choice` and `Quot.sound`.
- **Unit tests** (`unit-tests`): no failures, in the level, term, declaration and
  empty-block groups.
- **The subject** (`ours-subject`): the figures above; it was checked in 152 ms.
- **Ten altered copies and one control** (`mutants-ours`): each of the ten altered copies
  of the subject (the ten of the small checker's version 0.2.0) gives exit 1; the
  control, the subject with one correct extra theorem, gives exit 2 with that theorem
  accepted.
- **Same verdicts as the unproved core** (`compare-subject`, `compare-mutants`): run beside
  the vendored small checker's own core on the same files, all 399 per-declaration lines
  on the subject are identical, reasons included, and the output and exit code are
  identical on all 11 altered and control files.
- **Dependencies** (`hole-deps`, printed as `DEPENDENT-ON-HOLES 0`): 0 of the 192
  accepted theorems reach one of the five declined declarations; the 27 block members are
  not in the starting set. As a positive control, the same closure from `PM.F.imp` reaches
  all 192.

Three differences from the unproved core exist by design, on inputs the subject and the
altered copies do not contain: a projection the rewrite could not build is declined here,
where the small checker judges it; a declined declaration or block member whose type is
not in scope is rejected here, where the small checker stores it unchecked; and a file
with an inductive block that has no members exits 2 here, where the small checker at
version 0.2.0 can exit 0.

## The files

| Files | What they hold |
|---|---|
| `ProvedCore/Basics.lean` | the monad, the judgements at every level oracle, the answer type whose `yes` carries a proof |
| `ProvedCore/Env.lean` | the environment: the fragment's own list with a hash index, and the invariant that they agree |
| `ProvedCore/Term.lean` | the term operations, each returning its equation with the fragment's function |
| `ProvedCore/LevelDefs.lean`, `LevelSound.lean`, `LevelFacts.lean` | the small checker's level procedure, copied, and its soundness |
| `ProvedCore/Reduce.lean` | head reduction β, ζ, δ, each step returning its derivation |
| `ProvedCore/Typing.lean` | inference and definitional equality, each returning the fragment's derivation with each successful answer |
| `ProvedCore/Check.lean` | the definition and theorem checks, `ChecksH`, the run and its theorems |
| `ProvedCore/EndToEnd.lean` | the theorems through the fragment's `model_exists` and `solution_model_exists` |
| `ProvedCore/Report.lean`, `ProvedCoreMain.lean` | the report (the small checker's, copied, with one change to the exit decision) and the command line |
| `ProvedCoreTests/` | unit tests, the axiom print, and `hole-deps.jq`, the dependency measurement |
| `vendor/small-checker-a87db5ac1/` | the small checker at version 0.2.0, the reader and the unproved core it is compared against ([vendor/README.md](vendor/README.md)) |

`ProvedCore/` is adapted from the small checker's `Checker/Core.lean`, `Reduce.lean`,
`Typing.lean`, `Check.lean` and `Level.lean` at version 0.2.0 (work-repository commit
`a87db5a`): the same functions, the same order of steps, the same messages and the same
bounds. Some messages say `step 6`: that is the project's name for the later work that
added inductive-block checks and ι to the small checker, which this core does not have.

## Building and running

The Lean toolchain is the one named in [`lean-toolchain`](lean-toolchain) (install it with
[elan](https://github.com/leanprover/elan)). Then, in this directory:

```sh
lake build                                # fetches con-leche at the commit pinned in lakefile.lean
lake exe proved-core-tests                # the unit tests: exit 0 when every group passes
lake env lean ProvedCoreTests/Axioms.lean # prints the axioms of the 22 declarations
lake exe proved-core check [--list] [--budget N] FILE
lake exe proved-core --version
```

`FILE` is a lean4export 3.1 stream. The exit codes are the small checker's (0 accepted, 1
rejected, 2 declined, 3 malformed input, 4 usage). The subject file, and the script that
ran the checks named above, are not published in this repository.

## Licence

This code is licensed under MIT OR Apache-2.0, at your option, as is all material written
for this project (the repository README's *Licence* section). It imports con-leche's proof
fragment (`whitepaper/Fragment`, library `WhitepaperFragment`) unchanged: `lake build`
fetches con-leche from <https://github.com/leanprover/con-leche> at commit
`4d3983423b57b7aa127118e1677517e5b40b959e`. con-leche is licensed under Apache-2.0; no
con-leche source is copied into this directory. This project is not affiliated with or
endorsed by con-leche's authors or the Lean FRO.
