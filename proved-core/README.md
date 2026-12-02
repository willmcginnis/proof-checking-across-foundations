# The proved core (alpha)

[&larr; back to the README](../README.md)

**ALPHA: work in progress, published as it stands.** This is version 0.3.3 of a Lean
development: a re-implementation of the checks of the small checker 0.3.2, proved against
con-leche's fragment. Every definition, theorem or inductive block the logical run accepts
has a derivation in con-leche's proof fragment, relative to the preceding environment; a
rejection or a decline carries no derivation. **It is not the small checker in
[`checker/`](../checker/README.md), and it is not a proof about that checker**: this
project has no soundness proof of checker 0.3.2. This is separate code that follows 0.3.2's checks
step by step; its agreement with 0.3.2 was measured on the comparison sets described under
*What was measured*, not proved. Nothing here is a verified checker, and nothing it prints should be
relied on as a proof check.

**The conditions, which matter as much as the result:**

1. **The model statement assumes a structure that neither con-leche's fragment at the
   pinned commit nor this project supplies.** It holds for every `V`
   with `[IndLib V]`, con-leche's set-theory interface. With no instance, that statement
   says nothing yet about any particular set theory.
2. **The reader and the projection rewrite are trusted**, outside every theorem: the
   theorems are about the declarations the reader produces, not about the file. So are the
   report (the step from an accepted item to a printed ACCEPTED line, and the exit code)
   and Lean's compiled code and runtime.
3. **Agreement with checker 0.3.2 is measured, not proved**, and only on the comparison
   sets described under *What was measured*.
4. **Mutual and nested inductive blocks are declined, not covered**, as are reflexive
   ones. There is no completeness result: the core may reject or decline what Lean accepts.

## What changed since version 0.2.0

Version 0.2.0 (tracker release 0.5.0) re-implemented the definition and theorem checks of
checker 0.2.0 only: every inductive-block member was an unchecked assumption, and every
step that needed ι was declined. On the first subject it accepted 367 of the 372
definitions and theorems and exited 2. Since version 0.3.0:

- inductive blocks are checked (the fragment's `IndOk`) and stored as the fragment's
  `Decl.ind`;
- ι (a recursor applied to a constructor) reduces, by the fragment's rule `Red.iotaStrict`
  or `Red.iotaSlot`;
- the reference is checker 0.3.2: its reader is vendored and its verdicts are the
  comparison ([vendor/README.md](vendor/README.md)); the vendored copy of checker 0.2.0 is
  removed;
- report lines escape a backslash, a line feed and a carriage return inside a name (`\\`,
  `\n`, `\r`), so one verdict is one line.

## What is proved

For any declaration list the trusted reader produces, every definition, theorem and
inductive block this core marks accepted satisfies con-leche's `DefOk`, `ThmOk` or `IndOk`
against the declarations before it, at every level oracle. An accepted block is stored as
the block the fragment generates from the specification read off the file's records, and
the records are proved to agree with the generated constants on the fields `BlockMatches`
names (below), not on every field. When every declaration is accepted, the whole list
passes con-leche's `Checks`, and so has a model in any `V` with `IndLib V`; see condition 1.

`DefOk`, `ThmOk`, `IndOk`, `Checks`, `IndLib`, the ι rules and the theorem that gives the
model (`Fragment.model_exists`) are con-leche's, in its `whitepaper/Fragment/`, imported
unchanged at commit `4d39834`; what they say is in
[con-leche's own documents](https://github.com/leanprover/con-leche/tree/4d3983423b57b7aa127118e1677517e5b40b959e/whitepaper),
not restated here.

The Lean names:

| Lean name | In words |
|---|---|
| `ProvedCore.accepted_thm_ok`, `ProvedCore.accepted_defn_ok` | a theorem (or definition) the run accepted satisfies the fragment's `ThmOk` (or `DefOk`), with its value stored for a definition, in the environment the declarations before it leave, at every level oracle |
| `ProvedCore.accepted_block_ok` | an inductive block the run accepted has a specification read off its records (`specOfE` succeeds), the records agree with the generated constants on the fields `BlockMatches` names, and the specification satisfies the fragment's `IndOk` in the environment the declarations before it leave, at every level oracle |
| `ProvedCore.BlockMatches` | what "agree" means: one type record and one recursor record; the type record's name, level parameters, type and constructor list; each constructor record's level parameters and type; the recursor record's name, level parameters, type, K flag and rules. The type record's `numIndices` is not compared, and the export's `isRec` flag is dropped by the reader |
| `ProvedCore.run_checksH` | the declarations the run stands for pass this development's own relation `ChecksH`: the fragment's check for every definition, theorem and block, and for each assumption (a declined declaration) a fresh name and a type in scope. It holds of every run, one that declines everything included; the three rows above are what tie one accepted item to its judgement |
| `ProvedCore.run_blocks_faithful` | if every declaration the run handled was accepted, every inductive block of the input has a specification read off its records and agrees with the generated block on `BlockMatches`'s fields, so none is dropped |
| `ProvedCore.run_accepts`, `ProvedCore.run_checks` | if every declaration the run handled was accepted (no decline, no reject), the whole input, each block read as the fragment's `Decl.ind` of its specification, passes the fragment's own `Checks` from the empty environment |
| `ProvedCore.run_model` | ... and its constants have a model in any `V` with `[IndLib V]`, through the fragment's `model_exists`, at a level oracle defined in this development by classical logic (`classicalOracle`). No instance of `IndLib` is supplied |
| `ProvedCore.run_model_solution` | with assumptions: given `[IndLib V]`, a list of declarations that passes the fragment's `Checks` and justifies every assumption (the fragment's `Justified`), the stored constants have a model in `V`, through the fragment's `solution_model_exists`. This project has built no such list for any file |
| `ProvedCore.derRed_iotaSlot`, `ProvedCore.derRed_iotaStrict` | from the premises the caller has checked, a recursor applied to its arguments, with the major premise reducing to a constructor application, reduces by the fragment's rule to the stored rule's right-hand side instantiated at the recursor's universe levels and applied to the parameters, motives, minor premises and the constructor's fields |
| `ProvedCore.okC_sound` | given a valid memo, the memoised scope check's "yes" means the term is in scope, and the memo it returns is valid |
| `ProvedCore.Level.le_sound`, `eq_sound`, and `ProvedCore.LevelFacts.leD_sound` and its siblings | the small checker's level procedure, copied into `ProvedCore/LevelDefs.lean`, answers `true` only when the comparison holds at every valuation; a positive answer of the capped forms checker 0.3.2 uses implies the uncapped procedure's `true`; a pair above the cap returns `none` ("unknown"); list equality returns `some false` for a known mismatch; the Boolean forms map `none` to `false`; none of these carries anything |

**What is trusted, outside every theorem**: the reader (the vendored small checker's code
that turns the file into declarations, including the projection rewrite, so what the core
checks is the rewritten declaration); the projection judge (plain code that can only
reject or decline); the report and the escape of names; and Lean's compiled code and
runtime, since the theorems are about the logical `run`, not the executable. One place
adds to the compiled code for speed only: the scope check's memory compares terms by
pointer first, whose meaning in the logic is the structural comparison.

**What is not covered**: mutual blocks (the fragment has no rule for them), nested blocks,
reflexive fields with a telescope and the fragment's other ι rules (in the fragment, not
used here), η and structure η, the reader, the report, and completeness. Not every record
field is compared (see `BlockMatches` above): an altered copy of the subject whose type
record declares 0 indices and `isRec` false is accepted by this core and by checker 0.3.2.

## What was measured

The milestone was first met by a run on 2026-11-30. The figures below are from a later
run, on 2026-12-02, of the copy published here (whose comment lines differ from the work
copy), by this project, in a throwaway Linux container; that run and the 2026-11-30 run
gave the same verdicts and counts. They are entered by hand from that run's log (not published), with
the name of each check beside it. All 27 checks of the run passed.

- **Build** (`build`, `no-warnings`, `no-sorry`, `no-axiom-declarations`,
  `no-unsafe-escapes`): `lake build` succeeded with no Lean source warnings (Lake printed
  one warning of its own, about the vendored copy's missing `lake-manifest.json`); the 21 source files
  contain no `sorry`, declare no axiom, and use none of `native_decide`,
  `implemented_by`, `extern`, `unsafe`, `partial`, `opaque` or `admit` outside comments.
  That scan is a text test and has limits; the axiom print below is what shows the axioms
  a theorem uses.
- **Axioms** (`axioms`): Lean printed the axioms of 120 declarations, checked against a
  separately kept list of 120 required names (the theorems above among them, and the
  fragment's `model_exists` and `solution_model_exists`); every list is within Lean's
  standard three, `propext`, `Classical.choice` and `Quot.sound`.
- **Unit tests** (`unit-tests`): no failures.
- **The subject** (`ours-subject`): the first subject (the slice of ✱1 to ✱5 described in
  the [checker's README](../checker/README.md#what-was-measured), 399 declarations): exit
  0; 399 of 399 accepted (195 theorems, 177 definitions, the 27 members of six inductive
  blocks); none assumed, declined or rejected. It was checked in 122 ms.
- **22 altered copies** (`mutants-ours`): of the 22 copies of the subject that checker
  0.3.2's own tool makes, the 19 that must be rejected give exit 1, and the 3 that must be
  accepted give exit 0 (one with an extra correct theorem, one with an extra correct
  block, and the copy with the two uncompared record fields altered).
- **Same verdicts as checker 0.3.2** (`compare-subject`, `compare-subject-budgets`,
  `compare-mutants`): run beside the vendored checker 0.3.2 on the same files, the whole
  output on the subject is identical (401 lines); output and exit code are identical on
  the subject at each of 7 small work budgets and on all 22 altered copies.
- **con-leche's test corpus** (`corpus-rows`, `compare-corpus`): on the 329 rows that
  checker 0.3.2's own test script runs, with every per-declaration line compared: 320
  identical; 1 identical once this core's escape of a line break inside a name is undone;
  8 where this core rejects (exit 1) and checker 0.3.2 declines (exit 2); none that differ
  otherwise.
- **Never accepted more on these files** (`no-accept-more`): over all of the above, 0 files where this
  core exits 0 and checker 0.3.2 does not, and 0 ACCEPTED lines of this core that checker
  0.3.2's output for the same file lacks.

The 8 stricter rows have one cause. When a declaration is declined, both programs store it
as an assumption of its declared type; checker 0.3.2 does so unchecked, and this core must
first show the type is in scope, because the fragment's statement with assumptions
requires it. In seven rows (`tower_thm`, `tower_struct`, `tower_proj`, `tower_prelude`,
`tower_usedlater`, `tower_beqpair`, `tower_recfield`) the declined declaration's type
names `Nat` and `Nat.zero`, which only con-leche's built-in prelude supplies; in
`block_no_type` a constructor's type names a type no record declares. This core rejects
those files.

Which ι rule fires on the subject's recursors was not traced. Reviews of this version read
the code and found no route from an accepted item to a missing judgement; they are not
proofs, and what is proved is what Lean checked, stated above.

## The files

| Files | What they hold |
|---|---|
| `ProvedCore/Basics.lean` | the monad, the judgements at every level oracle, the answer type whose `yes` carries a proof |
| `ProvedCore/Env.lean` | the environment: the fragment's own list with a hash index, and the invariant that they agree; installing an accepted block; the scope check |
| `ProvedCore/Term.lean`, `Lists.lean` | the term operations, each returning its equation with the fragment's function; list helpers |
| `ProvedCore/LevelDefs.lean`, `LevelSound.lean`, `LevelFacts.lean` | the small checker's level procedure, copied, its soundness, and the capped forms |
| `ProvedCore/Reduce.lean`, `Typing.lean` | head reduction (β, ζ, δ, ι), inference and definitional equality, each returning the fragment's derivation with each successful answer |
| `ProvedCore/Iota.lean` | ι: the premises of the two rules used, and the rules applied |
| `ProvedCore/InductSpec.lean`, `Induct.lean` | reading a block's specification off its records, comparing the records with the generated constants, and the block check that returns `IndOk` |
| `ProvedCore/Check.lean` | the definition and theorem checks, `ChecksH`, the run and its theorems |
| `ProvedCore/EndToEnd.lean` | the theorems through the fragment's `model_exists` and `solution_model_exists` |
| `ProvedCore/Proj.lean`, `Report.lean`, `ProvedCoreMain.lean` | the projection judge, the report (the small checker's, copied, plus the escape) and the command line |
| `ProvedCoreTests/` | unit tests, the axiom print with the list of names it must cover, and `hole-deps.jq`, a dependency measurement |
| `vendor/small-checker-65a990d/` | the small checker at version 0.3.2: the reader, and the unproved core this one is compared against ([vendor/README.md](vendor/README.md)) |

`ProvedCore/` is adapted from the small checker's `Checker/Core.lean`, `Reduce.lean`,
`Typing.lean`, `Check.lean`, `Induct.lean` and `Level.lean`, and follows checker 0.3.2's
checking procedures, messages and bounds. It differs where the proof needs it: before
storing a declined declaration as an assumption it also checks that its type is in scope,
which is the cause of the 8 stricter corpus rows above. Comments that give line numbers of
`checker/Checker/` files refer to the small checker at this project's work-repository
commit `65a990d` (version 0.3.2); the copy published here differs from it in comment lines,
so those numbers can be off by a few lines.

## Building and running

The Lean toolchain is the one named in [`lean-toolchain`](lean-toolchain) (install it with
[elan](https://github.com/leanprover/elan)). Then, in this directory:

```sh
lake build                                # fetches con-leche at the commit pinned in lakefile.lean
lake exe proved-core-tests                # the unit tests: exit 0 when every group passes
lake env lean ProvedCoreTests/Axioms.lean # prints the axioms of 120 declarations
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
