# The proved core (alpha)

[&larr; back to the README](../README.md)

**ALPHA: work in progress, published as it stands.** This is version 0.4.1 of a Lean
development: a re-implementation of the checks of the small checker 0.3.2, proved against
con-leche's fragment: precisely, against a pinned, unchanged copy of con-leche's
`whitepaper/Fragment` at its commit `4d39834`, kept in
[`vendor/`](vendor/con-leche-fragment-4d39834/README.md). Upstream gives that fragment no
stability guarantee; con-leche's authors do not maintain the copy and have not
endorsed this project's use of it. Every definition, theorem or inductive block the logical run accepts
has a derivation in con-leche's proof fragment, relative to the preceding environment; a
rejection or a decline carries no derivation. **It is not the small checker in
[`checker/`](../checker/README.md), and it is not a proof about that checker**: this
project has no soundness proof of checker 0.3.2. This is separate code that follows 0.3.2's checks
step by step; its agreement with 0.3.2 was measured on the comparison sets described under
*What was measured*, not proved. Nothing here is a verified checker, and nothing it prints should be
relied on as a proof check.

**The conditions, which matter as much as the result:**

1. **The model statement is conditional, and its assumption is not removed.** It holds
   for every `V` with an instance of con-leche's `IndLib`. Version 0.4.0 replaces that
   assumption by an instance of con-leche's `UnivLib`, a chain of universes (`UnivLib` and
   `IndLib` each give the other), or by a hypothesis that suffices for it (an instance of
   its set-theory class `ConLeche.SetTheory` on the same `V`; or, for Mathlib's `ZFSet`, ω
   strongly inaccessible cardinals). Whether those are strictly stronger is not shown. Neither con-leche's fragment at the pinned commit nor
   this project shows any of them to hold, and a written argument, not machine-checked,
   says that Lean 4 cannot prove any of them, assuming Lean 4 is consistent and a bounded
   consistency comparison holds for it
   ([both below](#why-the-assumption-is-not-removed)). None of this is a result about plain
   ZF. And a model existing does not by itself give a derivation of the formula an
   accepted `PM.Thm φ` is about: that step is not proved here.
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

Version 0.4.0 changes none of the checks. It adds `ProvedCore/IndModel/` and the package
`bridge-mathlib/`: the model statement restated under other hypotheses (next section).

Version 0.4.1 changes two version strings, the dependency line of `lakefile.lean` and a
comment in the Mathlib package's lakefile; no Lean statement and no check changes. It
changes where con-leche's fragment comes from. Until 0.4.0, `lake build` fetched con-leche
at commit `4d39834` from GitHub; from 0.4.1 the part `proved-core` uses (74 files) is
copied unchanged from that commit into
[`vendor/con-leche-fragment-4d39834/`](vendor/con-leche-fragment-4d39834/README.md) and
built from there. The reason is the answer con-leche's maintainer gave when asked whether
the fragment is meant to stay usable as a library
([leanprover/con-leche#29](https://github.com/leanprover/con-leche/issues/29)): "The
fragment lean has no stability guarantee, it serves only to check the prose in the white
paper. If you want to build on top of it, I suggest you copy it and use it as you see fit."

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
| `ProvedCore.IndModel.indLibOfUnivLib`, `indLibOfUnivLib_toUnivLib` | an instance of the fragment's `IndLib V` built from any instance of its `UnivLib V`, using only the `UnivLib` interface; its underlying `UnivLib` is the given one, by `rfl` |
| `ProvedCore.IndModel.univLibOfSetTheory` | an instance of the fragment's `UnivLib V` built from any instance of con-leche's `ConLeche.SetTheory V`, with the universes con-leche's tower `tg` and the membership con-leche's |
| `ProvedCore.IndModel.run_model_of_univLib`, `run_model_of_setTheory` | `run_model` with `[IndLib V]` replaced by `[UnivLib V]`, or by `[ConLeche.SetTheory V]`; the conclusion is `run_model`'s. Conditional: no instance of either is supplied |
| `ProvedCore.IndModel.univ_not_mem_self`, `univ_injective` | in any instance of the fragment's `SetLib`, no universe is a member of itself and the universes are pairwise distinct |
| `ProvedCore.IndModel.run_model_of_omegaInaccessibles` (package `bridge-mathlib/`) | `run_model_of_setTheory` at Mathlib's `ZFSet`, with the set-theory instance that con-leche's bridge package builds from the hypothesis `ConLecheBridge.OmegaInaccessibles` (a strictly increasing sequence of inaccessible cardinals indexed by the natural numbers). Conditional on that hypothesis |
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

## Why the assumption is not removed

Version 0.4.0 replaces the model statement's assumption; it does not remove it. A written
argument says it cannot be removed as con-leche's interface states it. **That argument is
prose: it was reviewed, and no machine checked it.** In outline:

- The fragment's `UnivLib` asks for an infinite chain of universes, each a member of the
  next and each, from `univ 1` on, closed under pairing, union, power set and images. From one instance,
  Lean could prove, for every k at once, that ZFC with k inaccessible cardinals is
  consistent.
- **Premise 1:** Lean 4 is consistent. **Premise 2:** for each bound c on universe levels
  there is a finite k such that T, ZFC with k inaccessible cardinals, proves the
  consistency of Lean restricted to levels 0 to c, and Peano arithmetic proves that if T
  is consistent then so is Lean restricted to levels 0 to c. Mario
  Carneiro's *The Type Theory of Lean* (2019) establishes this for the Lean 3-era theory it
  treats. Lean 4's kernel has features that work does not cover, so for Lean 4 this is
  assumed here, not cited.
- Under both premises, by Gödel's second incompleteness theorem, no Lean proof without
  `sorry` or a new axiom shows `UnivLib V`, `IndLib V` or `ConLeche.SetTheory V` inhabited
  for any `V`, or proves `ConLecheBridge.OmegaInaccessibles`.

Its limits:

- It concerns the infinite chain only. It gives no obstruction to a chain of fixed finite
  length, and at the level valuations listed by its level census the first subject's sorts are
  at levels 0 to 2 (the bounded model below uses the stages `univ 0` to `univ 3`). con-leche's README says of
  such chains: "For every concrete `k` we can prove their existence in lean without
  further assumptions, just not for all `k`." Bounded versions of the fragment's three
  classes, with instances for the bounds 3 and 4, are in
  [`bounded-chain/`](../bounded-chain/README.md). Over them,
  [`bounded-fragment/`](../bounded-fragment/README.md) proves a model of the first subject
  in `ZFSet.{3}`, given its acceptance by this proved core, at listed level valuations;
  this directory's own model statement is unchanged and still assumes an instance of
  con-leche's unbounded classes.
- ω inaccessible cardinals are sufficient for the Mathlib form. That they are necessary is
  not shown.
- Whether Lean can refute these hypotheses is argued only for one statement (that some
  `V` in the lowest universe carries a `UnivLib` instance), under further large-cardinal
  assumptions and Lean's soundness in Carneiro's model (established for the Lean 3-era
  theory, assumed for Lean 4), and not for `ConLeche.SetTheory` or `OmegaInaccessibles`.

Two pieces of the argument are machine-checked: `univ_not_mem_self` and `univ_injective`.

**Which laws each field reaches.** `ProvedCoreTests/IndModelAudit.lean` walks the term of
each of the 54 fields of the composed instance `@indLibOfUnivLib V (univLibOfSetTheory V)`
(28 of `SetLib`, 18 of `UnivLib`, 8 of `IndLib`) and prints which laws of
`ConLeche.SetTheory` and which Lean axioms it reaches. Reaching is an upper bound: it does
not show that a field needs a law. On the published copy: 6 fields reach no law; 41 reach
the universe chain; 41 reach regularity, 34 of them only through con-leche's empty set; 4
reach infinity, through the chain; 41 reach `Classical.choice`, whose necessity was not
tested. The 8 `IndLib` fields are written against the `UnivLib` interface alone.

## What was measured

The figures below are from a run of the copy published here, version 0.4.1 (whose
comment lines differ from the work copy), by this project, in a throwaway Linux
container with con-leche's fragment built from the vendored copy. The verdicts and counts
on the subject, the altered copies and the corpus are the same as in the runs of versions
0.3.3 and 0.4.0. They are entered by hand from that run's log (not published), with the
name of each check beside it. All 37 checks of the run passed (the 29 of the run for
version 0.4.0, and 8 added to the script since: four about the vendored copy, and four
tests of the script's own scans and gates).

- **The vendored copy** (`vendored-fragment`, `fragment-from-vendor`): before the build,
  `sha256sum -c --strict SHA256SUMS` passed for all 74 files, no file was missing or
  added, and `SHA256SUMS` itself had the digest the script pins; after it, Lake's manifest
  named con-leche as a local path package at `vendor/con-leche-fragment-4d39834`. A
  control showed the check failing on a one-byte change, an added file, a removed file,
  and a changed file with its `SHA256SUMS` row updated to match.

- **Build** (`build`, `no-warnings`, `no-sorry`, `no-axiom-declarations`,
  `no-unsafe-escapes`): `lake build` succeeded with no Lean source warnings (Lake printed
  one warning of its own, about the vendored small checker's missing `lake-manifest.json`); the 26 source files
  contain no `sorry`, declare no axiom, and use none of `native_decide`,
  `implemented_by`, `extern`, `unsafe`, `partial`, `opaque` or `admit` outside comments.
  That scan is a text test and has limits; the axiom print below is what shows the axioms
  a theorem uses.
- **Axioms** (`axioms`): Lean printed the axioms of 127 declarations, checked against a
  separately kept list of 127 required names (the theorems of `ProvedCore/` above among
  them, the seven new ones of `ProvedCore/IndModel/` included, and the fragment's
  `model_exists` and `solution_model_exists`; the Mathlib package's theorem is printed in
  its own run, below); every list is within Lean's standard three, `propext`,
  `Classical.choice` and `Quot.sound`.
- **Laws reached** (`indmodel-audit`): the audit described above ran with its controls
  passing and printed all 54 fields.
- **The Mathlib package** (a separate run of `bridge-mathlib/`, also on the published
  copy; all 14 of its checks passed): `lake build` succeeded (`build`) with Mathlib built
  from source at the commit its lakefile pins, 720 modules (`mathlib-from-source`); Lean
  printed `propext`, `Classical.choice` and `Quot.sound` for
  `run_model_of_omegaInaccessibles` (`axioms-printed`); `Checks.lean` found its statement
  and proof term as written here (`statement-verbatim`, `proof-term`, each with a control
  that must fail) and no global instance of `ConLeche.SetTheory`, `SetLib`, `UnivLib` or
  `IndLib` on `ZFSet.{0}` (`no-global-instance`).
- **Unit tests** (`unit-tests`): no failures.
- **The subject** (`ours-subject`): the first subject (the slice of ✱1 to ✱5 described in
  the [checker's README](../checker/README.md#what-was-measured), 399 declarations): exit
  0; 399 of 399 accepted (195 theorems, 177 definitions, the 27 members of six inductive
  blocks); none assumed, declined or rejected. It was checked in 107 ms.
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
`tower_usedlater`, `tower_beqpair`, `tower_recfield`) the type of the declined
theorem (`tower_thm`, `tower_beqpair`) or of a constructor of the declined block (the other
five) names `Nat` and `Nat.zero`, which only con-leche's built-in prelude supplies; in
`block_no_type` a constructor's type names a type no record declares. This core rejects
those files.

Which ι rule fires on the subject's recursors was not traced. Reviews of version 0.3.3,
whose checks 0.4.0 keeps unchanged, read the code and found no route from an accepted item
to a missing judgement; they are not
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
| `ProvedCore/IndModel/TupleTag.lean`, `FromConLeche.lean`, `EndToEnd.lean` | `IndLib` from `UnivLib`; `UnivLib` from con-leche's `ConLeche.SetTheory`; `run_model` restated under each |
| `bridge-mathlib/` | a separate Lake package: `run_model` restated for Mathlib's `ZFSet` under ω inaccessible cardinals (`BridgeMathlib.lean`), and checks of that statement (`Checks.lean`). The proved core itself does not depend on Mathlib |
| `ProvedCore/Proj.lean`, `Report.lean`, `ProvedCoreMain.lean` | the projection judge, the report (the small checker's, copied, plus the escape) and the command line |
| `ProvedCoreTests/` | unit tests, the axiom print with the list of names it must cover, `IndModelAudit.lean` (which laws each field of the instances reaches), and `hole-deps.jq`, a dependency measurement |
| `vendor/small-checker-65a990d/` | the small checker at version 0.3.2: the reader, and the unproved core this one is compared against ([vendor/README.md](vendor/README.md)) |
| `vendor/con-leche-fragment-4d39834/` | con-leche's files, unchanged: the modules of its proof fragment and of `ConLeche.SetTheory` that this package and the vendored small checker import, at con-leche's commit `4d39834`, with its `LICENSE` ([its README](vendor/con-leche-fragment-4d39834/README.md)) |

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
lake build                                # builds con-leche's fragment from the copy in vendor/; nothing of con-leche is fetched
lake exe proved-core-tests                # the unit tests: exit 0 when every group passes
lake env lean ProvedCoreTests/Axioms.lean # prints the axioms of 127 declarations
lake env lean ProvedCoreTests/IndModelAudit.lean # prints which laws each field reaches
lake exe proved-core check [--list] [--budget N] FILE
lake exe proved-core --version
```

The Mathlib package is built on its own, in `bridge-mathlib/`: `lake build`, then
`lake env lean Checks.lean`. It fetches Mathlib and con-leche's bridge package at the
commits its `lakefile.lean` pins; with `MATHLIB_NO_CACHE_ON_UPDATE=1` set, Mathlib is
built from source (720 Mathlib modules in our run).

`FILE` is a lean4export 3.1 stream. The exit codes are the small checker's (0 accepted, 1
rejected, 2 declined, 3 malformed input, 4 usage). The subject file, and the script that
ran the checks named above, are not published in this repository.

## Licence

This code is licensed under MIT OR Apache-2.0, at your option, as is all material written
for this project (the repository README's *Licence* section). It imports con-leche's proof
fragment (`whitepaper/Fragment`, library `WhitepaperFragment`) unchanged. The files under
`vendor/con-leche-fragment-4d39834/`, except its `README.md` and `SHA256SUMS`, are
con-leche's own, copied from <https://github.com/leanprover/con-leche> at commit
`4d3983423b57b7aa127118e1677517e5b40b959e` without change; they are licensed under
Apache-2.0 only (con-leche's `LICENSE` is beside them), not under the MIT option.
`ProvedCore/IndModel/FromConLeche.lean` imports con-leche's `ConLeche.SetTheory`, from
that copy; the pair in `ProvedCore/IndModel/TupleTag.lean`
follows con-leche's `kpair` (`ConLeche/SetTheory/Derive/Pair.lean`), written anew against
the fragment's interface.
`bridge-mathlib/` does not use the vendored copy: it imports con-leche's bridge package
(`bridge/lean4lean-model`, at the same commit, with the fragment that commit holds) and
[Mathlib](https://github.com/leanprover-community/mathlib4) (Apache-2.0), both fetched by
Lake when that package is built. This project is not affiliated with or
endorsed by con-leche's authors or the Lean FRO.
