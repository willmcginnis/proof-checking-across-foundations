# The proved core (alpha)

[&larr; back to the README](../README.md)

**ALPHA: work in progress, published as it stands.** This is version 0.7.6 of a Lean
development: a re-implementation of the checks of the small checker 0.6.0, proved against
con-leche's fragment: precisely, against a pinned, unchanged copy of con-leche's
`whitepaper/Fragment` at its commit `4d39834`, kept in
[`vendor/`](vendor/con-leche-fragment-4d39834/README.md). Upstream gives that fragment no
stability guarantee; con-leche's authors do not maintain the copy and have not
endorsed this project's use of it. Every definition, theorem or inductive block the logical run accepts
has a derivation in con-leche's proof fragment, relative to the preceding environment; a
rejection or a decline carries no derivation. **It is not the small checker in
[`checker/`](../checker/README.md), and it is not a proof about that checker**: this
project has no soundness proof of checker 0.6.0. This is separate code that follows that checker's checks
step by step; its agreement with it was measured on the comparison sets described under
*What was measured*, not proved. Nothing here is a verified checker, and nothing it prints should be
relied on as a proof check.

**Since version 0.7.1 there is a command `verify`, and a theorem about every file it says yes to**
([below](#the-command-verify)). Unlike the model statement in condition 1, that theorem assumes no universe structure.
The core and the command `check` are those of version 0.7.0, unchanged.

**The conditions, which matter as much as the result:**

1. **The model statement for `check` is conditional, and its assumption is not removed.** It holds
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
   For three named files (195 of the
   218 theorems of ✱1 to ✱5 on this project's list, with `String` swapped for `Nat` and with `String` kept, and 27 of ✱9's 28
   propositions, ✱9·31 absent in every form, with the swap)
   a model with no such assumption is proved in
   [`bounded-fragment/`](../bounded-fragment/README.md), given that this core, compiled,
   accepts the file (established by running it, outside Lean), and with constants that have
   level parameters covered only at listed level values. By itself that model does not exclude a false equation such as `0 = 1` in the file
   ([why](../docs/progress.md#what-the-older-theorems-leave-open)); the theorem about `verify` does.
   [`kernel-acceptance/`](../kernel-acceptance/README.md) proves the same without assuming that
   acceptance; the limit on level values stays. It does not prove that this core accepts the files. It
   also has such theorems for a fourth file, all 28 propositions of ✱9 (✱9·31 only under the definitions as printed), which this core does **not** accept
   ([below](#what-was-measured)).
2. **The reader and the projection rewrite are trusted**, outside every theorem: the
   theorems are about the declarations the reader produces, not about the file. The reader
   also decides what a number literal means ([below](#number-literals)). So is Lean's compiled code and runtime, and for `check` also the
   report (the step from an accepted item to a printed ACCEPTED line, and the exit code). What is proved about the exit code of
   `verify` is [below](#the-command-verify).
3. **Agreement with checker 0.6.0 is measured, not proved**, and only on the comparison
   sets described under *What was measured*.
4. **Mutual and nested inductive blocks are declined, not covered.** There is no
   completeness result: the core may reject or decline what Lean accepts. The cases we know
   of are in the [checker's README](../checker/README.md#valid-files-that-are-refused).

## The command `verify`

`proved-core verify FILE` checks a file as `check` does and then looks at its universe levels. Starting from every constant at level values 0,
it follows every constant that a statement, value, proof or recursor rule uses, at the level values it is used at. If the proved core accepts every
declaration and `verify` finds every sort met to be below 3, the answer is yes at the bound 3; if not, but below 4, yes at the bound 4; otherwise no. It is a no when the core runs
out of its work budget. The search through the levels has a largest number of steps too: if it stops there, its list can lack something the check needs, and then the answer is no.

What a yes means is proved in Lean, for every file. In short:

> If `proved-core verify` says yes to a file, its proofs follow con-leche's rules for Lean, its declarations have a
> model in Mathlib's set theory at a limited range of level values, and none of its theorems states `∀ p : Prop, p`, an
> inductive type of the file that has no constructor, or one of certain false equations, such as
> `Nat.zero = Nat.succ Nat.zero` with Lean's own `Nat` and `Eq`. Lean proves this of the checking function; that the
> compiled program computes it, and that the file is read right, is trusted. This short form leaves out which level values and which equations are meant, what is said of
> proofs that are not in the file, and what the model rests on.

The full statement, and what a yes does not say, is on the
[progress page](../docs/progress.md#one-theorem-for-every-file); the theorem (`verify_yes`) and its clauses are in
[`bounded-fragment/`](../bounded-fragment/README.md#every-file). Five more theorems, in `ProvedCoreTests/EveryFileCommand.lean`, tie the command to it: the
command's definition is the reader followed by the function the theorem is about, and, for a file that was read and whose header was taken, its exit code is 0 exactly when that function says yes. With a header that is not taken it is
never 0. Of the exit code of a file that could not be read nothing is proved.
All of this is about the Lean definitions; the compiled program and the reader are trusted.

The answer names the bound, the number of theorems, the last declaration read, the file's types without constructors and the types with the
shape of Lean's `Eq` (found by shape, not by name). `--list` prints every theorem's name. The export format has no end mark, so a file cut off at the
end of a line reads as a complete shorter one: compare these with what was exported. `verify` refuses an empty file and one without a header, and declines
one whose header does not state format version 3.1.0 in its place. A file with an axiom or an opaque constant is declined, as by `check`.

A no says nothing about the file.

**On some small files `verify` can take very long.** The part that looks at the universe levels walks every term and every level as a tree, without a budget: `--budget` does not
limit it, and one step of its search through the levels can be such a walk. So a small file whose terms or levels are heavily shared can keep it busy for a very long time. That
can delay an answer; it cannot make a wrong yes.

## What changed from version 0.4.1 to version 0.7.0

Version 0.4.1 was the last one published before 0.7.0. Four parts of Lean were added:

- **K-like reduction.** A recursor with the K flag (that of `Eq`, for example) reduces when
  its argument's type is the constructor's, by the fragment's rule `Red.iotaK`.
- **Binder annotations in recursors.** Lean removes `outParam`, `semiOutParam`, `optParam`
  and `autoParam` from binder types when it writes a recursor. The generated recursor is now
  compared after the same removal, and each annotation removed must be stored as the
  identity function.
- **Function-valued recursive fields** (reflexive fields), such as a field of type
  `Nat → T` in the type `T`. The fragment's condition `IndOk` already covered them.
- **Number literals**, read as terms ([below](#number-literals)).

K-like reduction and reflexive fields need no theorem of their own: they are steps of the core
that return derivations by con-leche's rules, so the existing theorems now cover files that
use them.

**`BlockMatches` changed its meaning.** The published theorems `run_accepts`, `run_model` and
`run_blocks_faithful` name this predicate. Their text did not change; what they say did:

- *Before*: the file's records for an inductive block equal the block the fragment
  generates, on the fields `BlockMatches` names.
- *Now*: the same, except that the recursor's type and the right-hand sides of its rules are
  compared after Lean's binder annotations are removed from the generated ones, at the places
  where Lean's kernel removes them. In a file accepted in full there is one exception: the
  binders inside the induction hypothesis of a function-valued recursive field, where Lean
  removes them and this core does not. (Taken alone, the comparison also differs from Lean
  where an annotation carries no level argument or several: Lean ignores their number, this core
  asks for exactly one. In a file accepted in full that cannot happen.)
- For a block from which nothing is removed the two are the same (`BlockMatches_iff_exact`,
  proved; the old definition is kept as `BlockMatchesExact`).
- What is stored, and what a model is a model of, is the generated block. That each removed
  annotation is stored as the identity is a separate theorem (`run_blocks_annotations`).
  That the file's own recursor type equals the stored one, up to unfolding the identity, is
  argued, not proved.

**A new reason to decline.** Lean's kernel removes the four annotations by name, and in more
places than a comparison of the block's text can see. A file that declares one of the four
names as anything but the plain identity function is therefore never accepted. Before this
rule, official Lean 4.36.0 refused test files that version 0.6.3 of this core (not published),
checker 0.5.3, con-leche at `4d39834` and nanoda at `0da9f98` accepted. Lean's maintainers do
not treat this as a defect of the kernel, which assumes the official prelude
([lean4 issue 15704](https://github.com/leanprover/lean4/issues/15704)). We found no false statement accepted
this way: the model theorem covers what this core stores.

**The report.** Control characters and direction marks in names are now printed as escapes.
When a projection cannot be rewritten, the declarations before it are checked first and a
rejection among them is reported.

### Number literals

A literal up to 256 is read as `Nat.succ` applied that many times to `Nat.zero`; a larger one
as `Nat.add (Nat.mul 257 q) r`.

- *Proved*: this term denotes the number, when the four names mean zero, successor, addition
  and multiplication (`natDenote_natLitTerm`).
- *Not proved*: that the file's constants of those names mean that. Without a guard, a crafted
  file with `Nat.add := fun x y => x` made `(1000 : Nat) = 0` provable by the core.
- *The guard*: a file with any number literal is accepted only if its `Nat`, and each of 16
  listed `Nat` operations that it declares, have, once read, the same text as Lean 4.34.1's own
  definitions, with everything they use. The texts are compared once the projection rewrite
  has succeeded (a file on which it fails is never accepted), and a file that differs is
  declined whole. The text
  leaves out binder names and kinds and has literals and projections already rewritten, so
  two different files can have the same text.
- *What it costs*: seven of the 16 (`Nat.gcd`, `Nat.land`, `Nat.lor`, `Nat.xor`,
  `Nat.shiftLeft`, `Nat.shiftRight`, `Nat.log2`) have no recorded text, so a file with a
  literal that declares one is never accepted. The text can also change with the order of the
  file's declarations, and with the Lean version. Separately, a literal above 256 is declined
  unless `Nat.add` and `Nat.mul` are declared before the declaration it is in. A decline is never a wrong answer, but the
  supported part is narrow.
- *What it does not check*: the recorded texts were made from two of this project's own
  exports: the `String`-kept file, and the slice of all 28 propositions of ✱9 (`String`
  swapped for `Nat`) that the ✱9 file is cut from. So on those files the guard compares Lean's
  text with itself. There it rests on where the
  exports came from. That Lean 4.34.1's definitions compute what their names say is a fact
  about Lean's library, not proved here.
- A file with no literal is not checked against these texts. If it defines a `Nat` operation
  in another way, this core judges it by the file's definition, while official Lean and
  nanoda compute by name, so verdicts can differ.

The guard is part of the reader: executable code, outside the proofs.

## What changed from version 0.2.0 to version 0.4.1

Version 0.2.0 (tracker release 0.5.0) re-implemented the definition and theorem checks of
checker 0.2.0 only: every inductive-block member was an unchecked assumption, and every
step that needed ι was declined. On the first subject it accepted 367 of the 372
definitions and theorems and exited 2. Since version 0.3.0:

- inductive blocks are checked (the fragment's `IndOk`) and stored as the fragment's
  `Decl.ind`;
- ι (a recursor applied to a constructor) reduces, by the fragment's rule `Red.iotaStrict`
  or `Red.iotaSlot`;
- the reference became checker 0.3.2: its reader is vendored and its verdicts are a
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
against the declarations before it, at every level oracle
(any correct way to decide when two universe levels are equal or ordered). An accepted block is stored as
the block the fragment generates from the specification read off the file's records, and
the records are proved to agree with the generated constants on the fields `BlockMatches`
names (below), not on every field, and for the recursor only after Lean's binder
annotations are removed from the generated one. When every declaration is accepted, the whole list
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
| `ProvedCore.BlockMatches` | what "agree" means: one type record and one recursor record; the type record's name, level parameters, type and constructor list; each constructor record's level parameters and type; the recursor record's name, level parameters, type, K flag and rules, its type and its rules' right-hand sides compared after Lean's binder annotations are removed from the generated ones. The type record's `numIndices` is not compared, and the export's `isRec` flag is dropped by the reader |
| `ProvedCore.run_checksH` | the declarations the run stands for pass this development's own relation `ChecksH`: the fragment's check for every definition, theorem and block, and for each assumption (a declined declaration) a fresh name and a type in scope. It holds of every run, one that declines everything included; the three rows above are what tie one accepted item to its judgement |
| `ProvedCore.run_blocks_faithful` | if every declaration the run handled was accepted, every inductive block of the input has a specification read off its records and agrees with the generated block on `BlockMatches`'s fields, so none is dropped |
| `ProvedCore.BlockMatches_iff_exact` | for a block from which no annotation is removed, `BlockMatches` holds exactly when `BlockMatchesExact` does, the definition published until version 0.4.1 |
| `ProvedCore.run_blocks_annotations` | if every declaration the run handled was accepted, every annotation removed in the comparison of a block is stored, by the declarations before that block, as the identity on its type argument |
| `ProvedCore.natDenote_natLitTerm` | the term a number literal is read as denotes that number, when `Nat.zero`, `Nat.succ`, `Nat.add` and `Nat.mul` mean zero, successor, addition and multiplication |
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
checks is the rewritten declaration; and this package's layer around it in
`ProvedCore/Reader.lean`, which reads number literals and holds the guard above); the projection judge (plain code that can only
reject or decline); the report and the escape of names; and Lean's compiled code and
runtime, since the theorems are about the logical `run`, not the executable. One place
adds to the compiled code for speed only: the scope check's memory compares terms by
pointer first, whose meaning in the logic is the structural comparison.

**What is not covered**: mutual blocks (the fragment has no rule for them), nested blocks,
string literals, the fragment's other ι rules (in the fragment, not
used here), η and structure η, the reader, the report, and completeness. Not every record
field is compared (see `BlockMatches` above): an altered copy of the subject whose type
record declares 0 indices and `isRec` false is accepted by this core and by the small checker.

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
  [`bounded-fragment/`](../bounded-fragment/README.md) proves models of the first subject and
  of two more files in `ZFSet.{3}`, given their acceptance by this proved core, at listed level valuations
  ([`kernel-acceptance/`](../kernel-acceptance/README.md) proves them without assuming that acceptance; the limit
  on level values stays). By themselves those models do not exclude a false equation such as `0 = 1` in a file ([why](../docs/progress.md#what-the-older-theorems-leave-open));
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

The figures are entered by hand from the logs of this project's runs, in
throwaway Linux containers; the logs are not published. They are of 2026-12-22 and 2026-12-23.

- *Of version 0.7.6, on the published copy of the code* (whose comments differ from the project's own copy): the tests of `verify`, 14 checks, and the
  build run, 51 checks; all passed. An item below that names its checks in brackets is of that build run.
- *Of version 0.7.0, on the project's own copy*: the comparison with checker 0.6.0, con-leche and nanoda, and the run on the slice of all 28
  propositions of ✱9. The versions since, up to 0.7.6, change neither the core nor the command `check`.
- *Of version 0.7.3, on the project's own copy*: the run of the Mathlib package.

The items:

- **The command `verify`**:
  - it says yes at the bound 3 to the three subjects below and to a small test file, and no to the full ✱9 file (run here at 2,000,000 steps a declaration;
    the core does not accept that file at any budget tried). The yes for the `String`-kept file and for the ✱9 file names `Eq` as the one equality of
    the file; the other two have none;
  - of 335 small files, among them the Lean Kernel Arena's tests that con-leche carries and this project's crafted ones, 140 get a yes, 2 of them at the bound 4. **None of the 130
    labelled false gets one.** One more file has "false" in its name but states nothing false, and gets a yes. con-leche (`4d39834`) and nanoda (`0da9f98`) accept
    the 140, except two that nanoda's reader cannot read;
  - of the 22 altered copies of the first subject, the 19 wrong ones get a no and the 3 harmless ones a yes; `2 + 2 = 5`, added to the `String`-kept file as a theorem, gets a no,
    and `2 + 2 = 4` a yes;
  - two files that prove two constructors of a proposition equal, rightly, get a yes; con-leche and nanoda accept them too, and all three refuse the same proof for a type that is
    not a proposition;
  - 41 hand-made files, those of [`verify-tests/`](../verify-tests/README.md), each give the answer written beside it.
- **The vendored copy** (`vendored-fragment`, `fragment-from-vendor`): before the build, the
  74 files of con-leche's fragment were checked against `SHA256SUMS`, and that file against
  the digest the script pins; after it, Lake's manifest named con-leche as a local path
  package at `vendor/con-leche-fragment-4d39834`.
- **Build** (`build`, `no-warnings`, `no-sorry`, `no-axiom-declarations`,
  `no-unsafe-escapes`): 37 source files of this package scanned with nothing
  found, and no warning in the build but one notice from Lake, given for the vendored small checker and for
  `bounded-fragment/`, that a package has no manifest file, which the check leaves out. The scan for `sorry`, axiom declarations and `native_decide` is a text test and has
  limits; the axiom print below is what shows the axioms a theorem uses.
- **Axioms** (`axioms`): Lean printed the axioms of 228 declarations, checked against a
  separately kept list of the 228 names required; every list is within `propext`,
  `Classical.choice` and `Quot.sound`.
- **Laws reached** (`indmodel-audit`): the audit described above, over all 54 fields, gave the
  figures stated there, and its built-in control passed.
- **The Mathlib package** (a separate run of `bridge-mathlib/`): 14 checks, all passed;
  720 Mathlib modules were built from source.
- **Unit tests** (`unit-tests`, `widen-tests`): both passed; the second has 297
  cases: 86 of annotations, 150 of literals, 24 of K-like reduction and 37 of reflexive fields.
- **The three subjects**, every declaration accepted (the first two in the build run; the ✱9 file in the run of
  [`bounded-fragment/`](../bounded-fragment/README.md#what-was-measured), with version 0.7.6 too):

  | Subject | Declarations accepted | Theorems | Work budget, in steps a declaration |
  |---|---|---|---|
  | the first subject (195 of the 218 theorems of ✱1 to ✱5, `String` swapped for `Nat`) | 399 of 399 | 195 | 20,000,000, the default |
  | the first subject with `String` kept | 726 of 726 | 242 | 20,000,000, the default |
  | the ✱9 file (✱9 without ✱9·31: 27 of its 28 propositions, with ✱9·31 absent in every form; `String` swapped for `Nat`) | 361 of 361 | 68 | 200,000,000 |

  At the default budget version 0.6.0 declined three theorems of the ✱9 file (`PM.F9.f9_5`,
  `PM.F9.f9_3`, `PM.F9.f9_501`) because the budget ran out; that was not run again with 0.7.0.
- **✱9·31 is not among them.** On the slice of all 28 propositions of ✱9, at 200,000,000 steps, version 0.7.0
  answers DECLINED: 655 of the 657 declarations are accepted. The proof of ✱9·31
  uses a truth-table evaluation (`PM.F9.Star9_31Printed.tautF_thm`) that an earlier version (0.6.0)
  still declined at 2,000,000,000 and at 20,000,000,000 steps. That these budgets ran out is what was
  measured; whether a larger one would be enough is not known. That the lemma does follow from con-leche's rules is proved in
  [`kernel-acceptance/`](../kernel-acceptance/README.md#the-full-9-file-and-why-it-could-be-done), by a derivation that shares repeated steps.
- **Against checker 0.3.2** (`compare-subject`, `compare-subject-budgets`, `compare-mutants`,
  `compare-corpus`), whose code is vendored here: on the first subject, on it at seven smaller
  budgets, and on its 22 altered copies, the output and exit code are identical. Of 329 rows of
  con-leche's fixtures 319 are identical (one of them once this core's escape in names is undone),
  8 are stricter here (below), and 2 are newly accepted (`direct_idx_eq` and `097_ruleK`, both by
  K-like reduction); con-leche expects both to be accepted.
- **Against checker 0.6.0, con-leche and nanoda**, on this project's subjects, altered copies
  of them, all 755 fixtures of con-leche, and crafted files:
  - 1,012 files: the first subject, the `String`-kept one, 22 altered copies of each, the 755
    fixtures and 211 crafted, cut or altered files. On 1,004 this core and checker 0.6.0 print the same and
    exit the same; the other 8 are the stricter ones below. The ✱9 file and the slice of all 28
    propositions, run apart, also give the same output in both programs, and con-leche and nanoda
    accept the ✱9 file;
  - this core accepts 264 of the 1,012. Of these, 17 are exceptions, listed next. Of the other
    247, con-leche (`4d39834`, `--verified`) and nanoda (`0da9f98`) both accept 234, nanoda
    refuses the form of 10, and con-leche declines 3;
  - on the 17 exceptions a reference checker or official Lean rejects a file this core accepts:
    - 10 fixtures con-leche rejects and, by its own notes, official Lean accepts, for names
      con-leche reserves or definitions it fixes: `corner_andpin_swapped_bad`,
      `corner_andpin_type_bad`, `corner_andpin_def_bad`, `natop_foreign_thm`,
      `natop_foreign_former`, `natop_dep_thm`, `bool_ctor_name_former`, `reduce_name_def`,
      `reduce_name_thm`, `sorry_name_def`;
    - `empty_redefined`, which con-leche rejects because it reserves the name `Empty`; nanoda and official Lean 4.36.0
      accept it;
    - 3 files nanoda rejects over a number or flag in a type record that no typing rule uses:
      `flags-type-ignored` of each ✱1 to ✱5 file, and `ind_numparams_indices`;
    - 3 files official Lean rejects, described in the
      [checker's README](../checker/README.md#where-it-differs-from-official-lean):
      `basis_eq_rec_motive_name` (con-leche accepts it, nanoda refuses its form), `level_fuel_const` (con-leche
      declines it, nanoda accepts it), and our file `l1-max-imax`, the definition with two equal levels (con-leche
      and nanoda both accept it).

    Official Lean's verdicts on the fixtures are of a later run, of 4.36.0 on the 170 of them that this core and the checker accept
    ([`checker/corpus/`](../checker/corpus/README.md#every-file-we-accept-against-official-lean)). It was not run on every one of this project's own files.

On some of con-leche's fixtures this core is stricter than the small checker (8 of the 329). They have one cause. When a declaration is declined, both programs store it
as an assumption of its declared type; the small checker does so unchecked, and this core must
first show the type is in scope, because the fragment's statement with assumptions
requires it. In seven rows (`tower_thm`, `tower_struct`, `tower_proj`, `tower_prelude`,
`tower_usedlater`, `tower_beqpair`, `tower_recfield`) the type of the declined
theorem (`tower_thm`, `tower_beqpair`) or of a constructor of the declined block (the other
five) names `Nat` and `Nat.zero`, which only con-leche's built-in prelude supplies; in
`block_no_type` a constructor's type names a type no record declares. This core rejects
those files.

Which ι rule fires on the subject's recursors was not traced. Reviews made for this project (not published) read the code of versions 0.3.3 and
0.6.3 and found no false statement accepted; they are not
proofs, and what is proved is what Lean checked, stated above.

## The files

| Files | What they hold |
|---|---|
| `ProvedCore/Basics.lean` | the monad, the judgements at every level oracle, the answer type whose `yes` carries a proof |
| `ProvedCore/Env.lean` | the environment: the fragment's own list with a hash index, and the invariant that they agree; installing an accepted block; the scope check |
| `ProvedCore/Term.lean`, `Lists.lean` | the term operations, each returning its equation with the fragment's function; list helpers |
| `ProvedCore/LevelDefs.lean`, `LevelSound.lean`, `LevelFacts.lean` | the small checker's level procedure, copied, its soundness, and the capped forms |
| `ProvedCore/Reduce.lean`, `Typing.lean` | head reduction (β, ζ, δ, ι), inference and definitional equality, each returning the fragment's derivation with each successful answer |
| `ProvedCore/Iota.lean` | ι: the premises of `Red.iotaStrict` and `Red.iotaSlot`, and those two rules applied (the third, `Red.iotaK`, is applied in `Typing.lean`) |
| `ProvedCore/InductSpec.lean`, `Induct.lean` | reading a block's specification off its records, comparing the records with the generated constants (`BlockMatches`, with Lean's binder annotations removed from the recursor), and the block check that returns `IndOk` |
| `ProvedCore/NatLit.lean` | the terms number literals are read as, and the proof of the number each denotes |
| `ProvedCore/Reader.lean`, `NatPin.lean` | outside the proofs: this package's layer around the vendored reader (number literals, what the reader declines, the guard), and the recorded texts of Lean 4.34.1's `Nat` definitions, generated |
| `ProvedCore/Check.lean` | the definition and theorem checks, `ChecksH`, the run and its theorems |
| `ProvedCore/EndToEnd.lean` | the theorems through the fragment's `model_exists` and `solution_model_exists` |
| `ProvedCore/IndModel/TupleTag.lean`, `FromConLeche.lean`, `EndToEnd.lean` | `IndLib` from `UnivLib`; `UnivLib` from con-leche's `ConLeche.SetTheory`; `run_model` restated under each |
| `bridge-mathlib/` | a separate Lake package: `run_model` restated for Mathlib's `ZFSet` under ω inaccessible cardinals (`BridgeMathlib.lean`), and checks of that statement (`Checks.lean`). The proved core itself does not depend on Mathlib |
| `ProvedCore/EveryFile.lean` | the function behind `verify` (`checkFile`), and the lists the answer names |
| `ProvedCore/Proj.lean`, `CheckFile.lean`, `Report.lean`, `ProvedCoreMain.lean` | the projection judge, the report (the small checker's, copied, plus the escape) and the command line |
| `ProvedCoreTests/` | unit tests, tests of the four new parts (`Widen*.lean`), the axiom print with the list of names it must cover, `IndModelAudit.lean` (which laws each field of the instances reaches), and `hole-deps.jq`, a dependency measurement |
| `vendor/small-checker-65a990d/` | the small checker at version 0.3.2: the reader, and an unproved core this one is compared against ([vendor/README.md](vendor/README.md)) |
| `vendor/con-leche-fragment-4d39834/` | con-leche's files, unchanged: the modules of its proof fragment and of `ConLeche.SetTheory` that this package and the vendored small checker import, at con-leche's commit `4d39834`, with its `LICENSE` ([its README](vendor/con-leche-fragment-4d39834/README.md)) |

`ProvedCore/` is adapted from the small checker's `Checker/Core.lean`, `Reduce.lean`,
`Typing.lean`, `Check.lean`, `Induct.lean` and `Level.lean`, and follows the small checker's
checking procedures, messages and bounds, at version 0.3.2 and, for what is new since, 0.6.0. It differs where the proof needs it: before
storing a declined declaration as an assumption it also checks that its type is in scope,
which is the cause of the stricter corpus rows above. Comments that give line numbers of
`checker/Checker/` files refer to the small checker at this project's work-repository
commit `65a990d` (version 0.3.2); the copy published here differs from it in comment lines,
so those numbers can be off by a few lines.

## Building and running

The Lean toolchain is the one named in [`lean-toolchain`](lean-toolchain) (install it with
[elan](https://github.com/leanprover/elan)). Then, in this directory:

```sh
lake build                                # builds con-leche's fragment from the copy in vendor/; nothing of con-leche is fetched
lake exe proved-core-tests                # the unit tests: exit 0 when every group passes
lake exe proved-core-widen-tests          # the tests of annotations, literals, K-like reduction and reflexive fields
lake env lean ProvedCoreTests/Axioms.lean # prints the axioms of the main declarations
lake env lean ProvedCoreTests/IndModelAudit.lean # prints which laws each field reaches
lake env lean ProvedCoreTests/EveryFileCommand.lean # five facts about the command verify, and their axioms
lake exe proved-core check [--list] [--budget N] FILE
lake exe proved-core verify [--list] [--budget N] FILE
lake exe proved-core --version
```

The Mathlib package is built on its own, in `bridge-mathlib/`: `lake build`, then
`lake env lean Checks.lean`. It fetches Mathlib and con-leche's bridge package at the
commits its `lakefile.lean` pins, and typed so, Lake downloads Mathlib's prebuilt cache; with
`MATHLIB_NO_CACHE_ON_UPDATE=1` set, Mathlib is built from source (720 modules in the run above).

These commands were run as typed on a fresh copy of the published files on 2026-12-23, `check` and `verify` on the
three subjects among them, and each exited 0. `lake build` also builds the package [`../bounded-fragment/`](../bounded-fragment/README.md) in part, which
`verify` takes its check of universe levels from. Tests of `verify` that need no file of ours are in [`../verify-tests/`](../verify-tests/README.md).

`FILE` is a lean4export 3.1 stream. The exit codes are the small checker's (0 accepted, 1
rejected, 2 declined, 3 malformed input, 4 usage). The subject files, and the scripts that
ran the checks named above, are not published in this repository.

## Licence

This code is licensed under MIT OR Apache-2.0, at your option, as is all material written
for this project (the repository README's *Licence* section), except four files that are under
Apache-2.0 only: `ProvedCore/InductSpec.lean`, which holds three functions adapted from
con-leche's `ConLeche/Kernel/Inductives/IotaRead.lean`; `ProvedCore/Induct.lean`, which repeats clauses of con-leche's
`IndSpec.Scoped` and `IndSpec.Ok`; `ProvedCore/IndModel/TupleTag.lean`, whose pair, and several of whose statements, are
con-leche's (the header of each says which); and
`ProvedCore/NatPin.lean`, which holds the text of definitions of Lean's own library. It imports con-leche's proof
fragment (`whitepaper/Fragment`, library `WhitepaperFragment`) unchanged. The files under
`vendor/con-leche-fragment-4d39834/`, except its `README.md` and `SHA256SUMS`, are
con-leche's own, copied from <https://github.com/leanprover/con-leche> at commit
`4d3983423b57b7aa127118e1677517e5b40b959e` without change; they are licensed under
Apache-2.0 only (con-leche's `LICENSE` is beside them), not under the MIT option.
`ProvedCore/IndModel/FromConLeche.lean` imports con-leche's `ConLeche.SetTheory`, from
that copy.
`bridge-mathlib/` does not use the vendored copy: it imports con-leche's bridge package
(`bridge/lean4lean-model`, at the same commit, with the fragment that commit holds) and
[Mathlib](https://github.com/leanprover-community/mathlib4) (Apache-2.0), both fetched by
Lake when that package is built. This project is not affiliated with or
endorsed by con-leche's authors or the Lean FRO.
