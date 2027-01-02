# The older program: a small checker without a proof (alpha)

[&larr; back to the README](../README.md)

**This is not this project's checker any more. That is the proved core, [`proved-core/`](../proved-core/README.md).** This
older program came before it, and is kept as history, with its results: they are on this page and the
[corpus page](corpus/README.md), its timings on [the speed page](../docs/speed.md). Here "this checker" is the older program.

**ALPHA, published as it stands.** This is version 0.6.0 of a small
checker for the part of Lean that the Principia Mathematica derivations use. It is not a
verified checker, and nothing it prints should be relied on as a proof check.
**This project has no soundness proof of it.** The proved core
began as a re-implementation of its checks, proved against con-leche's fragment. It has been rebuilt since and accepts
more ([how the two compare](../docs/progress.md#new-in-release-0160)). It is separate code, and not a proof about this checker.

## What exists at this version

Every step the trusted core takes is meant to be a step of a rule of the proof fragment
that [con-leche](https://github.com/leanprover/con-leche) publishes (its
`whitepaper/Fragment/`, imported unchanged at commit `4d39834`); each function names the
rule it computes. No proof connects the two. con-leche gives that fragment no stability
guarantee ([its maintainer's answer](https://github.com/leanprover/con-leche/issues/29)):
the target is the fragment at that pinned commit, not con-leche as it stands today.

| Part | Files |
|---|---|
| Reader of a lean4export 3.1 stream | `Checker/Json.lean`, `Checker/Export.lean`, `Checker/Read.lean` |
| Front door: declines a file that uses one of a listed set of features outside the supported part (axioms, opaque, unsafe and partial declarations, quotients, mutual and nested inductive types, string literals) | `Checker/Filter.lean` |
| Number literals: read as terms built from `Nat.zero`, `Nat.succ`, `Nat.add` and `Nat.mul`; and the guard: a file with a literal is accepted only if its `Nat`, and the listed `Nat` operations it declares, have the text of Lean 4.34.1's own, once read, and a literal above 256 only after the file's `Nat.add` and `Nat.mul` | `Checker/NatLit.lean`, `Checker/NatArith.lean`, `Checker/NatPin.lean` |
| Universe levels: deciding `≤` and `=`; a comparison that splits on more than 16 parameters is declined | `Checker/Level.lean` |
| Projection rewrite: projections are rewritten as recursor applications where the rewrite can build one; it stops where it cannot (44 files of the [corpus](corpus/README.md) stop there). It carries its own small type inference and head reduction. The core checks the rewritten declarations; applying that verdict to the original file also relies on the rewrite preserving each projection's meaning | `Checker/Translate.lean` |
| The trusted core: inference, head reduction (β, ζ, δ, ι), definitional equality, definition and theorem checks, and inductive blocks | `Checker/Core.lean`, `Checker/Reduce.lean`, `Checker/Typing.lean`, `Checker/Check.lean`, `Checker/Induct.lean` |
| Writing a stream back out | `Checker/Emit.lean` |
| Command line | `Main.lean` |
| Tests and test tooling | `Tests/`, and the fixtures in `corpus/fixtures-reader/` |

New since version 0.3.2, the version published before (each is described, with its limits,
in the [proved core's README](../proved-core/README.md#what-changed-from-version-041-to-version-070); its version 0.7.0
did the same):

- **K-like reduction**, through the fragment's `Red.iotaK`.
- **Recursors are compared after Lean's binder annotations are removed** (`outParam`,
  `semiOutParam`, `optParam`, `autoParam`), each of which must be stored as the identity
  function; the one place where they are not removed is the second row of the table below.
- **Function-valued recursive fields** (reflexive fields) are checked.
- **Number literals** are read as terms, behind the guard named in the table.
- **A file that declares one of the four annotation names as anything but the plain identity
  function is not accepted.** Lean's kernel removes them by name; on test files of this kind,
  official Lean 4.36.0 refused inductive types that version 0.5.3 of this checker (not
  published), con-leche at `4d39834` and nanoda at `0da9f98` accepted. The removal by name was
  known: Lean's maintainers do not treat it as a defect, since the kernel assumes the official
  prelude ([lean4 issue 15704](https://github.com/leanprover/lean4/issues/15704), closed).
- Control characters and direction marks in names are printed as escapes. When a
  projection cannot be rewritten, the declarations before it are checked first and a
  rejection among them is reported.

New in version 0.3.2 and before, since version 0.2.0:

- **Inductive blocks are checked.** The block's specification is read off its
  constructors' types, the types of its type former, constructors and recursor and the
  recursor's rules are generated by the fragment's own functions, the conditions of the
  fragment's `IndOk` (its `IndSpec.Ok`) are checked, and the file's records are compared
  with the generated ones (`Checker/Induct.lean`). Mutual and nested blocks are
  declined.
- **ι-reduction is implemented** in the trusted core, through the fragment's
  `Red.iotaStrict` and `Red.iotaSlot` (`Checker/Typing.lean`).

Left out (a comparison that might need one of them declines): η, structure η and nested ι.

## Valid files that are refused

A wrong refusal is a gap, not a false acceptance. These are the kinds of valid file we know
that this checker refuses, besides files that use a feature left out
above, files with a projection that the rewrite does not handle, comparisons that come down to whether the two terms are proofs, where that depends on a universe parameter, inductive types that have the right form only after computation (the proved core
declines both too, and [its list](../proved-core/README.md#valid-files-that-get-no-yes) describes them), and files with a declaration
that exhausts the work budget. The list may not be complete. None of these is in the first
subject, with `String` swapped or kept, or, at 200,000,000 steps a declaration, in the ✱9 file. In the full ✱9 file (all 28
propositions), which this project also has theorems about, two declarations exhaust that budget.

The proved core refused the same kinds through version 0.7.6. Since version 0.9.3 it accepts the first kind and declines the others. A file of the last kind it no longer declines for the order of
its declarations alone ([its own list](../proved-core/README.md#valid-files-that-get-no-yes)).

| Kind of file | Answer | Cause |
|---|---|---|
| a projection out of a recursive structure (con-leche's fixtures `ind_rec_struct_proj` and `direct_fix_struct_proj`) | rejected | the reader's rewrite of projections leaves out the induction hypothesis (measured on both files, [corpus page](corpus/README.md#three-rows-a-known-fault-of-ours-refuses)) |
| a function-valued recursive field whose own argument type carries an annotation such as `outParam`, as Lean writes it | rejected | Lean removes the annotation inside the induction hypothesis; this checker does not |
| an inductive type, a constructor or a theorem itself named `outParam`, or a definition of that name that is not the identity and is used by nothing | declined; rejected if the block's own recursor has the name where an annotation would stand | its name is taken for the annotation |
| an annotation stored as an identity in another shape than the plain identity function | declined | the test for the identity is on the shape |
| one of the four annotation names declared as an identity with another number of level parameters than one | declined or rejected | the test asks for exactly one; Lean's own have one |
| `autoParam` (or `optParam`) declared as the identity on its first argument, where the type of its second argument is neither the first argument nor a constant `D` for which the file has declared a constant `D.missing` of type `D` | declined | the test asks for one of these two shapes; Lean's own `autoParam` has the second, with `Lean.Syntax` as `D` |
| a type `P : Sort u` with a function-valued recursive field whose argument type is in `Type`, such as a constructor `(Two → P) → P` for a type `Two` | rejected | the comparison of universe levels does not show `imax 1 u ≤ u` |
| a genuine file with a number literal whose `Nat` or `Nat` operations have no recorded text that matches (seven of the 16 operations have none; another order of declarations, or another version of Lean, can change the text), or with a literal above 256 before the file's `Nat.add` and `Nat.mul` | declined, or rejected if a projection in it cannot be rewritten | the guard on number literals |

con-leche and nanoda accept our test files of the second, third, fourth and seventh rows. For
the two fixtures of the first row con-leche's own list expects an accept, and nanoda accepts
both. On the fifth row their answers vary. The case of the sixth row is a unit test of our two
programs and was not run on con-leche or nanoda. On the seventh, by our reading of its source,
Lean 4.34.1's own comparison does not show `imax 1 u ≤ u` either (not run). The last row is a
whole class of files, not measured one by one.

## Where it differs from official Lean

These are the differences we know of. So "this checker accepts" does not imply "official Lean accepts", even for harmless files:

- `def X.{u,v} : Sort (succ (max u (imax u v))) := Sort (max u v)`. The two levels are equal
  for every `u` and `v`. This checker, con-leche and nanoda find that; official Lean 4.36.0
  does not, and refuses the definition.
- A file with no number literal that defines a `Nat` operation in its own way is judged by that
  definition. Official Lean and nanoda compute such operations by name, so verdicts can
  differ. On one crafted file, with its own `Nat.add` and a statement false by it, nanoda
  accepts, con-leche declines and this checker rejects.
- con-leche's fixture `basis_eq_rec_motive_name` holds `Eq.rec` with a level parameter under
  another name than Lean gives it. This checker and con-leche compare recursors up to those
  names and accept it. `leanchecker`, official Lean 4.36.0's program for export files, compares those names too and refuses the file; Lean's kernel, which makes the recursor itself and does not read the file's, does not object. The same goes for the fixture `level_fuel_const`: `leanchecker` refuses it over such a name, this checker accepts it, and con-leche declines it, over its level-comparison fuel. These are the two files, of the 170 of con-leche's
  fixtures that this checker accepts, that `leanchecker` refuses ([corpus page](corpus/README.md#every-file-we-accept-against-official-lean)).

## What was measured

The figures are entered by hand from the logs of this project's runs, in throwaway Linux
containers; the logs are not published. Of the subject files the first subject, with and without `String`, is
[in this repository](../finite-tower-acceptance/files/NOTICE.txt) since release 0.27.0; the ✱9 file is not. Except
where an earlier version is named, the figures are of runs of version 0.6.0. The
tests were run on the published copy; the other runs were made one commit before the one this
code was taken from, and every source file they read has the same hash at both.

- **The first subject**: the slice of the Principia formalization's ✱1 to ✱5 (at its commit
  `6b95af9`) holding the 195 theorems whose slice does not reach the hypothesis rule, with
  `String` swapped for `Nat`: 399 declarations (195 theorems, 177 definitions, 6 inductive
  blocks with 27 members). Accepted, all 399, exit 0.
- **The first subject with `String` kept**: the same slice without the swap, 726
  declarations (590 definitions and theorems, 41 inductive blocks with 136 members).
  Accepted, all 726, exit 0.
- **The ✱9 file**: 27 of the 28 propositions of ✱9 at the formalization's commit `757ca2d`,
  each stated for every reading ([what a reading is](../docs/progress.md#new-in-release-0110)), `String` swapped for `Nat`: 361 declarations (205
  definitions and theorems, 32 inductive blocks with 156 members). ✱9·31 is not in it in any
  form. It was run with `--budget 200000000`: accepted, all 361, exit 0. That is not a measured
  minimum.
- **Altered copies**, 22 of the first subject and 22 of the `String`-kept one. Of the first
  subject's, the 19 with a deliberate fault are rejected and the 3 controls accepted. Of the other
  22, 20 have a fault: 18 are rejected and 2 declined (by the guard on number literals); the 2
  controls are accepted.
- **The comparison with the proved core of that time, version 0.7.0**: 1,012 files, namely con-leche's 755 fixtures, 211
  crafted, cut or altered files of this project, the two ✱1 to ✱5 files and their 44 altered
  copies, each run on both programs. On 1,004 the two print the same and exit the same; on the
  other 8 this checker declines and the proved core rejects. con-leche and nanoda were run on
  all of these but the fixtures; of those, con-leche on the 170 that both programs accept and
  nanoda on the same 170 and 17 more. The ✱9 file was run separately, with the same output from both
  programs. On the same files with the proved core as published now, see
  [its README](../proved-core/README.md#what-was-measured).
- **Tests**, on the published copy: 145 core tests and 80 reader tests passed, and the level tests
  passed. Lean printed the axioms of 59 definitions, none beyond its standard three.
- **con-leche's fixtures against its expected verdicts** (one run on the project's own copy, 153 checks passed): of the 355 fixtures read as inside the supported part and
  44 more that are declined at the projection rewrite, none is accepted where con-leche expects a reject, and none rejected
  where it expects an accept, outside 21 rows whose causes are on the [corpus page](corpus/README.md). Two of the 21 are valid files that
  this checker wrongly refuses. The two lists on that page are from this run.

**Measured with version 0.3.2**, and not repeated in this form since: on the first subject's 22 altered copies (19 faults, 3 controls) con-leche, nanoda and
version 0.3.2 agreed except on one control, `flags-type-ignored`: it changes two fields of
a type record that Lean's kernel does not read, con-leche does not check them, and nanoda
compares them and rejects.

How the two reference checkers count the subject's declarations differs: con-leche prints
378 on the first subject (it counts each inductive block once), nanoda and this checker 399 (they count each
block's type former, constructors and recursor). The [corpus page](corpus/README.md#how-the-two-reference-checkers-count-a-files-declarations)
says how.

## Reviews and defects

Reviews made for this project (not published) read the code of version 0.5.3 and of the proved
core beside it. They are not proofs. They found no false statement accepted; they found that the
programs did not yet guard against the annotation names described above, and the first
difference from official Lean listed above.

### Versions 0.3.0 to 0.3.2

Four independent reviews read the code of versions 0.3.0 to 0.3.2. Each was a reading of
the code; none of them is a proof, and their reports are not published.

Two reviews read version 0.3.0. The first reported no finding. The second found three
defects, each a way the older program could accept more than the fragment's rules justify:

1. A file holding an inductive block with no members gave exit 0, although that block is
   declined: an empty block has no line of its own in the report, and the exit decision
   counted only lines.
2. When deciding whether a structure is a proposition needed a universe-level comparison
   past the level procedure's cap of 16 split parameters, the projection rewrite went on
   without Lean's check on projections out of a proof. By that review's reading of the
   code, a file that Lean's kernel rejects could then exit 0.
3. A projection out of a structure whose inductive block was declined could be rewritten
   with that block's recursor, which is stored only as an assumption, and the declaration
   holding it could then be marked accepted. The file as a whole still exited 2.

Version 0.3.1 fixed the first two, and the third for the case the review found. A review
of 0.3.1 found the first two fixed and two narrower routes to the third, each again wrong
only in a single declaration's own verdict while the file exited 2: a rewritten projection copied out of an earlier declaration's
stored type into a later declaration, and a call of `Check.runDecls` from Lean code that
left out its optional list of the recursors each declaration's projections were rewritten
with (the command line always passed that list). Version 0.3.2 closes both: a definition,
theorem or inductive block whose rewritten terms mention the recursor of a block that was
not accepted is declined without a check (`Check.declinedRecScan`), and that list is gone.
A review of 0.3.2 found both routes closed and reported no new finding.

Each fix has a test: the checks `core-tests`, `ours-check-empty-block`,
`ours-check-proj-split-cap`, `ours-check-proj-declined-block` and
`ours-check-proj-declined-copied`, with the fixtures `empty-block.ndjson`,
`proj-split-cap.ndjson`, `proj-declined-block.ndjson` and `proj-declined-copied.ndjson`.
All of them passed on version 0.3.2 in its run. Each test but one was run on the version before its fix
and failed there; the exception is the core test of the direct `Check.runDecls` call,
which was not run before its fix. The copy published earlier as version 0.2.0 had the
empty-block edge too (read from its code).

## Building and running

The Lean toolchain is the one named in [`lean-toolchain`](lean-toolchain) (install it with
[elan](https://github.com/leanprover/elan)). Then, in this directory:

```sh
lake build                       # fetches con-leche at the commit pinned in lakefile.lean
lake build level-tests core-tests mutate reader-tests
lake exe core-tests              # the core tests: exit 0 when every case gives its verdict
lake exe level-tests             # the level-comparison tests: exit 0 when every comparison agrees
lake exe reader-tests            # the reader tests: exit 0 when every case passes
lake env lean Tests/Axioms.lean  # prints the axioms of the main definitions
```

`core-tests` and `reader-tests` need no input file. `level-tests` runs its hand-written
and pseudo-random cases with no file, and also compares the levels of any lean4export
files given after it as arguments, `lake exe level-tests FILE ...`. `reader-tests GOOD
OUT` also runs its projection-swap case on `GOOD`. `mutate SUBJECT OUTDIR`, which writes
the altered copies and the controls, needs a subject file. The first subject, with and without `String`, is
[here](../finite-tower-acceptance/files/NOTICE.txt); the ✱9 file, which some figures above need too, is not published. The script that ran
the checks named above is not published either.

```
lake exe checker check [--list] [--budget N] FILE   check the declarations in file order
lake exe checker parse FILE                         read, run the front door, the projection rewrite and the literal guard; check no proof
lake exe checker translate FILE OUT                 the same, and write the rewritten stream to OUT
lake exe checker --version
```

These commands, the three above that take a file included, were run as typed on a fresh copy of the
published files, `check`, `parse` and `translate` on this project's own subjects, and
each exited 0.

`FILE` is a lean4export 3.1 stream. `check` stops at the first rejected declaration; the
declarations after it are not checked. `--list` prints a line for each declaration
processed. When a projection cannot be rewritten, the declarations before it are checked
first: a rejection among them prints the list through that declaration, and otherwise only
the projection's verdict is printed, with no line per declaration. `--budget` sets the work
budget per declaration.

| Exit | Meaning |
|---|---|
| 0 | accepted (`check`: every declaration accepted, none declined), or read (`parse`, `translate`) |
| 1 | rejected: a definite violation of a rule (`check` only) |
| 2 | declined: no claim either way (something unsupported, a rule this version leaves out might apply, or a budget, depth or level-comparison bound ran out) |
| 3 | an error: malformed input, or a file that could not be read or written |
| 4 | usage error |

0 to 3 follow the numbering con-leche's own test lists use (0 accept, 1 reject, 2 decline,
3 error).

## Credit and licence

This code is licensed under MIT OR Apache-2.0, at your option, as is all material written
for this project (the repository README's *Licence* section), except two files that are
under Apache-2.0 only: `Checker/Induct.lean`, which holds three functions adapted from
con-leche's `ConLeche/Kernel/Inductives/IotaRead.lean` (its header names them), and
`Checker/NatPin.lean`, which holds the text of definitions of Lean's own library. The `set`, `expected` and
`file` columns of `corpus/corpus.tsv` and of `corpus/check-corpus.tsv` are taken from
con-leche's test lists and are under Apache-2.0 only.

It imports con-leche's proof fragment (`whitepaper/Fragment`, library
`WhitepaperFragment`) unchanged: `lake build` fetches con-leche from
<https://github.com/leanprover/con-leche> at commit
`4d3983423b57b7aa127118e1677517e5b40b959e`. con-leche is licensed under Apache-2.0. Apart
from those three functions, no con-leche source is copied into this directory; these files
follow it:

- `Checker/Export.lean` follows the lean4export 3.1 record grammar as con-leche's reader
  reads it (`ConLeche/Frontend/Scan/Naive.lean`, `ConLeche/Frontend/ExportC.lean`); its
  code is our own. `Checker/Json.lean` follows three of that reader's behaviours, adapted,
  not copied (its header names them).
- `Checker/Core.lean`, `Checker/Reduce.lean`, `Checker/Typing.lean`, `Checker/Check.lean`
  and `Checker/Induct.lean` compute the rules and definitions of con-leche's fragment and
  name them.
- `corpus/corpus.tsv` and `corpus/check-corpus.tsv` reproduce the fixture names and
  expected verdicts of con-leche's test lists; the file names of their `arena` rows come
  originally from the [Lean Kernel Arena](https://github.com/leanprover/lean-kernel-arena)'s
  tutorial tests, which con-leche vendors.

This project is not affiliated with or endorsed by con-leche's authors or the Lean FRO.
