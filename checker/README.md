# The small checker (alpha)

[&larr; back to the README](../README.md)

**ALPHA: work in progress, published as it stands.** This is version 0.2.0 of a small
checker for the part of Lean that the Principia Mathematica derivations use. It is not a
verified checker, and nothing it prints should be relied on as a proof check. Inductive
types are taken as assumed, not checked, so no file that declares one is accepted yet.
**No soundness proof of this checker exists yet.**

## What exists at this version

Every step the trusted core takes is meant to be a step of a rule of the proof fragment
that [con-leche](https://github.com/leanprover/con-leche) publishes (its
`whitepaper/Fragment/`, imported unchanged at commit `4d39834`); each function names the
rule it computes. No proof connects the two yet.

| Part | Files |
|---|---|
| Reader of a lean4export 3.1 stream | `Checker/Json.lean`, `Checker/Export.lean`, `Checker/Read.lean` |
| Front door: declines a file that uses one of a listed set of features outside the supported part (axioms, opaque, unsafe and partial declarations, quotients, mutual, nested and reflexive inductive types, Nat and String literals) | `Checker/Filter.lean` |
| Universe levels: deciding `≤` and `=` | `Checker/Level.lean` |
| Projection rewrite: projections are rewritten as recursor applications where the rewrite can build one; it stops where it cannot (24 files of the [corpus](corpus/README.md) stop there). Not trusted: it carries its own small type inference and head reduction, ι included, and what it produces is checked by the core | `Checker/Translate.lean` |
| The trusted core: inference, head reduction (β, ζ, δ), definitional equality, definition and theorem checks | `Checker/Core.lean`, `Checker/Reduce.lean`, `Checker/Typing.lean`, `Checker/Check.lean` |
| Writing a stream back out | `Checker/Emit.lean` |
| Command line | `Main.lean` |
| Tests and test tooling | `Tests/` |

Not in this version: checking inductive types (their type formers, constructors and
recursors are stored as assumptions of the types the file gives them); ι-reduction in the
trusted core (there a recursor applied to a constructor stays as it is, and a comparison
that needs it is declined; the untrusted projection rewrite has an ι step of its
own); η, structure η and literals (declined). Some output messages say `step 6`: that is
the project's name for the unfinished work that would add ι-reduction and inductive
type checks.

## What was measured

One run on 2026-11-29, by this project, in a throwaway Linux container, building this
code and running its tests. The figures below are entered by hand from this project's
build-and-test log of 2026-11-29, `checker-step5.log` (not published).

- **The first subject**: the slice of the Principia formalization's ✱1 to ✱5 (at its commit
  `6b95af9`) holding the 195 theorems whose slice does not reach the hypothesis rule, with
  `String` swapped for `Nat`: 399 declarations (195 theorems, 177 definitions, 6 inductive
  blocks with 27 members). The subject file is not in this repository.
- **On that subject**: 367 of its 372 definitions and theorems accepted, including 192 of
  the 195 theorems, with the 27 members of its six inductive blocks taken as assumed, not
  checked. The other 5 were declined, each because it needs ι-reduction; none was
  rejected. So the file as a whole is not accepted: `checker check` exits 2.
- **Ten deliberately broken variants** of the subject (a wrong proof, a type mismatch, a
  universe level error, an unbound variable, a definition of the wrong type, a wrong `let`
  annotation, a theorem whose statement is not a proposition, swapped arguments, a name
  declared twice, a constant used before it is declared): each rejected (exit 1). A positive
  control, the subject with one correct extra theorem, gave exit 2 with the extra theorem
  accepted. con-leche and nanoda were run on the same eleven files: on each broken variant
  con-leche exited 1 and nanoda exited non-zero (it reports a rejection by panicking, exit
  101), and both accepted the control.
- **Tests**: 25 of 25 core tests and the level-comparison tests passed; 9 of 9 malformed
  fixtures gave exit 3; the build gave no warnings, the sources contain no `sorry` and
  declare no axiom; Lean printed the axioms of 18 main definitions, and none rests on an
  axiom beyond Lean's standard three.

Not yet done: inductive type checks; ι-reduction in the trusted core, which the five
declined declarations need
(each meets `List.rec` or `PProd.rec` applied to all its arguments); a run comparing its verdicts
with reference kernels on the full fixture set ([`corpus/`](corpus/README.md) lists
con-leche's fixtures and what the front door does with each); and any proof about this
code.

## Building and running

The Lean toolchain is the one named in [`lean-toolchain`](lean-toolchain) (install it with
[elan](https://github.com/leanprover/elan)). Then, in this directory:

```sh
lake build                       # fetches con-leche at the commit pinned in lakefile.lean
lake build level-tests core-tests mutate
lake exe core-tests              # the core tests: exit 0 when every case gives its verdict
lake exe level-tests             # the level-comparison tests: exit 0 when every comparison agrees
lake env lean Tests/Axioms.lean  # prints the axioms of the main definitions
```

`core-tests` needs no input file. `level-tests` runs its hand-written and pseudo-random
cases with no file, and also compares the levels of any lean4export files given after it
as arguments, `lake exe level-tests FILE ...` (for example con-leche's level fixtures). `mutate SUBJECT OUTDIR`, which writes the broken
variants and the positive control, needs the first subject file, which is not published in
this repository; so does reproducing the subject figures above.

```
lake exe checker check [--list] [--budget N] FILE   check the definitions and theorems in file order
lake exe checker parse FILE                         read, run the front door and the projection rewrite; check no proof
lake exe checker translate FILE OUT                 the same, and write the rewritten stream to OUT
lake exe checker --version
```

`FILE` is a lean4export 3.1 stream. `check` stops at the first rejected declaration; the
declarations after it are not checked. `--list` prints a line for each declaration
processed, except when the projection rewrite fails: then the earlier declarations are
checked only if the rewrite reports a projection fault the core can judge; an earlier
rejection prints the list through that declaration, and otherwise only the projection
verdict is printed, with no line per declaration. `--budget`
sets the work budget per declaration.

| Exit | Meaning |
|---|---|
| 0 | accepted (`check`), or read (`parse`, `translate`) |
| 1 | rejected: a definite violation of a rule (`check` only) |
| 2 | declined: no claim either way (something unsupported, a rule this version leaves out might apply, or a budget or depth bound ran out) |
| 3 | an error: malformed input, or a file that could not be read or written |
| 4 | usage error |

0 to 3 follow the numbering con-leche's own test lists use (0 accept, 1 reject, 2 decline,
3 error).

## Credit and licence

This code is licensed under MIT OR Apache-2.0, at your option, as is all material written
for this project (the repository README's *Licence* section). The `set`, `expected` and
`file` columns of `corpus/corpus.tsv` are taken from con-leche's test lists and are under
Apache-2.0 only.

It imports con-leche's proof fragment (`whitepaper/Fragment`, library
`WhitepaperFragment`) unchanged: `lake build` fetches con-leche from
<https://github.com/leanprover/con-leche> at commit
`4d3983423b57b7aa127118e1677517e5b40b959e`. con-leche is licensed under Apache-2.0. No
con-leche source is copied into this directory; these files follow it:

- `Checker/Export.lean` follows the lean4export 3.1 record grammar as con-leche's reader
  reads it (`ConLeche/Frontend/Scan/Naive.lean`, `ConLeche/Frontend/ExportC.lean`); its
  code is our own.
- `Checker/Core.lean`, `Checker/Reduce.lean`, `Checker/Typing.lean` and `Checker/Check.lean`
  compute the rules and definitions of con-leche's fragment and name them.
- `corpus/corpus.tsv` reproduces the fixture names and expected verdicts of con-leche's
  test lists; the file names of its `arena` rows come originally from the
  [Lean Kernel Arena](https://github.com/leanprover/lean-kernel-arena)'s tutorial tests,
  which con-leche vendors.

This project is not affiliated with or endorsed by con-leche's authors or the Lean FRO.
