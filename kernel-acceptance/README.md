# The three files' theorems without the acceptance condition (alpha)

[&larr; back to the README](../README.md)

**ALPHA: work in progress, published as it stands.** Version 0.2.0 of a Lean development,
with its link package `link/` 0.3.1. The theorems of
[`bounded-fragment/`](../bounded-fragment/README.md) about three files assume that the
compiled proved core accepts the file, which was established by running a program outside
Lean. Here each of those 19 theorems is proved again without that assumption and with nothing
else changed. In its place stand theorems, proved for each file:

- **the file's declarations pass con-leche's checks** (`…_checks`): one after another, from
  the empty environment, each satisfies the rules of con-leche's proof fragment;
- **the records of every inductive type agree with the generated ones that are stored**
  (`…_blocks`), on the fields that `BlockMatches` names
  ([proved-core/README.md](../proved-core/README.md)); in the `String`-kept file, for six types only
  after Lean's binder annotation `outParam` is removed from the generated ones.

An untrusted program writes the derivations as proof terms, and Lean's kernel checks them.

| File | What it holds | Records | Declarations |
|---|---|---|---|
| the first subject (`FirstSubject`) | 195 of the 218 theorems of ✱1 to ✱5 on this project's list, with everything they use, `String` swapped for `Nat` | 378 | 399 |
| the first subject with `String` kept (`StringKept`) | the same 195, without the swap | 631 | 726 |
| the ✱9 file (`Star9`) | ✱9 without ✱9·31: 27 of its 28 propositions, with ✱9·31 absent in every form, `String` swapped for `Nat` | 237 | 361 |

(A record is one entry of the file: a definition, a theorem, or an inductive type with its
constructors and recursor, which together count as several declarations.)

**What this is not, and the conditions, which matter as much as the result:**

1. **It does not say that the proved core accepts a file.** That is not proved in Lean. What is
   proved is what that acceptance was used for. It is not about the checker in
   [`checker/`](../checker/README.md) either: this project has no soundness proof of it.
2. **Coverage is as before.** Constants with level parameters are covered only at listed level
   values: 17 at 32 entries, 165 at 244 and 103 at 197, in the table's order. At any other
   values nothing is said. The statements that nothing proves `False` are only about closed terms
   whose sorts are below 3 and whose constants occur at the listed values.
3. **It is a model, not a derivation** in Principia's system. It says nothing about plain ZF
   (for the first subject, [`zf-stages/`](../zf-stages/README.md) starts from weaker, ZF-style axioms stated in Lean),
   and not that Lean, or con-leche's fragment in general, is consistent.
4. **The agreement of inductive types is on named fields.** The type record's `numIndices` is
   compared with nothing, as in Lean's own kernel. In the `String`-kept file the recursors of six
   of the 41 blocks (`HPow`, `HAdd`, `HMod`, `HSub`, `HMul`, `HDiv`) agree only after Lean's binder
   annotation `outParam` is removed from the generated ones. That `outParam` is stored as the
   identity is proved. That the file's own recursor type is definitionally equal to the
   stored one is not.
5. **✱1 to ✱5 are not covered whole.** The 23 theorems left out are those whose proofs reach the
   formalization's hypothesis rule: 22 numbered propositions of ✱4 and ✱5, and one schema.
6. **The rules are con-leche's,** from the unchanged copy at its commit `4d39834` that this
   repository holds, and the model goes through this project's edited copy of con-leche's proofs.
   con-leche's authors do not maintain either copy and have not endorsed this use.

**What stays outside Lean:**

- *Each Lean term is the reading of its file.* The three files are not in this repository. The terms
  (`bounded-fragment/link/BoundedFragmentLink/*/Decls.lean`) were compared with them by
  regeneration, a round trip and a sha256.
- *How the files were made.* They are cut from the compiled Lean code of the Principia
  formalization; for two of them `String` was then replaced by `Nat`. That the content does not
  depend on what an atom is, is an argument that no machine checked.
- *What the reader rewrites.* Each projection became an application of the structure's
  recursor (2, 46 and 73 of them, in the table's order), and each number literal a term. That these mean
  what they replace is not proved
  ([bounded-fragment/README.md](../bounded-fragment/README.md)).
- *Lean's kernel,* and the three standard axioms `propext`, `Classical.choice` and `Quot.sound`.
  A second checker, nanoda, accepted the two facts above for each file with everything they
  depend on. It was not run on the 19 theorems.

## What is proved

The two facts, for the first subject (`link/KernelAcceptanceLink/FirstSubjectAccepted.lean`; the
other two files have the same form, in `StringKeptAccepted.lean` and `Star9Accepted.lean`):

```lean
theorem firstSubject_checks (o : Fragment.LevelOracle) :
    @Fragment.Checks o Fragment.Env.empty
      (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted)

theorem firstSubject_blocks :
    ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ FirstSubject.decls →
      ∃ S, ProvedCore.specOfE types ctors recs = .ok S ∧
        ProvedCore.BlockMatches types ctors recs S
```

Read them as a pair. The first alone would not notice an inductive type whose description
cannot be read, because `toDecls` gives nothing for one. The second rules that out.
`ProvedCore.toDecls d .accepted` is a name from the proved core: it translates a
declaration as if it had been accepted, and does not say that it was.

The 19 theorems (`link/KernelAcceptanceLink/FirstSubject.lean`, `StringKept.lean`, `Star9.lean`). The new name is
the old one with `_proved` at the end; the new statement is the old one without `(budget)` and `(h)`.

| Theorem of `bounded-fragment/link/` | What it says | First subject | `String` kept | ✱9 file |
|---|---|---|---|---|
| `…_model` | a model in Mathlib's `ZFSet.{3}` at the listed level values, and the agreement of the inductive types | yes | yes | yes |
| `…_model_closed` | the same model, with constants that have no level parameter covered outright | yes | yes | yes |
| `…_no_proof_of_false` | no closed term within the bound has a type equal, by the fragment's rules, to `∀ p : Prop, p` | yes | yes | yes |
| `…_not_infer_forallProp` | the case where the type is `∀ p : Prop, p` itself | yes | yes | yes |
| `…_no_theorem_of_false` | no theorem stating it, with a proof within the bound, passes the fragment's check after the file | yes | yes | yes |
| `…_no_proof_of_False_constant` | as `…_no_proof_of_false`, for the file's own `False` | declares none | yes | yes |
| `…_blocks_faithful_exact` | the agreement of the inductive types with nothing removed | yes | none stated | none stated |
| `…_annotations_identity` | each removed annotation is stored as the identity | none stated | yes | none stated |

`stringKept_annotations_identity_proved` does not use the two facts: it is one separate evaluation
by Lean's kernel (`Annotations.lean`, `StringKept.lean`). In place of the assumption the six model theorems use
both facts, the eleven about `False` use `…_checks`, and `firstSubject_blocks_faithful_exact_proved` uses `…_blocks`.

The theorems of `bounded-fragment/link/` stay as they are, with their assumption. So does
`qf_model`, about its small test file `QF`, which is not repeated here. The general
theorems there are about any list of declarations, so they keep a hypothesis; the versions in
`General.lean` ask that the list pass con-leche's checks, not that a program accept it.

## How it works

`#accept_subject` (`KernelAcceptance/Run.lean`) runs the producer (`KernelAcceptance/Produce.lean`) on the
declarations, in order. For each it writes a derivation by con-leche's rules `Infer`, `Red` and
`DefEq`, and hands it to Lean's kernel like any other theorem. The lemmas it uses
(`Rules.lean`, `RulesInd.lean`, `RulesIota.lean`, `RulesK.lean`, `Link.lean`) give those rules in the form it uses, and
justify the computations it does on the way; each is proved. The producer is **not trusted**: a theorem holds
because Lean's kernel checked its proof, however the proof was found.

The kernel does not run `ProvedCore.run`. It does evaluate some definitions of this project:
yes/no checks (among them the list of level values, that a name is new, the scope and shape of
an inductive type), each with a proved lemma that says what a yes means, except the one that is itself the
statement of `…_annotations_identity`; and the functions that the statements name (`specOfE`,
`toDecls`, the generated block).

## What was measured

The figures are entered by hand from the logs of this project's runs, in throwaway Linux
containers; the logs and the script that ran them are not published. The run of 2026-12-22, on
proved-core 0.7.0 and link 0.4.3 of `bounded-fragment/`, made 68 checks, its controls among them, and all passed.
The table is from that run. The same checks were then run on the published copy: 68, all passed.

| | First subject | `String` kept | ✱9 file |
|---|---|---|---|
| Records Lean's kernel accepted | 378 of 378 | 631 of 631 | 237 of 237 |
| Processor time, peak memory | 111 s with the modules it builds on, 1.3 GB | 29 s, 1.6 GB | 403 s, 4.6 GB |
| Compiled file | 39 MB | 75 MB | 606 MB |
| nanoda (`0da9f98`) on the exported facts | 14,357 declarations accepted | 21,278 accepted | 15,673 accepted |

- **Same statements.** For each of the 19 pairs a Lean program removes `budget` and `h` from the old
  statement and compares the rest with the new one, binder names (without the marks Lean adds to unnamed
  ones) and kinds included. Its
  controls (a wrong pair, a statement against itself, 2 in place of 3) are reported as different.
- **What the proofs use.** Lean printed no axiom beyond the three standard ones for any of the 19, the
  two facts of each file or the four general theorems. A program that follows every constant the 19 and the
  two facts use found no other axiom and no use of `ProvedCore.run`. Its controls: it finds
  `ProvedCore.run` in the old theorem, and in a theorem whose proof alone names it.
- **A wrong declaration is refused.** With one declaration of a file changed, the producer finds no
  derivation for it, and Lean's kernel refuses the file's own proof for the changed list. A
  producer made to lie was refused by the kernel in an earlier run (2026-12-22), not repeated in this one.
- **Replayed.** Lean's `leanchecker` re-checked the module of each file and the 74 modules it imports
  besides Lean's own, one process per module. In an earlier run on the first subject, its own
  module passed, and one process for the 73 modules it then imported crashed (exit 139) at each of the five
  settings tried; we do not know why. It was not run on the modules that hold the 19 theorems.
- **nanoda can say no.** Given the same export with the proof of one fact in place of the other's,
  it stops with a type error.
- **The tie to the files**: in this run each `Decls.lean` was generated again from its file and came out byte for
  byte the same, with the round trip and the file's sha256. The rest of the tie is in the run of
  [bounded-fragment/README.md](../bounded-fragment/README.md#what-was-measured).
- **Same code as the work copy**: the published files equal the project's own copy with comments
  removed.

## Building

What a reader can rebuild is everything from the terms `Decls.lean` on: the derivations, the two
facts, the 19 theorems and the tests below. What cannot be rebuilt from this repository is the terms
themselves, because the files they were read from are not in it. The export for nanoda, the replay and
the comparison of the terms with the files are done by this project's build script, which is not published.

The toolchain is the one named in [`lean-toolchain`](lean-toolchain) (Lean 4.36.0; install with
[elan](https://github.com/leanprover/elan)). In this directory, which needs only `../proved-core/`
and the copy of con-leche's fragment in it:

```sh
lake build                                     # the rule lemmas and the producer
```

The link package also needs Mathlib at commit `fc4f59e` (tag `v4.36.0`, fetched by Lake), and
`../bounded-fragment/`, `../bounded-chain/` and `../proved-core/` by path. The ✱9 file is heavy: its
module alone took 7 to 11 minutes of processor time in our runs, and about 5 GB of memory. In `link/`:

```sh
lake build                                     # the two facts of each file, the general theorems, the 19 theorems
lake build KernelAcceptanceLinkTests           # the comparison of the statements, the axioms, what the proofs use
lake env lean -s 900000 MustFail/WrongDeclaration.lean        # must fail: the producer finds no derivation
lake env lean -s 900000 MustFail/WrongDeclarationKernel.lean  # must fail: the kernel refuses the proof
```

In our run, after the other packages' commands, `lake build` in `link/` built no Mathlib module from source: Mathlib's
prebuilt cache was used. The
commands were run as typed on a fresh copy of the published files on 2026-12-22, after those of the
other packages: each came out as its comment says. On a machine with other work running, the first
command in `link/` took 13 minutes and the second 6. The two `MustFail/` files of each of the other two
files work the same way; the build script runs them, and `MustFail/Star9WrongDeclaration.lean` is heavy too:
about 4.5 minutes of processor time and 3.2 GB.

The comments of the published files were rewritten from the project's work copy; the code is the same
(*What was measured*).

## Licence

MIT OR Apache-2.0, at your option, as all material written for this project (the repository
README's *Licence* section). The rules it builds on are con-leche's, imported from the unchanged
copy, which is under Apache-2.0. This project is not affiliated with or endorsed by con-leche's authors.
