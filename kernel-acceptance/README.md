# Theorems about four files, with no acceptance condition (alpha)

[&larr; back to the README](../README.md)

**ALPHA: work in progress, published as it stands.** Version 0.3.0 of a Lean development,
with its link package `link/` 0.5.1. The theorems of
[`bounded-fragment/`](../bounded-fragment/README.md) about three files assume that the
compiled proved core accepts the file, which was established by running a program outside
Lean. Here each of those 19 theorems is proved again without that assumption and with nothing
else changed. **Since release 0.14.0 there is a fourth file, with all 28 propositions of ✱9**
(✱9·31 only under the definitions as printed), and seven theorems of the same kind about it.
When they were proved, the proved core did not accept that file, so those seven have no older version with the assumption. (Since release 0.16.0 it does.)
**Since release 0.15.0 the whole statement of the theorem for every file is proved of each of the four, with no hypothesis**
([below](#the-four-files-in-full)). The older theorems by themselves do not exclude a false equation such as `0 = 1`
([why](../docs/progress.md#what-the-older-theorems-leave-open)); the new statement does, for the equations it names.

In the assumption's place stand theorems, proved for each file:

- **the file's declarations pass con-leche's checks** (`…_checks`): one after another, from
  the empty environment, each satisfies the rules of con-leche's proof fragment;
- **the records of every inductive type agree with the generated ones that are stored**
  (`…_blocks`), on the fields that `BlockMatches` names
  ([proved-core/README.md](../proved-core/README.md)); for six types of the `String`-kept file and three of
  the full ✱9 file, only after Lean's binder annotation `outParam` is removed from the generated ones
  (what is not proved about that: condition 4 below).

An untrusted program writes the derivations as proof terms, and Lean's kernel checks them.

| File | What it holds | Records | Declarations |
|---|---|---|---|
| the first subject (`FirstSubject`) | 195 of the 218 theorems of ✱1 to ✱5 on this project's list, with everything they use, `String` swapped for `Nat` | 378 | 399 |
| the first subject with `String` kept (`StringKept`) | the same 195, without the swap | 631 | 726 |
| the ✱9 file (`Star9`) | ✱9 without ✱9·31: 27 of its 28 propositions, with ✱9·31 absent in every form, `String` swapped for `Nat` | 237 | 361 |
| the full ✱9 file (`Star9Full`) | all 28 propositions of ✱9: ✱9·31 only under the definitions as printed, the other 27 for every [reading of ✱9](../docs/progress.md#the-files-and-the-older-theorems-about-them), with everything they use, `String` swapped for `Nat` | 502 | 657 |

(A record is one entry of the file: a definition, a theorem, or an inductive type with its
constructors and recursor, which together count as several declarations. "The ✱9 file" always means the one
without ✱9·31. The two ✱9 files number their atoms differently, so neither is a part of the other.)

**What this is not, and the conditions, which matter as much as the result:**

1. **It does not say that the proved core accepts a file.** That is not proved in Lean. What is
   proved is what that acceptance was used for. Since version 0.9.3 the proved core accepts all four files, by running it; version 0.7.0
   did not accept the full ✱9 file ([below](#the-full-9-file-and-why-it-could-be-done)). It is not about the checker in
   [`checker/`](../checker/README.md) either: this project has no soundness proof of it.
2. **Coverage is limited, as in `bounded-fragment/`** (this and the numbers here are of the older theorems; for `…_good` see [below](#the-four-files-in-full)). Constants with level parameters are covered only at listed level
   values: 17 at 32 entries (each a constant with its level values), 165 at 244, 103 at 197 and 204 at 332, in the table's order. At any other
   values nothing is said. The statements that nothing proves `False` are only about closed terms
   whose sorts are below 3 and whose constants occur at the listed values.
3. **It is a model, not a derivation** in Principia's system. It says nothing about plain ZF
   (for the first subject, [`zf-stages/`](../zf-stages/README.md) starts from weaker, ZF-style axioms stated in Lean),
   and not that Lean, or con-leche's fragment in general, is consistent.
4. **The agreement of inductive types is on named fields.** The type record's `numIndices` is
   compared with nothing, as in Lean's own kernel. In the `String`-kept file the recursors of six
   of the 41 blocks (`HPow`, `HAdd`, `HMod`, `HSub`, `HMul`, `HDiv`) agree only after Lean's binder
   annotation `outParam` is removed from the generated ones, and in the full ✱9 file those of three
   of the 45 (`HAdd`, `Membership`, `HAppend`). That `outParam` is stored as the
   identity is proved. That the file's own recursor type is definitionally equal to the
   stored one is not.
5. **✱1 to ✱5 are not covered whole.** The 23 theorems left out are those whose proofs reach the
   formalization's hypothesis rule: 22 numbered propositions of ✱4 and ✱5, and one schema.
6. **✱9·31 is covered only under the printed definitions of "or",** with or without an added rule. Under the formalization's
   two other definitions of "or" it is not in any of the files.
7. **The rules are con-leche's,** from the unchanged copy at its commit `4d39834` that this
   repository holds, and the model goes through this project's edited copy of con-leche's proofs.
   con-leche's authors do not maintain either copy and have not endorsed this use.

**What stays outside Lean:**

- *Each Lean term is the reading of its file.* The four files are not in this repository. The terms
  (`bounded-fragment/link/BoundedFragmentLink/*/Decls.lean`) were compared with them by
  regeneration, a round trip and a sha256.
- *How the files were made.* They are cut from the compiled Lean code of the Principia
  formalization; for all but the `String`-kept one, `String` was then replaced by `Nat`. That a file holds the
  propositions named here, at the formalization's own statements, rests on that; for ✱9·31 the statement stored is also written out in
  Lean ([below](#the-full-9-file-and-why-it-could-be-done)). That the content does not
  depend on what an atom is, is an argument that no machine checked.
- *What the reader rewrites.* Each projection became an application of the structure's
  recursor (2, 46, 73 and 142 of them, in the table's order), and each number literal a term. That these mean
  what they replace is not part of these theorems. For `verify`, [milestone EF5](../docs/progress.md#a-yes-is-about-the-bytes-of-the-file) proves the literal values and, at covered levels in the specified declaration parts, the field value or that the term is a proof.
  ([bounded-fragment/README.md](../bounded-fragment/README.md#the-bytes-of-a-file))
- *Lean's kernel,* and the three standard axioms `propext`, `Classical.choice` and `Quot.sound`.
  A second checker, nanoda, accepted the two facts above for each file with everything they
  depend on. It was not run on the 19 theorems, nor on the seven about the full ✱9 file, nor on the five new ones, so not on
  the two theorems that `outParam` is stored as the identity.

## What is proved

The two facts, for the first subject (`link/KernelAcceptanceLink/FirstSubjectAccepted.lean`; the
other three files have the same form, in `StringKeptAccepted.lean`, `Star9Accepted.lean` and `Star9FullAccepted.lean`):

```lean
theorem firstSubject_checks (o : Fragment.LevelOracle) :
    @Fragment.Checks o Fragment.Env.empty
      (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted)

theorem firstSubject_blocks :
    ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ FirstSubject.decls →
      ∃ S, ProvedCore.specOfE types ctors recs = .ok S ∧
        ProvedCore.BlockMatches types ctors recs S
```

A `LevelOracle` is any correct way to decide when two universe levels are equal or ordered.

Read the two theorems as a pair. The first alone would not notice an inductive type whose description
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

### The full ✱9 file, and why it could be done

Seven theorems (`link/KernelAcceptanceLink/Star9Full.lean`), named `star9Full_…_proved`. Six are those the ✱9 file has in the table: the
model, the same with closed constants covered outright, and the four about `False`. The seventh is
`…_annotations_identity`, which the `String`-kept file has: three types here have an annotation removed, and the ✱9 file has none. Each is its
namesake for that other file with the list of declarations and the list of level values
replaced, and nothing else changed; a test compares them. No fact about a program is assumed. The two
model theorems use both facts above, the four about `False` use `…_checks` alone, and `…_annotations_identity` uses neither: it is
one separate evaluation by Lean's kernel.

What the file stores as ✱9·31 is a theorem of its own, `star9Full_stores_9_31`
(`bounded-fragment/link/BoundedFragmentLink/Star9FullCensus.lean`): the constant
`PM.F9.f9_31_printed`, at the statement written out there. For every `V` (the domain of each type), `S` (the system), type `τ` and
function `φ`, with `printed` the reading with the definitions as printed and no added rule, it is

`Thm9 S printed (printed.imp (printed.or (Ex φ) (Ex φ)) (Ex φ))`

that is `((∃x)φx ∨ (∃x)φx) ⊃ (∃x)φx`. The file also holds `f9_31_printed_any`, from which its proof takes it: the same with any of the
formalization's added rules.

The proof is the formalization's own; its source says that it takes another way than Principia's printed one, under these definitions.
It needs one propositional tautology in four letters, and Lean's proof of that evaluates a truth table
(`PM.F9.Star9_31Printed.tautF_thm`). On that lemma the proved core of that time ran out of its work budget at every budget tried:
version 0.6.0 at 2,000,000,000 and 20,000,000,000 steps, version 0.7.0 at 200,000,000. (The rebuilt core of release 0.16.0 remembers what it has worked out, and accepts the file at 20,000,000.) The program here writes each step of
a derivation once and refers to it wherever it is needed again. The lemma's derivation has
22,236 distinct reduction steps. Written out with no step shared it would have 66,201,080. Both numbers were counted on the
derivation checked here, by a Lean program that is not published. Why the older core ran out of its budget was not measured.

### The four files in full

| Theorem (`link/KernelAcceptanceLink/…Good.lean`) | The file |
|---|---|
| `firstSubject_good` | the first subject |
| `stringKept_good` | the first subject with `String` kept |
| `star9_good` | the ✱9 file |
| `star9Full_good` | the full ✱9 file |

Each is `Good 3 ZFSet.{3} <file>.decls`, what a yes of `proved-core verify` at the bound 3 gives for any file, here with no program: no hypothesis, and
`ProvedCore.run` is not among the constants the proofs use. What `Good` says is on the
[progress page](../docs/progress.md#one-theorem-for-every-file), clause by clause in
[`bounded-fragment/`](../bounded-fragment/README.md#every-file). Each is proved by `good_of_checks` from the two facts above, the check
of the file's level list, and one or two more evaluations by Lean's kernel.

An example of use: `star9Full_no_proof_of_zero_eq_one`, for the full ✱9 file. No closed term within the bound proves `0 = 1`, written with the file's own `Eq`, `Nat.zero` and
`Nat.succ`. (`0 = 0`, written the same way, does have such a proof: `GoodStar9Full.lean`.)

Two controls. For the full ✱9 file with one theorem's statement altered to `0 = 1`, `Good` is proved false (`altered_not_good`, in the same test file). And Lean's kernel refuses
each of the four proofs for the list with one declaration altered (`MustFail/Good….lean`); that shows only that the proof is about that very list, since a harmless
change would be refused too.

What this adds to the older theorems: the model covers a constant at every choice of level values at which it, and everything it is built
from, uses only sorts below 3, not at those of a list; and more false statements are excluded than `False`, false equations such as `0 = 1` among them. Which ones, and under which
conditions, is in the full statement on the progress page.

What remains:

- What the full statement leaves open stays open here ([what a yes does not say](../docs/progress.md#one-theorem-for-every-file)). The bound is 3. Some constants reach
  `Sort 3` already at level values 0 and 1 (`List.below` is one).
- **`firstSubject_good` says less than it seems to.** That file has no type without constructors and no `Eq`, so of the false statements only
  `∀ p : Prop, p` and equations written `∀ P : A → Prop, P a → P b` concern it.
- Everything in conditions 1 and 3 to 7 above, and everything that stays outside Lean, holds here too.

### The older theorems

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
statement of `…_annotations_identity`; the functions that the statements name (`specOfE`,
`toDecls`, the generated block); and, for `star9Full_stores_9_31`, what the file's environment stores under two names.

## What was measured

The figures are entered by hand from the logs of this project's runs, in throwaway Linux
containers; the logs and the script that ran them are not published. All runs are of 2026-12-22, but the last three, one of 2026-12-23 and two of 2026-12-24; controls are among the checks, and all passed.

- *Two runs with proved-core 0.7.0*, before the theorems named `…_good` were there: one on the first three files, with link 0.4.3 of `bounded-fragment/`
  (68 checks), and one on the full ✱9 file, with link 0.4.4 (24 checks). The table, nanoda's answers, and the replay of the modules of the two facts are of these runs.
- *One run on the published copy of release 0.14.0*, the same checks on all four files together: 90 checks.
- *One run on the published copy of release 0.15.0* (link 0.5.1, with link 0.6.2 of `bounded-fragment/`), all four files, the theorems named `…_good`
  among them: 102 checks. nanoda, and the replay of the modules of the two facts, were not part of it.
- *The same run again on the published copies of release 0.17.0 and of this release*, over the versions of `proved-core/` and `bounded-fragment/` there (in this release `proved-core` 0.14.3 and link 0.12.1): 102 checks each. Nothing in this directory changed in them but this page.

| | First subject | `String` kept | ✱9 file | Full ✱9 file |
|---|---|---|---|---|
| Records Lean's kernel accepted | 378 of 378 | 631 of 631 | 237 of 237 | 502 of 502 |
| Processor time, peak memory | 111 s with the modules it builds on, 1.3 GB | 29 s, 1.6 GB | 403 s, 4.6 GB | 633 s, 6.8 GB |
| Compiled file | 39 MB | 75 MB | 606 MB | 912 MB |
| nanoda (`0da9f98`) on the exported facts | 14,357 declarations accepted | 21,278 accepted | 15,673 accepted | 24,279 accepted |

- **Same statements.** For the full ✱9 file, the two facts, the seven theorems and one more (`star9Full_closed_iff`) are
  each compared with the statement about the other file, as described above. For each of the 19 pairs a Lean program removes `budget` and `h` from the old
  statement and compares the rest with the new one, binder names (without the marks Lean adds to unnamed
  ones) and kinds included. Its
  controls (a wrong pair, a statement against itself, 2 in place of 3) are reported as different. The controls for the full
  ✱9 file are other ones: each of the ten older statements with its lists not replaced, the seven statements that have a 3 with 2 in its place,
  and one wrong pair. All are reported as different.
- **What the proofs use.** Lean printed no axiom beyond the three standard ones for any of the 19, the seven,
  `star9Full_stores_9_31`, the two facts of each file or the four general theorems. A program that follows every constant that the 19,
  the seven, `star9Full_stores_9_31` and the two facts of each file use found no other axiom and no use of `ProvedCore.run`. Its controls: it finds
  `ProvedCore.run` in the old theorem, and in a theorem whose proof alone names it.
- **A wrong declaration is refused.** With one declaration of a file changed, the producer finds no
  derivation for it, and Lean's kernel refuses the file's own proof for the changed list. A
  producer made to lie was refused by the kernel in an earlier run (2026-12-22), not repeated in these. The tautology that
  ✱9·31 needs, with half of its last line removed so that it is no tautology, is refused by the producer too.
- **Replayed.** Lean's `leanchecker` re-checked the module of each file and the 74 modules it imports
  besides Lean's own, one process per module. In an earlier run on the first subject, its own
  module passed, and one process for the 73 modules it then imported crashed (exit 139) at each of the five
  settings tried; we do not know why. It was not run on the modules that hold the 19 theorems or the seven.
- **The four theorems `…_good`** (in the run on the published copy of this release). A Lean program finds that the statement of each is `Good 3 ZFSet.{3}` of that file's list, with no hypothesis, and
  that it is another one with 2 in place of 3, or with another file's list. Lean printed the three standard axioms only for the four and for
  `star9Full_no_proof_of_zero_eq_one`, and following every constant found no use of `ProvedCore.run`. The check of each file's level list, and the check that
  every constant is in it at level values 0, were also evaluated alone, and pass. The first fails at the bound 1, the second with the list's first pair taken out.
  `leanchecker` re-checked the four modules.
- **nanoda can say no.** Given the same export with the proof of one fact in place of the other's,
  it stops with a type error.
- **The 28 propositions by name.** A text search finds each of the formalization's 28 names once, as a theorem, in the full ✱9 file's
  `Decls.lean`, and all of them but `PM.F9.f9_31_printed` in the ✱9 file's. In the full file the other 27 each take the reading as a variable.
- **The full ✱9 file's list of level values**: at bound 3 the check of the list passes; at bound 2, and with one needed
  entry removed, it fails.
- **The tie to the files**: in these runs each `Decls.lean` was generated again from its file and came out byte for
  byte the same, with the round trip and the file's sha256, and so did the full ✱9 file's list of level values. The rest of the tie is in the run of
  [bounded-fragment/README.md](../bounded-fragment/README.md#what-was-measured).
- **Same code as the work copy**: the published files equal the project's own copy with comments
  removed.

## Building

What a reader can rebuild is everything from the terms `Decls.lean` on: the derivations, the two
facts, the theorems and the tests below. What cannot be rebuilt from this repository is the terms
themselves, because the files they were read from are not in it. The export for nanoda, the replay and
the comparison of the terms with the files are done by this project's build script, which is not published.

The toolchain is the one named in [`lean-toolchain`](lean-toolchain) (Lean 4.36.0; install with
[elan](https://github.com/leanprover/elan)). In this directory, which needs only `../proved-core/`
and the copy of con-leche's fragment in it:

```sh
lake build                                     # the rule lemmas and the producer
```

The link package also needs Mathlib at commit `fc4f59e` (tag `v4.36.0`, fetched by Lake), and
`../bounded-fragment/`, `../bounded-chain/` and `../proved-core/` by path. The two ✱9 files are heavy: the
module of the ✱9 file took 6 to 11 minutes of processor time in our runs, and 5 to 6 GB of memory; that of the full ✱9
file 9 to 11 minutes and 7 to 8 GB. Lake may build both at once: our
run of the commands below used up to 11 GB. In `link/`:

```sh
lake build                                     # the two facts of each file, the general theorems, the theorems about the files
lake build KernelAcceptanceLinkTests           # the comparison of the statements, the axioms, what the proofs use
lake env lean -s 900000 MustFail/WrongDeclaration.lean        # must fail: the producer finds no derivation
lake env lean -s 900000 MustFail/WrongDeclarationKernel.lean  # must fail: the kernel refuses the proof
lake env lean -s 900000 MustFail/GoodFirstSubjectWrongDeclaration.lean  # must fail: the same for `firstSubject_good`
```

In our run, after the commands of `proved-core/bridge-mathlib/`, `bounded-chain/` and `bounded-fragment/`, `lake build` in
`link/` built no Mathlib module from source: Mathlib's prebuilt cache was used. The
commands were run as typed on a fresh copy of the published files on 2026-12-24, after those: each came out as its
comment says. On a machine with other work running and 8 processor threads, the first
command in `link/` took 19 minutes and the second 6. The three `MustFail/` files of each of the other three
files work the same way; the build script runs them, and two are heavy too: `MustFail/Star9WrongDeclaration.lean`,
4 to 5 minutes of processor time and about 3 GB, and `MustFail/Star9FullWrongDeclaration.lean`, about 7 minutes and up to 5 GB.

The comments of the published files were rewritten from the project's work copy; the code is the same
(*What was measured*).

## Licence

MIT OR Apache-2.0, at your option, as all material written for this project (the repository
README's *Licence* section), except `link/KernelAcceptanceLink/General.lean`, which is under Apache-2.0 only: one step of a
proof in it is that of con-leche's `no_empty_prop_inhabitant`, modified, as its header says. The rules it builds on are con-leche's, imported from the unchanged
copy, which is under Apache-2.0. This project is not affiliated with or endorsed by con-leche's authors.
