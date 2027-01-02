# Theorems about seven files, with no acceptance condition (alpha)

[&larr; back to the README](../README.md)

**ALPHA: work in progress, published as it stands.** Version 0.5.0 of a Lean development,
with its link package `link/` 0.7.0. The theorems of
[`bounded-fragment/`](../bounded-fragment/README.md) about three files assume that the
proved core's checking function accepts the file's declarations, which was established by running
the compiled program, outside Lean. Here each of those 19 theorems is proved again without that assumption and with nothing
else changed. **Since release 0.14.0 there is a fourth file, with all 28 propositions of ✱9**
(✱9·31 only under the definitions as printed), and seven theorems of the same kind about it.
When they were proved, the proved core did not accept that file, so those seven have no older version with the assumption. (Since release 0.16.0 it does.)
**Since release 0.15.0 the whole statement of milestone EF1's theorem for every file is proved of each of the four, with no hypothesis**
([below](#the-four-files-in-full)). The older theorems by themselves do not exclude a false equation such as `0 = 1`
([why](../docs/progress.md#what-the-older-theorems-leave-open)); the new statement does, for the equations it names.
**Since release 0.19.0 its points 1 to 4 are proved of two chapters of the Principia formalization as well**, ✱2 and ✱54 of its release 11.0.0 ([below](#two-chapters-of-the-principia-formalization)).
**Since release 0.22.0 they are proved of one file with all 3,090 numbered propositions that its release 16.0.0 proves** ([below](#all-numbered-propositions-of-one-release)).

Where this page speaks of a yes of `proved-core verify`, it is one by con-leche's rules, not the [second kind](../docs/progress.md#a-second-kind-of-yes-structure-eta).

What follows, up to that section, is about the four older files. In the assumption's place stand theorems, proved for each file:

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
   did not accept the full ✱9 file ([below](#the-full-9-file-and-why-it-could-be-done)). It is not about the older program in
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

- *Each Lean term is the reading of its file.* Two of the four files, the first subject with and without `String`, are [in this repository](../finite-tower-acceptance/files/NOTICE.txt) since release 0.27.0; the two ✱9 files are not. The terms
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
  depend on, as proved in the releases before 0.19.0; it was not given the proofs that the changed program writes now. It was not run on the 19 theorems, nor on the seven about the full ✱9 file, nor on the five new ones, so not on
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

### Two chapters of the Principia formalization

| Theorem (`link/KernelAcceptanceLink/`) | The file | Declaration records | Bound |
|---|---|---|---|
| `pstar2_good`, `pstar2_good_zf` (`PStar2Good.lean`) | the 67 propositions of ✱2 that the formalization has, with everything they use | 401 | 3 |
| `pstar54_good`, `pstar54_good_zf` (`PStar54Good.lean`) | the 32 propositions of ✱54, with everything they use | 1,236 | 4 |

```lean
theorem pstar54_good_zf : GoodWith [] 4 ZFSet.{4} (PStar54.decls.map Rec.decl)
```

**What Lean's kernel accepts is the proof that these declarations pass con-leche's rules, with all that follows from it.** The statement in words, what is still trusted, and what it does not say are on the
[progress page](../docs/progress.md#two-chapters-with-a-proof-that-leans-own-kernel-checked). `GoodWith` holds what a yes of `proved-core verify` says of a file's proofs, its model and false statements ([`bounded-fragment/`](../bounded-fragment/README.md#files-with-leans-own-axioms)); the empty list `[]` says that there is no axiom and
no quotient constant. `pstar2_good` and `pstar54_good` are the same for every set theory with [bounded-chain's](../bounded-chain/README.md) classes up to the bound.

- **The names.** `pstar2_propositions` and `pstar54_propositions`: the list has a theorem under each of the 67 and the 32 names. Names only: a list with another true statement under such a name, and a proof of it, would pass. The comparison with the export tells the two apart.
- **What qualifies it.** Each of the 32 propositions of ✱54 is stated under the formalization's hypothesis `PM.Reducibility`; none of the 67 of ✱2 is. A model is not a derivation in Principia's system.
- **The files** are in [`../subjects/principia-11.0.0-8d0f35b/`](../subjects/principia-11.0.0-8d0f35b/NOTICE.txt), two parts of the formalization's export, cut with [`lean_export_slice.py`](../principia-file/README.md). The reader of `proved-core/` wrote them as Lean definitions, `PStar2/Decls.lean` and `PStar54/Decls.lean` in `bounded-fragment/link/BoundedFragmentLink/`. It is not proved. It rewrites each projection as the
  type's recursor (45 places in ✱2, 97 in ✱54), and numbers and strings as terms (✱54 has four strings).
- **The declaration records themselves, given to Lean's kernel** (`link/Scripts/RecordsInKernel.lean`): it accepts all of the export's; of those that our reader wrote it refuses `LT.lt`, `LE.le`, `Pow.pow` and `NatPow.pow`, and in ✱54 `List.hasDecEq._f` too, for a universe level written in another way. Each was given on top of the export's own records. It finds every type, value, constructor, recursor and rule that the reader
  wrote equal to the export's. That is a check of the reader by another program, not a proof about it.
- **A small file with Lean's three axioms and the quotient constants** (`link/KernelAcceptanceLinkTests/WithAxioms.lean`): `em_good`, for Lean's own proof of the excluded middle, 81 declaration records, at the bound 4. And no file with the axiom `∀ p : Prop, p` passes, whatever its name (`no_false_axiom`).
- **Controls.** ✱2·12 and ✱54·43 with a changed statement or a changed proof get no proof; a wrong proof that the program was made to write is refused by Lean's kernel; each theorem is refused as a theorem about the altered list; and of the list in which ✱2·12, or ✱54·43, states `0 = 1` instead, the statement is proved false.
- **The bound 4 for ✱54.** With 3 in its place Lean's kernel refuses the check of the universe levels, for the level values that our search lists. That no other list would pass is not proved.

### All numbered propositions of one release

| Theorem (`link/KernelAcceptancePropositions/R16_0_0/Good.lean`) | What it says |
|---|---|
| `propositions_good`, `propositions_good_zf` | `GoodWith []`, at the bound 4, of the file with the 3,090 numbered propositions of volume I that release 16.0.0 of the formalization proves, with everything they use: 6,646 declaration records |
| `propositions_are_theorems` | the 3,091 names of these propositions are different, and each is the name of a theorem of that file |

The statement in words, **the premises that the propositions have**, what is still trusted, and what it does not say are on the
[progress page](../docs/progress.md#all-numbered-propositions-of-one-release-with-a-proof-that-leans-own-kernel-checked). As for the two chapters, what Lean's kernel accepts is the proof, and the theorem is about a list of declarations in Lean.

- **The file** is in [`../subjects/principia-16.0.0-b5cada2/`](../subjects/principia-16.0.0-b5cada2/NOTICE.txt), a part of the formalization's export, with the list of names (`propositions.roots`), the count of the premises (`premises.txt`) and the numbers of the file (`release.json`).
- **The list has no Lean source.** For the two chapters the declarations are written out in Lean. Here `Read.lean` makes them while Lean builds, by the reader of `proved-core/`, since the source would be too long. That reader is not proved. A program reads the export again and compares the two, record by record and term by term: that catches a changed file, not a reader that is wrong twice in the same way.
- **The declaration records themselves, given to Lean's kernel**: it accepts all 6,646 of the export's. Of those that our reader wrote it refuses five, `LT.lt`, `LE.le`, `Pow.pow`, `NatPow.pow` and `List.hasDecEq._f`, for a universe level written in another way. Of the 13,478 types, values, constructors, recursors and rules that the reader wrote, 12,984 have the structure of the export's, binder names and marks aside, and Lean's kernel finds the other 494 definitionally equal to the export's. Each record that the reader wrote was tried by itself, on top of the export's records.
- **How it is built.** One module writes out what is stored after each record; 77 modules check the records, each its part; 13 check the universe levels; one puts them together. They are not part of `lake build`. How to build them, and what it costs: [*Building*](#building).

### The older theorems

The theorems of `bounded-fragment/link/` about the three files stay as they are, with their assumption. So does
`qf_model`, about its small test file `QF`, which is not repeated here. The general
theorems there are about any list of declarations, so they keep a hypothesis; the versions in
`General.lean` ask that the list pass con-leche's checks, not that a program accept it.

## How it works

`#accept_subject` (`KernelAcceptance/Run.lean`) runs the producer (`KernelAcceptance/Produce.lean`) on the
declarations, in order. For each it writes a derivation by con-leche's rules `Infer`, `Red` and
`DefEq`, and hands it to Lean's kernel like any other theorem. The lemmas it uses
(the files `Rules….lean`, and `Link.lean`) give those rules in the form it uses, and
justify the computations it does on the way; each is proved. The producer is **not trusted**: a theorem holds
because Lean's kernel checked its proof, however the proof was found. For a larger file (`RunFile.lean`) one module writes out what each record adds, others prove their part of the records, and one puts the parts together: ✱54 is done so, in four parts.

The kernel does not run `ProvedCore.run`. It does evaluate some definitions of this project:
yes/no checks (among them the list of level values, that a name is new, the scope and shape of
an inductive type), each with a proved lemma that says what a yes means, except the one that is itself the
statement of `…_annotations_identity`; the functions that the statements name (`specOfE`,
`toDecls`, the generated block); and, for `star9Full_stores_9_31`, what the file's environment stores under two names.

## What was measured

The figures are entered by hand from the logs of this project's runs, in throwaway Linux
containers; the logs and the script that ran them are not published. Controls are among the checks, and all passed.

- *The run on the published copy of release 0.22.0* (over `proved-core` 0.18.0 and link 0.15.0 of `bounded-fragment/`): the four older files, 102 checks; then the two chapters, with nanoda and `leanchecker`, the small file with axioms and the controls, 56 checks. The Mathlib modules needed were built from source in it.
- *A run on the project's own copy of the code of release 0.19.0* (on another machine, with other work on it): the same parts but the older files that must fail to compile. The table is of this run.
- *The run on the file with all numbered propositions* (over `proved-core` 0.18.0), of the project's own copy: 34 checks. The published Lean files differ from that copy in comments only. Below it is called the propositions' run.
- *Runs over `proved-core` 0.19.0* (of the project's own copy; the code of this directory has not changed): the four older files, the two chapters with the same controls, and the propositions' run again, its 34 checks. All checks passed.
- *Two older runs*, with the older program that wrote the proofs: nanoda on the two facts of each older file, and the replay of their modules. They were not repeated on the proofs written now.

| | First subject | `String` kept | ✱9 file | Full ✱9 file | ✱2 | ✱54 |
|---|---|---|---|---|---|---|
| Records whose proof Lean's kernel accepted | 378 of 378 | 631 of 631 | 237 of 237 | 502 of 502 | 401 of 401 | 1,236 of 1,236 |
| The proof that they pass: processor time, memory of the largest process, compiled files | 9 s, 1.3 GB, 26 MB | 35 s, 1.6 GB, 55 MB | 188 s, 3.7 GB, 331 MB | 357 s, 4.2 GB, 529 MB | 17 s, 1.3 GB, 38 MB | 212 s, 2.2 GB, 567 MB |
| The universe levels and the theorem `…_good` | 8 s, 1.7 GB | 35 s, 2.5 GB | 32 s, 2.4 GB | 45 s, 3.6 GB | 37 s, 2.7 GB | 77 s, 3.4 GB |

(In the times the program that writes the proofs ran as compiled code. As a reader builds it, Lean interprets it, and it is slower: *Building*.)

- **nanoda on the chapters** (`7aa17cf`). The two theorems of each, `…_good_zf` and `…_propositions`, were exported with everything they use, Lean's library and Mathlib's part included, and nanoda accepted all of it: 20,977 declarations for ✱2 and 51,833 for ✱54, with Lean's three axioms allowed and no other. Controls: with one record's theorem given the statement of
  another it stops with a type error, and with `Quot.sound` not allowed it refuses the file.
- **The file with all numbered propositions** (the propositions' run). Lean's kernel accepted the proofs that its 6,646 declaration records pass. That took 58 minutes of processor time, with the program that writes the proofs as compiled code; the universe levels took 34 more. The largest process of the whole run needed 14.1 GB, when the theorems were written out for nanoda; the compiled files of the modules take 6.1 GB.
  - *nanoda* accepted `propositions_good_zf` and `propositions_are_theorems` with everything they use, 165,285 declarations, with Lean's three axioms allowed and no other. (These axioms are used in the proofs about the file. Its own declaration records have none.) Controls as for the chapters: with the statement of one theorem altered it stops with a type error, and with `Quot.sound` not allowed it refuses the export. (The line in which nanoda accepts also counts one pretty printer error, "Unable to print axioms". It counts one for the chapters too. That is no answer about a proof; the axioms were read from the export.)
  - *`leanchecker`* read each of the 98 modules again, and the last one also with everything it imports, from nothing.
  - *What the theorems use*: the three standard axioms, no other, and no use of `ProvedCore.run`.
  - *Controls*: ✱54·43 with the statement of ✱54·42, or with its proof altered, gets no proof; a program made to lie is refused by Lean's kernel; the theorem is refused as one about the altered list; and of the list in which ✱54·43 states `0 = 1`, `Good` is proved false at every bound.
  - The compiled proved core says yes to the file too, by con-leche's rules, at the usual work budget and at the bound 4. No theorem uses that.
- **`leanchecker` on the chapters.** Lean's own second check read each of their modules again, and `PStar54Good`, which has ✱2's in it, also with everything it imports, from nothing. It is Lean's kernel again, not another one, and it skips unsafe and partial constants.
- **Same statements.** For the full ✱9 file, the two facts, the seven theorems and one more (`star9Full_closed_iff`) are
  each compared with the statement about the other file, as described above. For each of the 19 pairs a Lean program removes `budget` and `h` from the old
  statement and compares the rest with the new one, binder names (without the marks Lean adds to unnamed
  ones) and kinds included. Its
  controls (a wrong pair, a statement against itself, 2 in place of 3) are reported as different. The controls for the full
  ✱9 file are other ones: each of the ten older statements with its lists not replaced, the seven statements that have a 3 with 2 in its place,
  and one wrong pair. All are reported as different.
- **What the proofs use.** Lean printed no axiom beyond the three standard ones for any of the 19, the seven,
  `star9Full_stores_9_31`, the two facts of each older file, the four general theorems or the theorems about the chapters. A program that follows every constant that the 19,
  the seven, `star9Full_stores_9_31`, the two facts of each older file and the theorems about the chapters use found no other axiom and no use of `ProvedCore.run`. Its controls: it finds
  `ProvedCore.run` in the old theorem, and in a theorem whose proof alone names it.
- **A wrong declaration is refused.** With one declaration of a file changed, the producer finds no
  derivation for it, and Lean's kernel refuses the file's own proof for the changed list. A
  producer made to lie is refused by the kernel. The tautology that
  ✱9·31 needs, with half of its last line removed so that it is no tautology, was refused by the older producer too.
- **The older files, replayed** (from the two older runs). `leanchecker` re-checked the module of each file and the 74 modules it then imported
  besides Lean's own, one process per module. In an earlier run on the first subject, its own
  module passed, and one process for the 73 modules it then imported crashed (exit 139) at each of the five
  settings tried; we do not know why. It was not run on the modules that hold the 19 theorems or the seven.
- **The four theorems `…_good` about the older files** (in the run on the published copy of release 0.22.0). A Lean program finds that the statement of each is `Good 3 ZFSet.{3}` of that file's list, with no hypothesis, and
  that it is another one with 2 in place of 3, or with another file's list. Lean printed the three standard axioms only for the four and for
  `star9Full_no_proof_of_zero_eq_one`, and following every constant found no use of `ProvedCore.run`. The check of each file's level list, and the check that
  every constant is in it at level values 0, were also evaluated alone, and pass. The first fails at the bound 1, the second with the list's first pair taken out.
  `leanchecker` re-checked the four modules.
- **nanoda on the older files** (`0da9f98`, from the two older runs, of the proofs of then) accepted the two facts of each with all they use, 14,357, 21,278, 15,673 and 24,279 declarations in the table's order. Given the same export with the proof of one fact in place of the other's,
  it stopped with a type error.
- **The 28 propositions by name.** A text search finds each of the formalization's 28 names once, as a theorem, in the full ✱9 file's
  `Decls.lean`, and all of them but `PM.F9.f9_31_printed` in the ✱9 file's. In the full file the other 27 each take the reading as a variable.
- **The full ✱9 file's list of level values**: at bound 3 the check of the list passes; at bound 2, and with one needed
  entry removed, it fails.
- **The tie to the files**: in these runs each `Decls.lean` was generated again from its file and came out byte for
  byte the same, with the file's sha256, for the four older files with the round trip too; and so did the lists of level values of the full ✱9 file and of ✱2. The rest of the tie is in the run of
  [bounded-fragment/README.md](../bounded-fragment/README.md#what-was-measured).
- **Same code as the work copy**: the published files equal the project's own copy with comments
  removed.

## Building

What a reader can rebuild is everything from the terms `Decls.lean` on: the derivations, the
theorems and the tests below. For the two ✱9 files the terms themselves cannot be rebuilt, because the files they were read from are not in this repository. The files of the first subject, with and without `String`, [are](../finite-tower-acceptance/files/NOTICE.txt) since release 0.27.0, and the programs that wrote their terms are in [`bounded-fragment/link/`](../bounded-fragment/README.md); nobody has run these on the published copy of the files yet. The files of the two chapters, and the one with the numbered propositions of release 16.0.0, are [in `subjects/`](../subjects/principia-16.0.0-b5cada2/NOTICE.txt). The exports for nanoda, the replays and
the comparison of the terms with the files are done by this project's build script, which is not published.

The toolchain is the one named in [`lean-toolchain`](lean-toolchain) (Lean 4.36.0; install with
[elan](https://github.com/leanprover/elan)). In this directory, which needs only `../proved-core/`
and the copy of con-leche's fragment in it:

```sh
lake build                                     # the rule lemmas and the producer
```

The link package also needs Mathlib at commit `fc4f59e` (tag `v4.36.0`, fetched by Lake), and
`../bounded-fragment/`, `../bounded-chain/` and `../proved-core/` by path. The first command below is long, most of all for the two ✱9 files and ✱54: in our run, on a shared machine and with 8 processor threads, it took 17 minutes by the clock and 23 of processor time, with at most 4.2 GB in one process and some 10 GB in all; the second command took 5 minutes. In `link/`:

```sh
lake build                                     # the two facts of each older file, the general theorems, the theorems about all six files
lake build KernelAcceptanceLinkTests           # the comparison of the statements, the axioms, what the proofs use, the controls, the small file with axioms
xz -dc ../../subjects/principia-11.0.0-8d0f35b/star2.ndjson.xz > .lake/star2.ndjson
xz -dc ../../subjects/principia-11.0.0-8d0f35b/star54.ndjson.xz > .lake/star54.ndjson
(cd .lake && sha256sum -c ../../../subjects/principia-11.0.0-8d0f35b/SHA256SUMS)
EXPORTS=.lake lake env lean Scripts/RecordsInKernel.lean      # the declaration records of the two chapters, given to Lean's kernel: names those that it refuses
lake env lean -s 900000 MustFail/WrongDeclaration.lean        # must fail: the producer finds no derivation
lake env lean -s 900000 MustFail/WrongDeclarationKernel.lean  # must fail: the kernel refuses the proof
lake env lean -s 900000 MustFail/GoodFirstSubjectWrongDeclaration.lean  # must fail: the same for `firstSubject_good`
```

In that run, after the commands of `bounded-fragment/`, no Mathlib module was built from source: Mathlib's prebuilt cache was used. The
commands were run as typed on a fresh copy of the published files: each came out as its
comment says. The three `MustFail/` files of each of the other three
older files work the same way; the build script runs them. Two are heavy too: `MustFail/Star9WrongDeclaration.lean`,
4 minutes of processor time and 2.3 GB, and `MustFail/Star9FullWrongDeclaration.lean`, 10 minutes and 3.1 GB.

The file with all numbered propositions is a library of its own, not part of `lake build`. The first block below, in `link/` too, unpacks the file and makes its first steps. In our run it took half an hour, on a fresh copy, fetching and building included:

```sh
xz -dkf ../../subjects/principia-16.0.0-b5cada2/propositions.ndjson.xz
(cd ../../subjects/principia-16.0.0-b5cada2 && sha256sum -c SHA256SUMS)
lake build KernelAcceptancePropositions.R16_0_0.Read     # the file, read into definitions
lake build KernelAcceptancePropositions.R16_0_0.Store    # what is stored after each declaration record
lake build KernelAcceptancePropositions.R16_0_0.Part040  # one of the 77 parts: its declaration records pass con-leche's rules
lake build KernelAcceptanceLinkTests.Altered KernelAcceptancePropositionsTests.Altering
PROPOSITIONS=../../subjects/principia-16.0.0-b5cada2/propositions.ndjson lake env lean KernelAcceptancePropositionsTests/R16_0_0/Records.lean  # the list against the file, read again; ✱54·43 altered
```

The second makes the theorems, and prints what they rest on. We ran both blocks as typed on a fresh copy of the published files: every line came out as its comment says. The machine was a shared Intel Xeon E5-1650 v4, with 8 processor threads for this. There the first command of the second block took 70 minutes by the clock and 2 hours 21 minutes of processor time, and the second 8 minutes. The largest process used 8.8 GB of memory, all together at most 9.6 GiB.

```sh
lake build KernelAcceptancePropositions.R16_0_0.Good       # all 77 parts, the levels, the theorems
lake build KernelAcceptancePropositionsTests.R16_0_0.Good  # the statements, the axioms, what the proofs use, the controls
```

The comments of the published files were rewritten from the project's work copy; the code is the same
(*What was measured*).

## Licence

MIT OR Apache-2.0, at your option, as all material written for this project (the repository
README's *Licence* section), except `link/KernelAcceptanceLink/General.lean`, which is under Apache-2.0 only: one step of a
proof in it is that of con-leche's `no_empty_prop_inhabitant`, modified, as its header says. The rules it builds on are con-leche's, imported from the unchanged
copy, which is under Apache-2.0. This project is not affiliated with or endorsed by con-leche's authors.
