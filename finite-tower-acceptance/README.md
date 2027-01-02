# A copy of 195 theorems of ✱1 to ✱5 within five levels of Lean's types (alpha)

[&larr; back to the README](../README.md)

**ALPHA: work in progress, published as it stands.** Version 0.3.1 of a Lean development, over [`finite-tower/`](../finite-tower/README.md), which has the rules and the theorem. Here are three
files of the [Principia formalization](https://github.com/willmcginnis/principia-mathematica-lean), and the programs that write the proofs about them. It is milestone FT2 of [docs/progress.md](../docs/progress.md#milestones).

**The result.** The rules, and what it gives to pass them, are in [`finite-tower/`](../finite-tower/README.md). The subject is the small file of this record, its *first subject*.

> - **The file.** The first subject with Lean's strings kept has 195 theorems of ✱1 to ✱5 and everything they use, 631 declaration records. **A copy of it, with other numbers in its sorts, passes these rules within 5 levels,** so the copy has a model in six levels of sets above the numbers. In the copy 12 records stand twice. Of the file itself only this follows here: no theorem in it states `∀ p : Prop, p` or `False`.
> - **With Lean's own numbers,** and strings read as numbers, 192 of the 195 theorems with what they use, 364 records, pass within 2 levels; there the model is of the file itself.

**The levels here are those of Lean's types** (`Prop`, `Type`, `Type 1`, …), not the orders of Principia's ramified theory of types. **Nothing here is about the logic of the printed book, or about its orders.** The
tower is one of simple types, with all sets at each level.

**Who has checked it.** Lean's kernel checks every proof, `leanchecker` gave it each module a second time, and nanoda, a kernel that others wrote in Rust, accepts the 15 theorems that the table names with everything they use. An AI reviewer read the statements, and compared the lists with the files by a program of its own; no logician and no set theorist has read them. Corrections, issues and pull requests are welcome.

## What is proved

| Module in `FiniteTowerAcceptanceFiles/` | The file | Accepted within | Theorems |
|---|---|---|---|
| `Star1To5Strings.lean` | the first subject with strings kept: 631 declaration records, all 195 theorems | 5 levels, as a copy with other numbers in its sorts (643 records, since 12 stand twice) | `relabels`, `accepted`, `model`, `all_read`, `not_every_proposition`, `no_proof_of_False` |
| `Star1To5Numbers.lean` | the first subject, strings read as numbers: 378 records, all 195 theorems | 5 levels, as a copy with other numbers in its sorts (378 records) | the same but for `no_proof_of_False`: this file has no `False` |
| `Star1To5.lean` | 364 of these 378, with 192 of the 195 theorems, **with Lean's own numbers** in its sorts | 2 levels | `accepted`, `model`, `model_and_theorems`, `all_read` |

(A record is one entry of the file: a definition, a theorem, or an inductive type with its constructors and its recursor.)

`relabels`, `accepted` and `model` carry the weight.

- **`relabels`**: each declaration of the copy is one of the file with other numbers in its sorts, a copy for one choice of numbers, and each declaration of the file has a copy. One map takes each name of the copy back to one name of the file. `Prop` stays `Prop`. The
  types of binders, the applications and the proofs stay (`Relabels`, [`finite-tower/FiniteTower/Relabel.lean`](../finite-tower/FiniteTower/Relabel.lean)).
- **`accepted`**: the copy passes the rules (`TowerChecks 5 …`), for every correct way to decide which of two levels is higher. The list `elims` in each module names the recursors that eliminate into any sort, with the numbers of the sorts for which each is checked. The model is proved at these numbers, and a use at any other is refused.
- **`model`**: the copy has a model in the tower, and the value of each theorem is a member of what its statement denotes. For `Star1To5.lean` there is no copy: `accepted` and `model` are about the file itself, within 2 levels and with three levels of sets; there `model_and_theorems` has the part about the theorems.
- **`all_read`**: the list has as many declarations as the file has records, so none was dropped.
- **`not_every_proposition`, `no_proof_of_False`**: said of the file itself, not of the copy, and of statements as they are written. For one given list this can also be seen by going through the statements of its theorems (242 in the file with strings, 47 of them of Lean's library). That the rules exclude such a theorem in *any*
  accepted file is what `finite-tower/` proves.

## What this is not, and the conditions

1. **Nothing about the logic of the book.** What the same 364 records become inside a fixed-type fragment of Principia's logic is [another result](../pm-ramified-interpretation/README.md), by other means.
2. **Nothing about ✱9 and later,** nor about any release of the formalization. The file is from an older commit of it, `6b95af9`.
3. **Not that the file passes Lean's own rules.** `relabels` asks of the numbers in the file's sorts only which of them are 0; at a use of a declaration, the file's numbers have to be those of the copy that is used, but for the number into which a recursor eliminates, of which again only whether it is 0 is asked. A file that Lean refuses for its numbers can have an accepted copy. (That this file passes con-leche's rules is [milestone BF4](../kernel-acceptance/README.md).)
4. **What `relabels` leaves open:** the names in the copy, the order, and that a copy's numbers are ones at which the declaration is used. In these two copies the names are the same but for `@2`, and the order is kept; a program found that, and it is not proved.
5. **The recursors are con-leche's, built from the inductive types.** What the file itself writes as a recursor's type and rules is not used; the recursor that is built is checked and has the model. A reviewer's program, which is not published, compared the two once, for these files. They are equal, but in six types of the file with strings (`HPow`, `HAdd`, `HMod`, `HSub`, `HMul`, `HDiv`)
   only after Lean's binder annotation `outParam` is removed.
6. **That fewer levels would not do is not shown.** 2 and 5 are enough.
7. **About lists of declarations in Lean, not about the bytes of files.** `#read_file` makes the lists while Lean builds, with the reader of [`proved-core/`](../proved-core/README.md). That a list says what its file says is not proved. The reader writes projections and literals out as what they stand for.
8. **That the 364 records are records of the first subject** was compared by a program, one by one, and is not proved. For the two copies nothing of this kind has to be trusted: `relabels` ties them to the file.
9. `accepted` here does not give a yes of `proved-core verify`, nor the other way round ([why](../finite-tower/README.md#what-this-is-not-and-the-conditions)).

**Choice.** The files declare no axiom, so no theorem in them uses the axiom of choice. The proofs *about* them, which are in Lean, use Lean's three axioms, `Classical.choice` among them.

**Trusted:** Lean's kernel, with its three axioms; the reader, as said under 7; and that the definitions in `finite-tower/` say what its page says.

## How it is made

A program found numbers for the sorts and wrote the copies. It is not published, and nobody has to trust it: `#tower_copies` writes the proof of `relabels` and `#tower_accept` the proof of `accepted` while Lean builds, and Lean's kernel checks every step that they write.

`FiniteTowerAcceptance/Rules.lean` and `RulesBlock.lean` hold the lemmas that these proofs use; `Produce.lean` and `Run.lean` the program that writes the proof of `accepted`; `Copied.lean`, `Copy.lean` and `CopyRules.lean` the one for the copies. Much is [`kernel-acceptance/`](../kernel-acceptance/README.md)
carried over to these rules. `FiniteTowerAcceptanceTests/` has small files, and among them some that have to be refused: by the program or, when it is made to lie, by Lean's kernel.

## What was measured

This is from a run of the published files, with the commands below as typed, in a throwaway Linux container on a shared machine (Intel Core i9-13900H), with 8 threads. Every check passed.

- **Building** the lemmas and the programs took under a minute and a half, with `kernel-acceptance/` and what it needs of `proved-core/`; the three files took a little over a minute. The largest process used 1.6 GB.
- **Every declaration has a derivation:** 643 of 643, 378 of 378 and 364 of 364, in the table's order.
- **Axioms.** For each of the 15 theorems of the table Lean printed `propext`, `Classical.choice` and `Quot.sound` and no other axiom.
- **Replayed.** Lean's `leanchecker` checked all 18 modules of this package once more, a process for each. What they rest on in `kernel-acceptance/` and `proved-core/` was not replayed.
- **nanoda** accepts the theorems of each module with everything they use: 25,132, 17,747 and 14,576 declarations, in the table's order.
- **Controls:** the small files that have to be refused were refused, each for the reason written beside it.

## Building

The toolchain is the one named in [`lean-toolchain`](lean-toolchain) (Lean 4.36.0; install with [elan](https://github.com/leanprover/elan)). In this directory, which needs `../finite-tower/`, `../kernel-acceptance/` and `../proved-core/` by path, and not Mathlib:

```sh
(cd files && xz -dkf *.ndjson.xz && sha256sum -c SHA256SUMS)   # unpack the six files
lake build                                                     # the lemmas and the programs
lake build FiniteTowerAcceptanceTests.Small FiniteTowerAcceptanceTests.Copies FiniteTowerAcceptanceTests.Star2 FiniteTowerAcceptanceTests.Star2Copy  # the small files and the controls
lake build FiniteTowerAcceptanceFiles                          # the three files; prints the axioms of the 15 theorems
lake build FiniteTowerAcceptanceTests.AllThree                 # the three together
./check_again.sh "$NANODA"                                     # builds finite-tower/ whole; leanchecker and nanoda on both
```

`NANODA` is the absolute path of `nanoda_bin`, which `cargo build --release` makes in a copy of [nanoda](https://github.com/ammkrn/nanoda_lib); here it is commit `7aa17cf`. `leanchecker` and `leanexport`, which the script calls, come with Lean.

The names and the comments of the published files were changed from the project's work copy, and the paths of the files that they read; the rest of the code is the same.

## Licence

MIT OR Apache-2.0, at your option, as the header of each Lean module says, but for the packed files in [`files/`](files), which hold text of Lean's library and are under Apache-2.0 only ([`NOTICE.txt`](files/NOTICE.txt)). This project is not affiliated with or endorsed by con-leche's authors.
