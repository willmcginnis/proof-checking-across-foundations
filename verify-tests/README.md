# Tests of the command `proved-core verify` (alpha)

[&larr; back to the README](../README.md)

`proved-core verify FILE` ([`proved-core/`](../proved-core/README.md#the-command-verify)) says yes or no to a file in Lean's export
format. There are [two kinds of yes](../docs/progress.md#a-second-kind-of-yes-structure-eta). On this page a yes is one by con-leche's rules, but in the test `eta`, for six files of `opaque` and for four files of `arena`. A theorem says what it means; the theorem is about the function in Lean that gets the bytes of the file ([progress page](../docs/progress.md#a-yes-is-about-the-bytes-of-the-file)). The tests here are about the compiled program, which that
theorem does not cover. They show how it answers on a few files, and prove nothing.

`run.sh` needs bash, Python 3, `xz` and [elan](https://github.com/leanprover/elan). It builds `../proved-core/` and prints one line for each test.
In this directory:

```sh
bash run.sh
bash run.sh ARENA-DIR
```

| Test | What it does |
|---|---|
| `command` | checks with Lean twenty-four theorems about the command: that it gives the bytes of the file to the function the theorem is about, that exit code 0 is a yes of that function, of one of the two kinds, and that some lines of its answer are right |
| `levels` | 14 files written by `level_files.py`. Each but the last is correct; they reach universe levels 1 to 7, so the answers are yes at 3, yes at 4, or no. The last states `∀ p : Prop, p` with a wrong proof, and is rejected |
| `shapes` | 27 files written by `shape_files.py`: types without constructors, a true and a false equation, two constructors of a proposition proved equal (rightly, so the answer is yes), a type called `Eq` that is no equality and one of `Eq`'s shape under another name, an axiom that is not Lean's, an opaque constant (which gets a yes), missing or wrong headers, a file cut off at the end of a line |
| `propext` | 22 files written by `propext_files.py`: Lean's axiom `propext` as it should be; with another statement; over an `Iff` that is not Lean's; before what it speaks of; twice; under another name; marked unsafe; and `sorryAx` |
| `quot` | 68 files written by `quot_files.py`: Lean's quotient constants, `Quot.sound` and `Classical.choice`, right and wrong in the same ways; each of the 24 orders of the four quotient records (two get a yes); and theorems that use or take one of the two names that the program keeps for constants of its own |
| `library` | `lean-funext.ndjson` and `lean-em.ndjson`: function extensionality and the law of the excluded middle from Lean 4.34.1's own library, each with all it uses. Both get a yes that names the axioms used |
| `changes` | `axiom_mutants.py` makes a fixed set of changes in four files with a yes, at one place at a time: in an axiom, in a quotient constant, or in the types and rules of `Iff`, `Eq` and `Nonempty`. In 6,137 trials of single changes, counting repeated inputs, none got a yes. Eight produced malformed input (a kind of quotient record that does not exist), which says nothing about the check |
| `bytes` | `lean-em.ndjson` written otherwise in 59 ways: spaces, the order of keys, a record twice or out of order, a number left out, escapes, bytes at the end, a cut file. None gets a yes. 15 right copies get one, among them one that is cut off at the end of a line |
| `library-texts` | the two texts of Lean's library that a yes compares with are what `make_basis.py` makes from the exports beside it |
| `structures` | five files with a structure that has a recursive field, with right and with wrong records, or with a number over a `Nat.add` that is not Lean's |
| `literals` | eight files with numbers and strings: over constants that are not Lean's none gets a yes; over Lean's own, a wrong one is rejected and two right ones get a yes |
| `kernel` | 43 files that try what Lean's kernel does by a constant's name, or beyond con-leche's rules. `verify` and Lean's own kernel each answer as `kernel_files.py` says; the test names the files on which the two differ ([what is behind each](../docs/what-a-yes-rests-on.md#what-leans-kernel-does-by-itself)) |
| `leanchecker` | six files that `leanchecker`, Lean's program for export files, refuses, and four controls ([below](#files-that-leanchecker-refuses)): `verify` says yes to all ten |
| `names` | two files that `verify` declines because a constant that Lean's kernel knows by name is not Lean's own ([below](#files-with-names-of-their-own)) |
| `opaque` | 61 tests of opaque constants, right files and wrong ones, comparisons with `def` among them. `verify` and Lean's own kernel each answer as `opaque_files.py` says; the test names the files on which the two differ ([what a yes says of such a file](../docs/progress.md#opaque-constants)) |
| `eta` | two files with a yes with structure eta ([below](#two-files-with-a-yes-with-structure-eta)): the exit code, and the line that names what needs the rule |
| `beta` | `beta-right.ndjson` and `beta-wrong.ndjson` ([below](#a-right-and-a-wrong-file-for-beta)): `verify` and Lean's own kernel accept the first and refuse the second |
| `arena` | only with `ARENA-DIR`: none of the files under its `bad/` gets a yes, and at least one under its `good/` does. It prints one line for each file, with the exit code and, where it is no yes, the first line of the answer. The directory is con-leche's `tests/arena/lean-arena-tests.tar.gz`, at its commit `4d39834`, unpacked; those tests come from the [Lean Kernel Arena](https://github.com/leanprover/lean-kernel-arena) and are not copied here |
| `named` | only with `ARENA-DIR`: 27 of these files, by name, each with the answer written beside it in `run.sh`: a yes, a yes with structure eta, or no yes. Milestones K.1 to K.6 name most of them ([pass conditions](../docs/progress.md#milestones)) |

Exit code 0 means that every test passed. `propext_files.py` and `quot_files.py` also write `referees.tsv`: for each file, whether con-leche and nanoda accept it. `run.sh` does not
read that; this project's own test runs both programs on these 90 files, where they answer as written there, and on the two of `library`, which they accept ([`proved-core/README.md`](../proved-core/README.md#what-was-measured)).
Both accept some files that `verify` declines: in our tests nanoda accepted altered well-typed statements under permitted axiom names, and refused axioms marked unsafe. A longer test run of this project, with files that are not published, is described in
[`proved-core/README.md`](../proved-core/README.md#what-was-measured).

The files of `shapes`, `propext` and `quot` are not all written as lean4export writes; `run.sh` rewrites them first, with [`as_exporter.py`](../tools/verify-bytes/README.md). The programs that write the files of `bytes` to `kernel`, and of `opaque`, are in that directory too.

Both commands were run as typed on a fresh copy of the published files, with version 0.19.0 of the program, after the commands of `proved-core/`, and every test passed. That was before the tests `beta` and `named` were there; the second command was run again with them, by itself, and every test passed. Of the arena's 66
files under `bad/` none got a yes; of the 116 under `good/`, 95 did, 4 of these with structure eta. (With version 0.18.0 it was 94.) Of the other 21, five use an axiom that is not one of Lean's three, two have a nested type, two have a `Nat.add` that is not that of Lean's library, and
in twelve one declaration or one inductive type is declined; the test does not print why.

## Files that `leanchecker` refuses

A yes of `verify` does not say that Lean's own kernel would accept the file, each statement and each proof in it. `leanchecker --from-export` is the program for export files that comes with Lean: it hands a file's declarations to Lean's kernel, and then compares the file's recursors with those that the kernel has made itself. `verify` says yes to each of these six
files, at the bound 3, and `leanchecker` of Lean 4.36.0 refuses each. What a yes means holds of them too.

| File | What Lean refuses | Lean's kernel | Its control, which `verify` and `leanchecker` accept |
|---|---|---|---|
| `rs-rec-is-proj.ndjson` | the proof of a true theorem: it takes a projection for the recursor that gives the same field | refuses | `rs-right.ndjson`, the file without the theorem |
| `stmt-needs-rec-is-proj.ndjson` | the statement of a theorem, for the same reason | refuses | `stmt-control.ndjson`, with the projection in both places |
| `levels-max-imax.ndjson` | a definition, with two equal universe levels that are written differently | refuses | `levels-max-same.ndjson`, two levels that Lean finds equal |
| `name-quot-lift.ndjson` | a constant of the file's own called `Quot.lift`, and what uses it | accepts | `own-nat-foo.ndjson`, a constant called `Nat.foo` in that place |
| `rs-rec-level-name.ndjson` | a recursor's record, for another name of a level parameter | accepts | `rs-right.ndjson` |
| `all-recursor.ndjson` | a recursor's record, for a wrong list `all` | accepts | `rs-right.ndjson` |

These are examples of the ways we know of. [The whole table](../docs/what-a-yes-rests-on.md#what-leans-kernel-does-by-itself) has three more: a power whose exponent is too large for Lean's kernel, which the test `kernel` has; an inductive type over an opaque `semiOutParam`, which the test `opaque` has; and that two programs search for an equality in different ways, for which we have no file. There may be other ways.

**Is a theorem with a yes false for Lean?** We know of none whose statement Lean accepts. That rests on our reading of the kernel's source and on our tests; it is not a theorem. Through release 0.17.0 there was a way to one, a file with a `Nat.add` of its own ([below](#files-with-names-of-their-own)).

**`rs-rec-is-proj.ndjson`.** The file has a structure `W` with two fields, `a : (E → N) → N` and `w : E → W`; the second makes it recursive (`RecursiveStructure.lean` has the source). Write `R s` for the recursor of `W`, applied to `s` so that it gives back the first field. The file's one theorem is

```lean
theorem rec_is_proj : ∀ (s : W) (P : ((E → N) → N) → Prop), P s.0 → P (R s) := fun s P h => h
```

The theorem is true: `s.0` and `R s` are the same function. But this proof says that they are the same by computation. For Lean's kernel they are not while `s` is a variable, since the recursor does not reduce there. The reader of `verify` writes the projection `s.0` out as
`R s` before the proof is checked, so for the program the two are one term.

**`stmt-needs-rec-is-proj.ndjson`.** With `A` for the type of the first field, its theorem is

```lean
theorem stmt : ∀ (s : W) (F : A → Type) (x : F s.0) (Q : F (R s) → Prop), Q x → Q x := fun s F x Q h => h
```

`Q x` is well typed only if `s.0` and `R s` are one term. Lean's kernel does not find that, so to Lean the statement has no meaning. In the model it has one, and is true. In the control `Q` is a predicate on `F s.0`.

**`levels-max-imax.ndjson`.** Its one declaration is `def X.{u,v} : Sort (max u (imax u v) + 1) := Sort (max u v)`. The two levels are equal for all `u` and `v`. Lean's kernel compares levels by a normal form and does not find that.

**The last three.** `leanchecker` takes `Quot.mk`, `Quot.lift` and `Quot.ind` out of every file before it asks the kernel, and misses them then in a file that has its own. And it compares a recursor's record whole with the one that the kernel made: also the names of level parameters, which mean nothing, since levels are given by their place, and the list
`all` of the types that were declared together, which is always one type here. The kernel reads neither. Two files of con-leche's tests, `basis_eq_rec_motive_name` and `level_fuel_const`, are like the fifth; they are not copied here.

To ask `leanchecker` yourself, in this directory after `run.sh`:

```sh
"$(cd ../proved-core && lean --print-prefix)/bin/leanchecker" --from-export rs-right.ndjson
"$(cd ../proved-core && lean --print-prefix)/bin/leanchecker" --from-export rs-rec-is-proj.ndjson # refused, with exit code 1
```

## A right and a wrong file for beta

Each holds one theorem and nothing else: no inductive type, no other constant. Both have the proof `fun A a b P h => h`.

- **`beta-right.ndjson`**: `∀ (A : Type) (a b : A) (P : A → Prop), P ((fun x : A => a) b) → P a`
- **`beta-wrong.ndjson`**: `∀ (A : Type) (a b : A) (P : A → Prop), P ((fun x : A => a) b) → P b`

`(fun x : A => a) b` computes to `a`. After that step the proof gives `P a`. So the first passes, by one β step, and the second does not: it asks for `P b`, and it is false, since it would make any two values of any type in `Type` equal. The files differ in one variable.

## Two files with a yes with structure eta

By structure eta a value of a structure is its constructor at its fields. con-leche's rules do not have it, and `verify` looks at each of these two files a second time, with it ([the two kinds of yes](../docs/progress.md#a-second-kind-of-yes-structure-eta)). The first line of the answer to both files begins `ACCEPTED: yes, with structure eta:`.

**`eta-yes.ndjson`.** `One` is a structure with no fields, and the theorem is `theorem Yes.one (a b : One) : a = b := Eq.refl a`. Lean's kernel, con-leche and nanoda accept it too.

**`eta-major.ndjson`.** Its one definition is

```lean
def major.{a} (x : PUnit.{a}) (A : Type) (y : A) : PUnit.rec (motive := fun _ => Type) A x := y
```

`leanchecker` accepts it, and Lean 4.34.1 compiled it. In our run con-leche (commit `4d39834`) and nanoda (`7aa17cf`) refused it. The con-leche that comes with Lean 4.38.0-rc2 accepts it. [What we make of that](../docs/progress.md#a-second-kind-of-yes-structure-eta).

## Files with names of their own

Lean's kernel computes some operations by their names, whatever the file declares under them. `verify` declines a file that declares one of these otherwise than Lean's library ([why](../docs/progress.md#a-yes-is-about-the-bytes-of-the-file)). Two examples, which had a yes in release 0.17.0:

**`own-nat-add.ndjson`.** The file declares `Nat` as Lean does, and an addition of its own that gives back its first argument, `def Nat.add := fun a b => a`. Its theorem, with 1 for `Nat.succ Nat.zero`, is

```lean
theorem add_one_one : ∀ P : Nat → Prop, P (Nat.add 1 1) → P 1 := fun P h => h
```

For this `Nat.add` that is true. Lean's kernel computes `Nat.add` by its name, as the usual addition, and gets 2; so read, the theorem is false. `own-nat-foo.ndjson` is the same with the name `Nat.foo`, and gets a yes from both.

**`rec-level-name.ndjson`.** This is `own-nat-foo.ndjson` with one name changed: the universe level that `Nat.rec` eliminates into is called `m`, and Lean calls it `u`. The name means nothing. But `verify` compares a file's `Nat` with Lean's word for word, and this one is another. So this valid file gets no yes.

## Licence

MIT OR Apache-2.0, at your option, as all material written for this project, but for four files under Apache-2.0 only: `lean-funext.ndjson` and `lean-em.ndjson` are Lean's text, and `propext_files.py` and `quot_files.py` restate types and statements of Lean's library beside much that is ours. `NOTICE.txt` says what is Lean's, also in the files that hold a few lines of it.
