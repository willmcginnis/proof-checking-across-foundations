# Tests of the command `proved-core verify` (alpha)

[&larr; back to the README](../README.md)

`proved-core verify FILE` ([`proved-core/`](../proved-core/README.md#the-command-verify)) says yes or no to a file in Lean's export
format. A theorem says what a yes means; it is about the function in Lean ([progress page](../docs/progress.md#one-theorem-for-every-file), and [for a file with
Lean's axioms](../docs/progress.md#files-with-leans-own-axioms)). The tests here are about the compiled program, which that
theorem does not cover. They show how it answers on a few files, and prove nothing.

`run.sh` needs bash, Python 3 and [elan](https://github.com/leanprover/elan). It builds `../proved-core/` and prints one line for each test.
In this directory:

```sh
bash run.sh
bash run.sh ARENA-DIR
```

| Test | What it does |
|---|---|
| `command` | checks with Lean that the command, as defined, answers with the function the theorem is about, and that for a file that was read and translated and whose header was taken exit code 0 is that function's yes |
| `levels` | 14 files written by `level_files.py`. Each but the last is correct; they reach universe levels 1 to 7, so the answers are yes at 3, yes at 4, or no. The last states `∀ p : Prop, p` with a wrong proof, and is rejected |
| `shapes` | 27 files written by `shape_files.py`: types without constructors, a true and a false equation, two constructors of a proposition proved equal (rightly, so the answer is yes), a type called `Eq` that is no equality and one of `Eq`'s shape under another name, an axiom that is not Lean's, an opaque constant, missing or wrong headers, a file cut off at the end of a line |
| `propext` | 22 files written by `propext_files.py`: Lean's axiom `propext` as it should be; with another statement; over an `Iff` that is not Lean's; before what it speaks of; twice; under another name; marked unsafe; and `sorryAx` |
| `quot` | 68 files written by `quot_files.py`: Lean's quotient constants, `Quot.sound` and `Classical.choice`, right and wrong in the same ways; each of the 24 orders of the four quotient records (two get a yes); and theorems that use or take one of the two names that the program keeps for constants of its own |
| `library` | `lean-funext.ndjson` and `lean-em.ndjson`: function extensionality and the law of the excluded middle from Lean 4.34.1's own library, each with all it uses. Both get a yes that names the axioms used |
| `changes` | `axiom_mutants.py` makes a fixed set of changes in four files with a yes, at one place at a time: in an axiom, in a quotient constant, or in the types and rules of `Iff`, `Eq` and `Nonempty`. In 6,137 trials of single changes, counting repeated inputs, none got a yes. Eight produced malformed input (a kind of quotient record that does not exist), which says nothing about the check |
| `leanchecker` | four files that `leanchecker`, Lean's program for export files, refuses, and three controls ([below](#files-that-leanchecker-refuses)): `verify` says yes to all seven, and `leanchecker` to the controls only, in three cases because Lean's kernel refuses and in one because the file's recursor is not the kernel's |
| `arena` | only with `ARENA-DIR`: none of the files under its `bad/` gets a yes, and at least one under its `good/` does. The directory is con-leche's `tests/arena/lean-arena-tests.tar.gz`, at its commit `4d39834`, unpacked; those tests come from the [Lean Kernel Arena](https://github.com/leanprover/lean-kernel-arena) and are not copied here |

Exit code 0 means that every test passed. `propext_files.py` and `quot_files.py` also write `referees.tsv`: for each file, whether con-leche and nanoda accept it. `run.sh` does not
read that; this project's own test runs both programs on these 90 files, where they answer as written there, and on the two of `library`, which they accept ([`proved-core/README.md`](../proved-core/README.md#what-was-measured)).
Both accept some files that `verify` declines: in our tests nanoda accepted altered well-typed statements under permitted axiom names, and refused axioms marked unsafe. A longer test run of this project, with files that are not published, is described in
[`proved-core/README.md`](../proved-core/README.md#what-was-measured).

Both commands were run as typed on a fresh copy of the published files on 2026-12-24, after the commands of `proved-core/`, and every test passed. Of the arena's 66
files under `bad/` none got a yes; of the 116 under `good/`, 90 did (83 with the version of release 0.16.0). Why the other 26 did not is not looked at by this test.

## Files that `leanchecker` refuses

A yes of `verify` does not say that Lean's own kernel would accept the file. `leanchecker --from-export` is the program for export files that comes with Lean: it hands a file's declarations to Lean's kernel, and then compares the file's recursors with those that the kernel has made itself. `verify` says yes to each of these four files, at the bound 3, and
`leanchecker` of Lean 4.36.0 refuses each. What a yes means holds of them too: they have a model, with the constants as the file declares them.

| File | What it holds | Lean's kernel | con-leche | nanoda | Its control, which all of these programs accept |
|---|---|---|---|---|---|
| `rs-rec-is-proj.ndjson` | a projection taken for the recursor that gives the same field | refuses | refuses | refuses | `rs-right.ndjson`, the file without the theorem |
| `own-nat-add.ndjson` | a `Nat.add` of its own | refuses | declines | refuses | `own-nat-foo.ndjson`, the same with the name `Nat.foo` |
| `levels-max-imax.ndjson` | two equal universe levels, written differently | refuses | accepts | accepts | `levels-max-same.ndjson`, two levels that Lean finds equal |
| `rec-level-name.ndjson` | a recursor with another name for one level parameter | accepts; only `leanchecker` refuses | accepts | accepts | `own-nat-foo.ndjson`, where the name is Lean's |

Lean's kernel also refuses to compute a power with an exponent of 2^32 or more. A file with 2^(2^32) = 2^(succ (2^32 - 1)) for a theorem gets a yes of `verify` and a no of the kernel. It is not among the tests here. And `leanchecker` reads the lists called `all` in a type's and a recursor's record, which `verify` leaves out: it refuses a file where one is wrong, and Lean's kernel, asked by itself, accepts it. These are the ways we know of; there may be others.

**Is a theorem with a yes false for Lean?** That of `own-nat-add.ndjson` is, if `Nat.add` is read as Lean's addition. Lean's kernel gives some names of Lean's prelude a meaning of its own, `Nat.add` among them, and expects a file to declare them as the prelude does (so a collaborator of the Lean project answers in [lean4 issue 17202](https://github.com/leanprover/lean4/issues/17202), read on 2026-12-24).
For a file that does not, a yes of `verify` and Lean's answer say nothing about each other. Leaving such files aside, we know of no theorem with a yes that is false for Lean. Lean may still not take it: it may refuse the statement, the proof, a definition or the file. (In the four files above it refuses a proof, a definition or a recursor's record.) That we know of no false one rests on our reading of the kernel's source and on our tests; it is not a theorem.

**`rs-rec-is-proj.ndjson`.** The file has a structure `W` with two fields, `a : (E → N) → N` and `w : E → W`; the second makes it recursive (`RecursiveStructure.lean` has the source). Write `R s` for the recursor of `W`, applied to `s` so that it gives back the first field. The file's one theorem is

```lean
theorem rec_is_proj : ∀ (s : W) (P : ((E → N) → N) → Prop), P s.0 → P (R s) := fun s P h => h
```

The theorem is true: `s.0` and `R s` are the same function. But this proof says that they are the same by computation. For Lean's kernel they are not while `s` is a variable, since the recursor does not reduce there. The reader of `verify` writes the projection `s.0` out as
`R s` before the proof is checked, so for the program the two are one term.

**`own-nat-add.ndjson`.** The file declares `Nat` as Lean does, and an addition of its own that gives back its first argument, `def Nat.add := fun a b => a`. Its theorem, with 1 for `Nat.succ Nat.zero`, is

```lean
theorem add_one_one : ∀ P : Nat → Prop, P (Nat.add 1 1) → P 1 := fun P h => h
```

For this `Nat.add` that is true, and `verify` judges by the file's definition. Lean's kernel and nanoda compute `Nat.add` by its name, as the usual addition, and get 2; so read, the theorem is false. con-leche does not take a `Nat.add` of the file's own. A file that also has a number literal gets no yes unless its `Nat`
operations are Lean's own ([proved-core/](../proved-core/README.md#number-literals)).

**`levels-max-imax.ndjson`.** Its one declaration is `def X.{u,v} : Sort (max u (imax u v) + 1) := Sort (max u v)`. The two levels are equal for all `u` and `v`. Lean's kernel compares levels by a normal form and does not find that.

**`rec-level-name.ndjson`.** This is `own-nat-foo.ndjson` with one name changed: the universe level that `Nat.rec` eliminates into is called `m`, and Lean calls it `u`. Lean's kernel makes the recursor itself and never reads the file's, so it accepts the file. `leanchecker` then compares the two, that name included, and says `Invalid recursor Nat.rec`. `verify`, con-leche and nanoda do not compare it. A level parameter's name means nothing: levels are given by their place. Two files of con-leche's tests,
`basis_eq_rec_motive_name` and `level_fuel_const`, are the same case: a yes of `verify` at the bound 3, accepted by Lean's kernel, refused by `leanchecker`. They are not copied here.

To ask `leanchecker` yourself, in this directory after `run.sh`:

```sh
"$(cd ../proved-core && lean --print-prefix)/bin/leanchecker" --from-export rs-right.ndjson
"$(cd ../proved-core && lean --print-prefix)/bin/leanchecker" --from-export rs-rec-is-proj.ndjson # refused, with exit code 1
```

The version of release 0.16.0 says yes to all seven files as well.

## Licence

MIT OR Apache-2.0, at your option, as all material written for this project, but for four files under Apache-2.0 only: `lean-funext.ndjson` and `lean-em.ndjson` are Lean's text, and `propext_files.py` and `quot_files.py` restate types and statements of Lean's library beside much that is ours. `NOTICE.txt` says what is Lean's, also in the files that hold a few lines of it.
