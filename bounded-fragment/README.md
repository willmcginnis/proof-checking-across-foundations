# Soundness over bounded universe levels (alpha)

[&larr; back to the README](../README.md)

**ALPHA: work in progress, published as it stands.** Version 0.5.0 of a Lean development,
with its link package `link/` 0.15.0. It edits a copy of
[con-leche](https://github.com/leanprover/con-leche)'s proof fragment so that its
universe laws are asked only up to a bound, and restates the fragment's soundness and model
theorem over bounded level values. Seven kinds of result rest on it. Where this page names no kind, a yes of `proved-core verify` is one by con-leche's rules.

**A theorem about the bytes of every file that `proved-core verify` says yes to** (since release 0.18.0; [below](#the-bytes-of-a-file)). It builds on the two about declarations.

**The same for a second kind of yes, with structure eta** (since release 0.21.0; [below](#structure-eta)): a rule of Lean's kernel that con-leche's fragment does not have is added to a copy of its rules, and proved sound.

**What a yes of either kind says of a file's opaque constants** (since release 0.22.0; [below](#opaque-constants)): that what follows them passes the rules without their values.

**A theorem about what a yes of either kind covers** (since release 0.21.0; [below](#what-a-yes-covers)): no other accepted reading of the file covers more level values, if a test passes. *Accepted* asks more than to pass the rules.

**A theorem about every file with neither an axiom nor a quotient constant that `proved-core verify` says yes to** (since release 0.15.0; [below](#every-file), with its limits). It assumes only that yes. Since release 0.16.0 the proved core is a rebuilt one. The
theorem has the same statement about it, and its proof was not changed.

**The same for files with any of Lean's three standard axioms or with its quotient constants** (since release 0.17.0; [below](#files-with-leans-own-axioms)). That these hold in the model is proved.

**Older theorems about three files, given that the proved core accepts the file:**

- a model of the file in Mathlib's `ZFSet.{3}`, with no assumed universe structure;
- that after the file no closed term within a stated bound proves `False`.

By themselves these two do not exclude a false equation such as `0 = 1` among a file's theorems: the model is asked about a
constant only at listed level values, and at those alone it may read two different elements of a type as one
([why](../docs/progress.md#what-the-older-theorems-leave-open)). They are true as stated; the theorem about every file says more.

[`kernel-acceptance/`](../kernel-acceptance/README.md) proves each of these theorems about the first
three files below again, without the condition that the proved core accepts the file, and the same kinds of theorem
about a file with all 28 propositions of ✱9 (✱9·31 only under the definitions as printed), which the proved core did not accept until release 0.16.0. Since release 0.19.0 it also proves, for the declarations of two chapters of the Principia formalization, points 1 to 4 of the [full statement for every file](../docs/progress.md#one-theorem-for-every-file). The theorems in this
directory keep the condition.

| File | What it holds | Declarations |
|---|---|---|
| the first subject (`FirstSubject`) | 195 of the 218 theorems of ✱1 to ✱5 on this project's list, those whose slice does not reach the hypothesis rule, with everything they use, `String` swapped for `Nat` | 399 |
| the first subject with `String` kept (`StringKept`) | the same slice without the swap | 726 |
| the ✱9 file (`Star9`) | ✱9 without ✱9·31: 27 of its 28 propositions, with ✱9·31 absent in every form; each stated for every reading of the text, with everything they use, `String` swapped for `Nat` | 361 |

One more, `QF` (21 declarations), is a test: four inductive types and no theorem, there because one of them, the
formalization's `PM.QF`, has a function-valued recursive field. It has the model theorem only.

**What the older theorems are not, and their conditions, which matter as much as the result** (those of the theorem for every file are [below](#every-file)):

1. **It is about the proved core, not the older program.** The hypothesis is acceptance by
   `ProvedCore.run`, the checking function of the program in
   [`proved-core/`](../proved-core/README.md), at version 0.19.0. Nothing here is a proof
   about the older program, checker 0.6.0 in [`checker/`](../checker/README.md). How the two answer on the same files was measured, not proved
   ([proved-core/](../proved-core/README.md#what-was-measured)).
2. **The hypothesis of the theorems here is met outside Lean,** by running the compiled proved core on the file.
   Version 0.19.0 accepts all four files that have a model theorem here (*What was measured*). The ✱9
   file was run at a work budget of 200,000,000 steps a declaration; the others at the default of 20,000,000. Acceptance by another version does not meet the hypothesis.
3. **Constants with level parameters are covered only at listed level values.** At any other
   values nothing is said. `List` in the first subject, for example, is modelled only at universe 0.

   | File | Constants without level parameters, covered outright | Constants with level parameters | Listed entries for these |
   |---|---|---|---|
   | first subject | 382 | 17 | 32 |
   | `String` kept | 561 | 165 | 244 |
   | ✱9 file | 258 | 103 | 197 |
   | `QF` | 14 | 7 | 7 |

4. **It is a model, not a derivation.** It does not say that an accepted statement is
   derivable. It says nothing about con-leche's unbounded chain of universes and nothing
   about plain ZF. "No assumed universe structure" means that no instance or set-theoretic
   hypothesis is assumed: it rests on Lean, with Mathlib's `ZFSet` at universe level 3
   (`ZFSet.{3} : Type 4`), and the three standard axioms `propext`, `Classical.choice`
   and `Quot.sound`.
5. **✱9·31 is missing from the ✱9 file.** It says `((∃x)φx ∨ (∃x)φx) ⊃ (∃x)φx`, the existential case of ✱1·2,
   and it is not in that file in any form. Its proof uses a truth-table evaluation that
   the proved core did not finish when the file was cut (version 0.6.0, within 2,000,000,000 or 20,000,000,000
   steps), and the theorem needs every declaration accepted.
   Since link 0.4.4 this directory also holds the full ✱9 file (`Star9Full`: all 28 propositions, 657 declarations, `String` swapped for
   `Nat`) as a Lean term, with its list of level values, the checks of that list, and a theorem that ✱9·31 is
   stored in it, under the definitions as printed. No theorem here takes that file's acceptance as its hypothesis:
   when they were written the proved core declined it. (It accepts it since version 0.9.3.) Its theorems, without that hypothesis, are in
   [`kernel-acceptance/`](../kernel-acceptance/README.md#the-full-9-file-and-why-it-could-be-done).
6. **It rests on our edited copy of con-leche's fragment,** made from the unchanged copy
   this repository holds (`proved-core/vendor/con-leche-fragment-4d39834/`, at con-leche's
   commit `4d39834`). con-leche's authors do not maintain that copy or this edited one,
   and have not endorsed this use. The unchanged copy itself is not modified.

**What else stays outside Lean, for each file:**

- *The Lean term is the reading of the file.* The declarations are a generated Lean term
  (`Decls.lean`). It is regenerated from the file and compared byte for byte with the
  committed term, with a round trip and the file's sha256 in the term's header (for the
  published copy, once the generated header comment is rewritten). Nothing in Lean states it.
- *Projections.* The fragment has none, so the reader rewrites each `s.i` as an application
  of the structure's recursor: 2 in the first subject, 46 with `String` kept, 73 in the ✱9
  file, none in `QF`. The core checks the result. That it means the projection is not part of these theorems about named files; for `verify`, [milestone EF5](../docs/progress.md#a-yes-is-about-the-bytes-of-the-file) proves the literal values and, at covered levels in the specified declaration parts, the field value or that the term is a proof. ([Below](#the-bytes-of-a-file).)
- *Number literals.* The `String`-kept file has 7 above 256, and the ✱9 file has only 0, 1 and 2; the other two
  have none. Their reading assumes that the file's `Nat` operations mean what their names
  say. The guard on that compares a file with recorded texts that were made from these exports
  (for ✱9, from the slice of all 28 propositions that the file is cut from), so here it rests on where the exports came from
  ([proved-core/README.md](../proved-core/README.md#number-literals)).
- *The swap of `String` for `Nat`* in the first subject and the ✱9 file is made by a program with an exact
  inverse. That what ✱9 says does not depend on the type of its atoms is argued, not proved.

## Every file

`proved-core verify FILE` first reads the bytes of the file ([below](#the-bytes-of-a-file)), and can decline it there. Then it asks a function about the declarations. For a file with opaque constants `verify` asks `checkFileH`; otherwise `checkFile` for a plain file, one with neither an axiom nor a quotient constant, and `checkFileA` for any other. This section is about `ProvedCore.checkFile`
([`proved-core/ProvedCore/EveryFile.lean`](../proved-core/ProvedCore/EveryFile.lean)). If the proved core accepts
every declaration, that function looks for the universe levels that the file reaches, and gives the bound 3, or else 4, if it finds that they stay below it. The theorem is about that function, for
every list of declarations and every work budget (`link/BoundedFragmentLink/EveryFile.lean`). In short:

> If `proved-core verify` says yes to a file, its proofs follow con-leche's rules for Lean, its declarations have a
> model in Mathlib's set theory at a limited range of level values, and none of its theorems states `∀ p : Prop, p`, an
> inductive type of the file that has no constructor, or one of certain false equations, such as
> `Nat.zero = Nat.succ Nat.zero` with Lean's own `Nat` and `Eq`. Lean proves this of the checking function; that the
> compiled program computes it, and that the file is read right, is trusted. This short form leaves out which level values and which equations are meant, what is said of
> proofs that are not in the file, and what the model rests on.

These words are of the releases before 0.18.0: that the file is read right is no longer trusted for a yes of `verify` ([below](#the-bytes-of-a-file)). The full statement in words, and what a yes does not say (that Lean's own kernel would accept the file, for one), is on the [progress page](../docs/progress.md#one-theorem-for-every-file). In Lean:

```lean
theorem verify_yes (decls : List Checker.Translate.FDecl) (budget N : Nat)
    (h : (checkFile verifyBounds decls budget).bound? = some N) :
    (N = 3 ∨ N = 4) ∧ ∃ hN : N ≤ 4, @Good N ZFSet.{4} (classesUpTo4 N hN) decls
```

The yes is the only hypothesis: no named file and no list of level values. `every_file_3` and `every_file_4` are the same at one bound, in `ZFSet.{3}` and `ZFSet.{4}`;
`every_file` is the general form; `good_of_checks` is its proof with no program in it, from con-leche's judgments and the
other facts a yes stands for.

The clauses of the structure `Good`, in the words of the full statement (*apart*, *within the bound*, *false statement*):

- **`checked`, `proofs`.** The declarations pass con-leche's check one after another (stated for every level oracle; there is only one, `oracle_unique`). Each theorem's proof (and each definition's value) is
  inferred a type that is definitionally equal to its statement, in the environment of the declarations before it.
- **`model`.** The constants have a model in `V`, with con-leche's clause for each asked at its covered level values. In it two closed terms that
  are apart (`Apart`) have different values, if both are within the bound (`Below`).
- **`covered`, `covered_rec`.** A constant is covered at those level values at which it, and everything it is built from, uses only sorts
  below the bound. This is not every choice of level values below the bound. Level values 0 are always among them. Where an inductive type is covered, its recursor is too; a
  recursor that can eliminate into every sort is covered at each elimination level below the bound.
- **`no_false`.** No theorem and no definition has a false statement (`FalseStatement`) for its type, as it is written: `0 = 1`, `2 = 5` and `true = false`
  between constructor terms, for example.
- **`no_proof`.** No closed term within the bound has a type definitionally equal to such a statement, if the statement is itself a
  type within the bound. For a file with Lean's own `Nat`, `Eq`, `OfNat`, `OfNat.ofNat` and `instOfNatNat` (the `String`-kept file has them), this covers `0 = 1` as Lean writes it, with
  `OfNat.ofNat` (`Good.no_constant_proves`; carried out in `EveryFileZeroOne.lean`).
- **`none_skipped`, `blocks`, `annotations`.** Each declaration of the file stands for one that is stored, and the inductive types'
  records agree with the generated ones on the fields `BlockMatches` names.

Also proved from it, for any statement A (`Good.consistent`): if a closed term within the bound has a type that reduces to `A → E`, where E is one of the false statements and is itself a type within the bound, then no closed term within the bound has a type definitionally equal to A. And the equality types that the program names are
those of the shape of Lean's `Eq`, all of them and no other (`equalityTypes_iff`).

**Three examples to keep in mind.** `def big.{u} : Sort (u+2) := Sort (u+1)` gets a yes at 3, is covered at `u = 0` and not at `u = 1`,
and has no model in `ZFSet.{3}` at all level values (`EveryFileControls.lean`). A type that is only called `Eq` is not taken for an
equality (`alwaysTrue_not_found`). And in general a yes at a bound says nothing of a false statement of another kind whose refutation needs a sort at or above it.

What it rests on: Lean, Mathlib's `ZFSet`, and `propext`, `Classical.choice` and `Quot.sound`. It is about declarations: how they were read from a file is outside it, and is the subject of [another theorem](#the-bytes-of-a-file). That the compiled program computes the function is trusted. The `Good` published here is the second form: the first (link 0.5.0, not
published) asked the model only at listed level values, as the older theorems do.

## Files with Lean's own axioms

A file with an axiom or a quotient constant, and no opaque constant, goes to a second function, `ProvedCore.checkFileA` ([`proved-core/ProvedCore/AxiomFile.lean`](../proved-core/ProvedCore/AxiomFile.lean)). con-leche's check of a list of declarations accepts no axiom and no
quotient constant, so what its yes means has a statement of its own, the structure `GoodWith`. The full statement in words is on the [progress page](../docs/progress.md#files-with-leans-own-axioms). In Lean (`link/BoundedFragmentLink/Axioms/GoodWith.lean`):

```lean
theorem verifyWith_yes (fs : List Rec) (budget N : Nat) (h : (checkFileA verifyBounds fs budget).bound? = some N) :
    (N = 3 ∨ N = 4) ∧ ∃ hN : N ≤ 4, @GoodWith (checkFileA verifyBounds fs budget).given N ZFSet.{4} (classesUpTo4 N hN) fs
```

`fs` is the list of the file's records: declarations, axioms, and the four quotient constants as one. `given` is the list of names in the yes. The clauses that `Good` does not have:

- **`named`, `axioms`, `quotients`.** The names are those of all axioms and of the four quotient constants, if there. Each stands under the conditions of `BoundedFragment.Given` (`BoundedFragment/Axioms/Given.lean`), the whole list of what may be stored without con-leche's check:
  Lean's statement or type, over Lean's own `Iff`, `Eq`, `Nonempty` or quotient constants, stored before it.
- **`own_names`.** No declaration after the quotient constants uses or declares one of the two constants that are stored beside them and are ours.
- **`checked`, `proofs`** are said of each declaration on top of all records before it, the named constants included.
- **`model`** also says, if the file has the quotient constants, that `Quot.lift f h (Quot.mk r a)` is `f a` in the model, for arguments of the right types, where the two are covered (`LiftComputes`).
- **`covered_given`, `covered_lift`.** The named constants are covered at all level values below the bound; and where `Quot.lift` is covered, `Quot.mk` is.

The other clauses are those of `Good`. For a list of declarations alone `GoodWith` is `Good`, both ways (`goodWith_nil_iff`), and `checkFileA` answers what `checkFile` does (`checkFileA_bound_decls`).
What follows from it in plain cases is in `Corollaries.lean`: each axiom's statement has a member in the model at all level values below the bound (`GoodWith.axioms_hold_below`), and, if the file has the quotient constants, `Quot.lift` computes there, at both level values below the bound and for arguments of the right types (`lift_computes_below`).

In the core package, with no Mathlib, `BoundedFragment/Axioms/`, `Quot/` and `Choice/` prove that the block model built along the check extends by each of these constants, where it is given, under hypotheses on scope, covered level values and what the model does so far (`Given.extend`). A list that `ChecksGiven` accepts from the empty environment, with no nested inductive types, has one model if the bound is above 0 and the level values are covered as `CoversAll` asks (`model_exists_all`). The link package proves that a file with a yes meets these conditions. `Quot.lift` is not stored as a recursor of con-leche's kind:
con-leche's laws for an environment ask one thing of every stored recursor, the slot law, that is false of it (`no_model_of_direct`, `Quot/Obstacle.lean`). It is a definition over a recursor of ours.

**The statement is not empty.** `link/BoundedFragmentLinkTests/Axioms/QuotFile.lean` proves `GoodWith`, with no hypothesis, for a small file with all three axioms and the quotient constants. There and in `PropextFile.lean` it is proved false for files it should be false of: a name left out of the list, an `Iff` that is
not Lean's, another statement of `propext`, `Quot` with another type, and a theorem with the statement of `Quot.sound` proved by our own constant.

## The bytes of a file

`proved-core verify` gives the bytes of a file to `ProvedCore.verifyBytes`. The theorem about its yes is `verifyBytes_means`, in `link/BoundedFragmentLink/Axioms/BytesMeaning.lean`. The full statement in words, what is still trusted and what it does not say are on the [progress page](../docs/progress.md#a-yes-is-about-the-bytes-of-the-file), and the
statement in Lean is [on the page about what a yes rests on](../docs/what-a-yes-rests-on.md#the-theorem). `verifyBytes_yes` (`Bytes.lean`) is its first half: the bytes are what the exporter writes for one header and one list of records and for no other, the records say the declarations, and `GoodWith` holds of these. The second half is about one model `M` of the file's constants:

- **`ModelOf`** (`OneModel.lean`): `M` is as `GoodWith` says of its model.
- **`FileProjections`** (`ProjectionsInFile.lean`): take a part of a statement, a proof, a value, or the type of an inductive type or a constructor of the file that stands for a projection `s.k`, at level values at which the declaration is covered. Its value is field `k` of the value of `s`, or it is a proof there. Not among these parts: a recursor's type and rules, and the statements of axioms and quotient constants.
- **`ProjectionsAreFields`**: the same for every other well-typed term that is written as a projection is, if it and the types of its variables are within the bound and the variables have values of these types.
- **`FileLiterals`** (`LiteralsInFile.lean`): for every number and every string of the file the constants it is made of are Lean's own, and the term for it has the type `Nat` or `String` and the value of what Lean's kernel takes it for.

**Each part of the yes is needed.** Without the check, without "what the records say", or without the comparison of the bytes, what `verifyBytes_yes` says is false: proved in `link/BoundedFragmentLinkTests/Bytes.lean`, with a file that must fail to compile for each. For the second half two parts are shown to be needed, each by a file that is written out in Lean (`LeftOutNames.lean`, `LeftOutBinders.lean`): without the condition on the names that Lean's kernel knows (`KernelNamesOk`), what is said of numbers is false of a file, in whose every model the terms for 0 and 1 have the same value; and without the count of binders in the definition of what a record says of a projection, what is said of projections is false of another. For the rest there are only runs in which the program was changed.

## Structure eta

`BoundedFragment/Eta/Rules.lean` is a copy of con-leche's five relations with one constructor more, `Red.etaStruct`: a term of a structure type reduces to the type's constructor at the term's projections, each written as con-leche's fragment writes one. What the rule asks of the type is on the [progress page](../docs/progress.md#a-second-kind-of-yes-structure-eta).

- **`etaSound`** (`Eta/EtaSound.lean`; the statement is `EtaSoundStatement`, `Eta/SoundStatement.lean`): what con-leche's rules derive these derive, and they are sound in the words of `soundness`, with three hypotheses more: that every stored term is in scope (closed, over stored constants and its own level parameters), that the model remembers what each inductive type means, and that where a structure is covered its constructor and recursor are. These are proved of the model of every accepted file.
- **`etaModel`** (`Eta/Model.lean`): a list of declarations whose definitions and theorems pass these rules, and whose inductive types pass con-leche's, has a model, as `model_exists_all` says it of a list that con-leche's rules accept, and under the same conditions: a bound above 0, covered level values, no nested inductive type.
- **`verifyBytes_means_eta`** (`link/BoundedFragmentLink/Eta/BytesMeaning.lean`): what a yes of the second kind says of the bytes of a file. `Eta/File.lean` has the definitions, `Eta.GoodWith` among them, with a table that sets each clause beside that of `GoodWith`. Neither structure contains the other: the proofs follow more rules, and what is said of all well-typed terms is said of more. A file with a yes by con-leche's rules has both, at its bound.

## Opaque constants

In the declarations that `verifyBytes_yes`, `verifyBytes_means` and `verifyBytes_means_eta` speak of, a record `opaque c : T := v` is `def c : T := v`. Of a file that has one these are told with `verifyBytes_hides`, or for a yes with structure eta `verifyBytes_hides_eta` (`link/BoundedFragmentLink/OpaqueBytes.lean`). The statement in words, and what it does not say, are on the [progress page](../docs/progress.md#opaque-constants). In Lean it is said of one list of declarations:

- **`Means`**, `MeansEta`: all that `verifyBytes_means`, or `verifyBytes_means_eta`, says of it.
- **`Hides.names`**: `H` names the constants that the file's records declare opaque, and no others.
- **`Hides.hidden`**: each declaration is accepted (`RecOk`) after those before it, the values of the constants that `H` names hidden.
- **`Hides.any_value`**: with another value `w` of one opaque constant that is accepted there (`RecOk`, which is more than that `w` has the type), every declaration is accepted again. Of the universe levels it says nothing.
- **`Hides.lean`**: no constant of the two parts of Lean's library that a yes compares with is among them (`LibraryShown`).

`HidesEta` is the same with structure eta. No model was built anew for this: what is accepted with values hidden is accepted with them there (`FileOkH.fileOk`, `proved-core/ProvedCore/Hidden.lean`), so what was proved of a yes holds.

## What a yes covers

`link/BoundedFragmentLink/Axioms/SparingStatement.lean` says what it is for the projections of a reading to be written sparingly (`SparingFile`, defined in `proved-core/ProvedCore/SparingDefs.lean`): each with the parts made from a type found for the structure's term, and with levels for the fields that are at most the structure's own, all 0 unless its recursor goes into every sort. `sparing_covers_most` proves that such a reading, if it is accepted, covers all that any other accepted reading of the file covers; accepted means `FileOk`. `etaBound` (`Eta/Bound.lean`) has the same with structure eta, for `Eta.FileOk`, which is told [in words](../docs/progress.md#what-a-yes-covers-and-how-projections-are-written-out) on the progress page. **`verifyBytes_bound`** (`Eta/BoundOfBytes.lean`) puts this together with the test that the program makes after a yes.
That the bound is the least possible is not said.

## What is proved about the named files

Everything below is checked by Lean, with no `sorry`. For every name in
`BoundedFragmentTests/axioms-required-names.txt` and
`link/BoundedFragmentLinkTests/axioms-required-names.txt`, `#print axioms` printed nothing
outside `propext`, `Classical.choice` and `Quot.sound` in the run under *What was measured*.

**A model of the first subject** (`link/BoundedFragmentLink/EndToEnd.lean`):

```lean
theorem firstSubject_model (budget : Nat)
    (h : ∀ it ∈ (ProvedCore.run FirstSubject.decls budget).items, it.outcome = .accepted) :
    (∃ M : Fragment.Name → List Nat → ZFSet.{3},
        @BoundedFragment.IsModel ZFSet.{3} (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib
          (fun c vs => (c, vs) ∈ FirstSubject.A) M
          (Fragment.constantsOf (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted))) ∧
      ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ FirstSubject.decls →
        ∃ S, ProvedCore.specOfE types ctors recs = .ok S ∧
          ProvedCore.BlockMatches types ctors recs S
```

In words: given acceptance `h`, there is an interpretation `M` of every stored constant
of the subject in `ZFSet.{3}` that satisfies con-leche's model clause (`ModelOf`: the
constant's value lies in its type's interpretation, a definition's value is its body's, a
recursor satisfies its rules) at every valuation `FirstSubject.A` admits for it; and every
inductive block is stored as its records describe, in the sense of `BlockMatches` (the
second conjunct of proved-core's `run_model`). The structure on `ZFSet.{3}` is
[`bounded-chain/`](../bounded-chain/README.md)'s instance `IndLibB 3 ZFSet.{3}`, which
has no hypothesis, passed through `IndLib.ofIndLibB` (`link/BoundedFragmentLink/Bridge.lean`:
`bound := 3`, every other field the given instance's). The level census at bound 3, which
`firstSubject_model` uses (`firstSubject_census`), and the coverage check
(`firstSubject_covers`, used by `firstSubject_every_constant_admitted`) are proved by
kernel evaluation (`decide +kernel`, not `native_decide`).

Beside it: `firstSubject_every_constant_admitted` (every stored constant has an admitted
valuation of its parameter count, so no clause is empty for want of one), and
`firstSubject_closed_iff` and `firstSubject_model_closed` (for each stored constant with no
level parameter, the clause is `ModelOfAll`, con-leche's `ModelOf` asked at every list of
level values).

**What `BlockMatches` means has changed** since version 0.1.0 of the link package was
published: it now compares a file's recursor with the generated one after Lean's binder
annotations are removed from the generated one
([proved-core/README.md](../proved-core/README.md#what-changed-from-version-041-to-version-070)). What is
stored, and what the model is a model of, is the generated block.

- In the first subject nothing is removed from any block (`firstSubject_blocks_exact`,
  proved), so there the second half of the theorem says exactly what it said. Its hypothesis
  is now acceptance by proved-core 0.19.0.
- With `String` kept, `outParam` is removed twice in each of six blocks: `HPow`, `HAdd`, `HMod`, `HSub`, `HMul`
  and `HDiv` (`stringKept_blocks_annotations`). That it is stored there as the identity is
  a separate theorem, `stringKept_annotations_identity`. That the file's own recursor type is definitionally equal to
  the stored one is not proved.
- In the ✱9 file nothing is removed (`star9_blocks_annotations`).

**The other files** (`StringKeptEnd.lean`, `Star9End.lean`, `QFEnd.lean`):
`stringKept_model`, `star9_model` and `qf_model` are the statement above with
`StringKept`, `Star9` or `QF` in place of `FirstSubject`. Each has the same companions about
coverage; `StringKept` and `Star9` also have the ones about constants with no level
parameter. The name `star9_model` is short for ✱9 without ✱9·31.

**No proof of `False`, within a bound** (`NoProofOfFalse.lean`, `StringKeptNoProofOfFalse.lean`,
`Star9NoProofOfFalse.lean`):

```lean
theorem stringKept_no_proof_of_false [Fragment.LevelOracle] (budget : Nat)
    (h : ∀ it ∈ (ProvedCore.run StringKept.decls budget).items, it.outcome = .accepted)
    (φ : Fragment.Name → Nat) (t T : Fragment.Expr)
    (hb : BoundedFragment.Below (fun c vs => (c, vs) ∈ StringKept.A) 3 φ t)
    (ht : Fragment.Infer (Fragment.applyAll
      (StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] t T)
    (hd : Fragment.DefEq (Fragment.applyAll
      (StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] T
      (.pi (.sort .zero) (.bvar 0))) :
    False
```

A `LevelOracle` is any correct way to decide when two universe levels are equal or ordered.
`firstSubject_no_proof_of_false` and `star9_no_proof_of_false` say the same of the other two files.
In words: suppose the proved core accepts the file (`h`). Then, after its declarations, no
closed term `t` within the bound (`hb`) is inferred a type (`ht`) that the fragment's definitional
equality relates (`hd`) to `∀ p : Prop, p`, a proposition with no proof in any consistent
setting. The bound: the sorts in `t` are below 3 (`Prop`, `Type`, `Type 1`), and its
constants occur only at the listed level values.

Beside each: the same with `∀ p : Prop, p` itself as the type (`…_not_infer_forallProp`), and
that no further theorem with that statement and a proof within the bound passes the
fragment's theorem check (`…_no_theorem_of_false`). The `String`-kept file and the ✱9 file
declare a `False` of their own, which the statement above does not name; for them
`stringKept_no_proof_of_False_constant` and `star9_no_proof_of_False_constant` say it of that
constant, for the same terms.

What these do not say:

- nothing about a term outside the bound;
- nothing about the proved core, or the older program, accepting a further declaration: they are
  about the fragment's judgments `Infer` and `DefEq`;
- not that Lean, or con-leche's fragment in general, is consistent. They rest on Lean's
  logic with the three axioms above.

The general form, for any run the proved core accepts, is `run_no_proof_of_false_bounded`. It
needs a level census that passes at a bound `N` with `0 < N`, an instance of the bounded
classes at `N`, a level oracle, and a term within the bound; the form for a constant `False` also needs that the file
stores `False` and `False.rec` at their usual types and that both are on the list, at no level values and at
level value 0.

**The admitted valuations of the first subject's 17 level-generic constants** (`FirstSubject/A.lean`, 414
pairs over 399 names; 382 names at `[]`, and these 32 pairs):

- `List.rec`: `[0, 0]`, `[1, 0]`, `[2, 0]`
- `List`, `List.nil`, `List.cons`, `Nat.rec`, `PM.F.rec`: `[0]` each
- `PUnit.rec`: `[0, 0]`
- `PUnit`, `PUnit.unit`, `PM.ctx.match_1`: `[0]`, `[1]` each
- `PProd.rec`: `[0, 0, 0]`, `[0, 0, 1]`, `[1, 1, 1]`
- `PProd`, `PProd.mk`: `[0, 0]`, `[0, 1]`, `[1, 1]` each
- `List.below`, `List.brecOn.go`, `List.brecOn`, `List.casesOn`: `[0, 0]`, `[1, 0]` each

At any other valuation the theorem says nothing about these constants. The list is the
level census's closure: every stored constant at its all-zero valuation, closed under the
valuations the subject's own syntax reaches from those, and admitting each constructor of
an inductive family wherever its family is admitted.

**The general forms** (`link/BoundedFragmentLink/EndToEnd.lean`). Each takes as a hypothesis,
like the theorems above, that the proved core accepts every declaration, and holds over any
`[BoundedChain.IndLibB N V]`:
`run_model_bounded_of` takes the level invariant `DeclsBelow adm N` as a hypothesis;
`run_model_bounded` takes instead a level census `levelCensus N A … = true`;
`run_model_bounded_covered` also takes coverage `censusCovers A … = true` and concludes
that every stored constant is admitted somewhere. **`run_model_bounded` and
`run_model_bounded_of` can be vacuous on their own:** with nothing admitted
(`levelCensus N [] ds = true` for any scoped `ds` without a hole) the model clause holds of
every `M`. Coverage is what rules that out; it is proved for each of the four files that have a model theorem here, and for the full ✱9 file.

**The core** (`BoundedFragment/`, no Mathlib):

```lean
theorem model_exists {ds : List Decl} (h : Checks Env.empty ds)
    (adm : Name → List Nat → Prop) (hlev : DeclsBelow adm (SetLib.bound (V := V)) ds)
    (hplain : ∀ S, Decl.ind S ∈ ds → S.nest = none) :
    ∃ M : Name → List Nat → V, IsModel V adm M (constantsOf ds)
```

with `variable (V : Type u) [IndLib V] [LevelOracle]` (`BoundedFragment/Main.lean`).
Against con-leche's `model_exists` it adds the admissibility predicate `adm`, the level
invariant `hlev` and `hplain` (no nested blocks), and asks `IsModel` only where `adm`
admits. The invariant (`BoundedFragment/Below.lean`, `DeclsBelow`): every stored syntax,
at every admitted valuation, keeps its sorts strictly below the bound and its constants at
admitted valuations; each constructor is admitted wherever its family is; and no
declaration is a hole. (In the soundness proof an inferred type may end in a sort at the
bound itself: `BelowTy`.) The judgments it
speaks of (`Checks`, `Decl`, `constantsOf`, `Red`, `DefEq`, `Infer` and the others) are
con-leche's, imported from the unchanged copy and never copied. Underneath it are typing
soundness over bounded valuations (`BoundedFragment/Sound.lean`: each soundness theorem
takes the environment's invariant and requires `Below` for each context entry;
`infer_sound` requires `Below` for its subject, `red_sound` `BelowTy` for its source, and
`defeq_sound` `BelowTy` on both sides; for equality at a given type, `defeqIn_sound`
requires `Below` on both terms and `BelowTy` on that type) and the installations of
definitions,
theorems and plain inductive blocks. The level census (`BoundedFragment/Census.lean`) is a
`Bool` function with `levelCensus_sound` and `censusCovers_sound`.

## The edited copy

The classes `BoundedFragment.SetLib`, `UnivLib` and `IndLib` are con-leche's with a field
`bound` added first and the same twelve universe laws bounded as in `bounded-chain/`.
Every copied statement that quantifies over a constant's level valuations asks its clause
only where `adm` admits. Mutual and nested blocks, holes, con-leche's modular development
and three consistency corollaries are not in the copy.

A check run in Lean (`BoundedFragmentTests/PatchGate.lean`, a program, not a theorem)
compares the declarations of the 32 copied con-leche modules with their copies. It skips
some internal and generated declarations, erases configured arguments at the uses of the
restated constants, and pins each allowed restatement by a hash of its type and, where
there is one, its definition body or constructor types.
It also compares every place where the copy departs from the original, 555 in all, with a
committed list (`BoundedFragmentTests/patched-places-pinned.txt`), whose entries were read one by
one before they were pinned; a new, changed or missing place fails until someone reads it.
The version published before had no such list and allowed any premise of the shapes below; a review
found that a wrong one of an allowed shape would have passed. In the run described below it printed
`PATCH-SUMMARY identical=568 bounded=266 differs-allowed=4 dropped=355 new=54 class-free-copied=1 failed=0`,
the same line as for the version published before.
Among the declarations it compared in that run: 568 IDENTICAL under its comparison rules (the copied
names mapped); 266 BOUNDED, equal after its allowed binder and argument erasures (premises
of the allowed shapes: `adm`, a level at most the bound, `Below` and its relatives, plain
blocks, a length beside a deleted `adm`), each deleted premise printed; 4 separately
allowed restatements, each listed in `BoundedFragmentTests/differs-allowed.txt` with its
hash (`SetLib` with its `bound` field, `PropType`, `ProofsPt`, `PropType.congr`). The gate
also recorded 355 source declarations without a target counterpart (346 that do not
depend on the classes and are used from the unchanged copy, and 9 listed in
`BoundedFragmentTests/dropped-allowed.txt`) and reported 54 new target declarations. The class-free-copy
count of 1 is a warning, not a failure: `Census.lean`'s own `lookup_zip_map` shares its name
with a con-leche theorem that does not depend on the classes and has a different statement.
(The run's `PATCH-DETAIL` line separately records 4 informational warnings about binders
and arguments.) The check has planted
controls that it must report. Code reviews made for this project (not published) read the
statements against con-leche's; they are not proofs.

## What was measured

The figures are entered by hand from the logs of this project's runs, in throwaway Linux
containers; the logs and the script that ran them are not published. The name of each check is
beside its figure. The build run was made on the published copy (link 0.15.0, proved-core 0.18.0), with the generators' header comments
rewritten as the published ones: 451 checks, its own self-tests and planted controls among them, and all passed. It builds the modules of the full ✱9
file too; the rest of what is said of that file was checked in
[`kernel-acceptance/`](../kernel-acceptance/README.md#what-was-measured)'s runs. The code here has not changed since. It was built and tested again over proved-core 0.19.0, in the project's own copy, and all checks passed.

- **Same code as the work copy**: 235 published files equal the project's own copy with comments
  removed.
- **The vendored fragment** (`vendored-fragment`): the unchanged copy of con-leche's
  fragment is checked against its `SHA256SUMS`, and that file against a pinned digest, before
  anything reads it.
- **Sources** (`source-scan`, `license-headers`, `import-boundaries`, `link-source-scan`,
  `link-license-headers`): 91 `.lean` files scanned in the core package and 128 in `link/`, with no `sorry`, no axiom
  declaration and none of the other forbidden words outside comments (a text test, with its
  limits). Of the 71 modules under `BoundedFragment/`, 32 are edited copies of con-leche modules,
  each naming its source file, and 39 are not (those whose headers say so, 14 in `Eta/` among them, follow con-leche's text in parts); the core imports nothing outside Lean and
  con-leche's fragment.
- **Builds** (`build:BoundedFragment`, `build:BoundedFragmentTests`, `link:lib-build`,
  `link-mathlib-from-source`): no error, and no warning in the sources of either package; the 322
  Mathlib modules needed were built from source.
- **The comparison of the copied modules' declarations** (`patch-gate-real`,
  `patch-gate-control-set`, `allow-control-set`): the summary line above, with all 555
  places equal to the committed list. All 39 planted defects of the test fixture were reported, the 3
  planted in the lists of allowed differences and drops, and the 3 planted in the real copy.
- **Acceptance and the tie to the files**, for each of the four files that have a model theorem here: the proved core accepts
  the file (the first subject in the [proved core's own run](../proved-core/README.md#what-was-measured), the
  other three in this one); the generators, run on the file in the container, write `Decls.lean` and `A.lean`
  byte for byte as committed; the elaborated term's printed text equals the reader's own
  serialization of the file; and the file's sha256 is the one in the header of `Decls.lean`.
  Two of the four files, the first subject with and without `String`, are [in this repository](../finite-tower-acceptance/files/NOTICE.txt) since release 0.27.0; the two ✱9 files are not.
- **Statement scans** (`end-theorem-scan`, `link:scan`): in the printed statements of
  `model_exists` and the end theorems, every constant named like one of con-leche's
  judgments is con-leche's own; a planted fake judgment is reported.
- **Negative controls**, each of which came out as stated: `infer_sound` at a sort
  with only `k ≤ bound` must fail to elaborate while its twin with `k < bound` compiles; the
  bridge with `bound := N + 1` must fail at the two laws it should; the census of each
  subject at bound 2, and with a needed pair removed, must evaluate to `false` (`QF`'s census
  passes at 2 and must fail at 1). For the no-proof-of-`False` statements:
  the hypotheses on the term can be met (the identity on propositions, of type
  `∀ p : Prop, p → p`, meets them), and in an environment that stores an assumed proof of
  `∀ p : Prop, p` the statement is proved false.
- **The theorem for every file** (`link:test:EveryFile…`, `link-control:EveryFile…`): the five test files compile. Three files that must fail do, each with a
  twin that compiles. Two of them give `every_file_3` half of the check, acceptance alone or the level check alone; the third claims `Good` from a proof of its
  first form, of a file whose one theorem is false. The same files prove that each claim is false (the first given that the proved core accepts a
  one-line file, which is evaluated there, not proved).
- **The theorem for files with Lean's own axioms** (`link:test:Axioms.…`, `build:BoundedFragmentTests`): the four test files of the link package compile, and so do `ChoicePins.lean` and `QuotPins.lean`. So the written-out constants equal those of Lean 4.36.0, and wrong ones that these
  files hold are told apart from them; and `GoodWith` is proved of a file with Lean's three standard axioms and its four quotient constants, and proved false of the files it should be false of.
- **The theorem about the bytes of a file** (`link:test:Bytes`, `link-control:Bytes…`): the test file compiles. It proves that the theorem's statement would be false with any one of three parts taken out of the yes: that the bytes are what the exporter writes, that the declarations are what the records say, and the check of the
  declarations. Three files that must fail do, each with a twin that compiles; each gives `verifyBytes_yes` a yes without one of the three. Two test files more (`LeftOutNames`, `LeftOutBinders`) prove the like of the second half, for the two parts named [above](#the-bytes-of-a-file).
- **The bridge** (`link:test:BridgeShape`): all 54 fields of the
  bridge's classes agree with bounded-chain's, and a control with swapped fields is reported.
- **Axioms** (`axioms`, `link-axioms`): 71 required names printed in the core and 170 in the
  link package; none goes beyond `propext`, `Classical.choice` and `Quot.sound`.

## The files

| Files | What they hold |
|---|---|
| `BoundedFragment/` | the edited copy (32 modules copied from con-leche's `whitepaper/Fragment/`, each saying what changed), `Below.lean` (the level invariant) and `Census.lean` (the level census) |
| `BoundedFragmentTests/` | `ChoicePins.lean` and `QuotPins.lean`, which compare the written-out constants with those of the Lean that builds the package, with a small checker that they use; the comparison of the copied modules' declarations and its controls and fixtures, the census tests, the lists of allowed differences and drops, and the list of names whose axioms are printed |
| `MustFail/` | negative controls that must fail, each with a twin that must compile |
| `link/BoundedFragmentLink/` | `Bridge.lean` (bounded-chain's classes to ours), `EndToEnd.lean` (the general forms and the first subject's end theorems), `StringKeptEnd.lean`, `Star9End.lean`, `QFEnd.lean` (the other files' models), `NoProofOfFalse*.lean`, `StringKeptNoProofOfFalse.lean`, `Star9NoProofOfFalse.lean` (no proof of `False`), `*Census.lean` (their level census and coverage; the first subject's is in `EndToEnd.lean`), `FirstSubjectExact.lean` and `BlockAnns.lean` (which annotations each block's comparison removes), and `FirstSubject/`, `StringKept/`, `Star9/`, `QF/`, `Star9Full/` (each file as a Lean term and its listed level values, generated). `Star9FullCensus.lean` also says which statement is stored as ✱9·31. `PStar2/` and `PStar54/`: two chapters of the Principia formalization in the same form (`PStar54/` without a list of level values), for [`kernel-acceptance/`](../kernel-acceptance/README.md#two-chapters-of-the-principia-formalization); no theorem here is about them |
| `BoundedFragment/Axioms/`, `Quot/`, `Choice/` | new, but for the passages that their headers name: Lean's three standard axioms and quotient constants written out, what may be stored without con-leche's check, and the proof that a model extends by it |
| `BoundedFragment/Eta/`, `link/BoundedFragmentLink/Eta/` | con-leche's rules with structure eta, that they are sound, and what a yes with structure eta says of a file; `BoundOfBytes.lean`: what a yes covers |
| `link/BoundedFragmentLink/OpaqueBytes.lean` | what a yes says of a file's opaque constants |
| `link/BoundedFragmentLink/Axioms/SparingStatement.lean`, `Sparing.lean` | how projections are written out, and which reading covers most |
| `link/BoundedFragmentLink/Axioms/`, `link/BoundedFragmentLinkTests/Axioms/` | the theorem for files with Lean's own axioms, what follows from it, and its tests |
| `BoundedFragment/ProjField.lean`; `link/BoundedFragmentLink/Bytes.lean`, `Projections.lean`, `Parts.lean`, `Axioms/BytesMeaning.lean`, `OneModel.lean`, `ProjectionsInFile.lean`, `LiteralsInFile.lean` | the theorem about the bytes of a file, and the values of what is written for projections, numbers and strings |
| `link/BoundedFragmentLink/EveryFile.lean`, `StaysBelow.lean`, `FalseStatement.lean`, `ConstructorsApart.lean`, `EnvGrows.lean` | the theorem for every file; the covered level values, without a list; the false statements excluded, as shapes; that closed, well-typed terms that are apart have different values, if both are within the bound; con-leche's judgments in a larger environment |
| `link/BoundedFragmentLinkTests/`, `link/MustFail/` | tests and controls of the theorem for every file (`EveryFile*.lean`), the bridge's shape test, the census controls of every file, the statement scan, the controls of the no-proof-of-`False` statements, measurements, and files that must fail to compile |
| `link/FirstSubjectGen.lean`, `link/SubjectGen.lean`, `link/Scripts/` | the generators of the `Decls.lean` files (the first subject's, and the general one for the others), the generator of `FirstSubject/A.lean`, and the round trip; the generator of the other `A.lean` files is `BoundedFragmentLink/SubjectAGen.lean` |

## Building

Both packages use the toolchain named in [`lean-toolchain`](lean-toolchain) (Lean 4.36.0;
install with [elan](https://github.com/leanprover/elan)) and the copy of con-leche's
fragment in `../proved-core/vendor/con-leche-fragment-4d39834/`, by path. The core needs
nothing else. In this directory:

```sh
lake build                                     # the edited copy, the invariant, the census, model_exists, and the rules with structure eta
lake build BoundedFragmentTests                # the tests that compile
lake env lean MustFail/InferSoundAtBound.lean  # must fail
lake env lean MustFail/InferSoundAtBoundTwin.lean  # must compile
```

The link package also needs Mathlib at commit `fc4f59e` (tag `v4.36.0`, fetched by Lake),
and `../bounded-chain/` and `../proved-core/` by path. In `link/`:

```sh
lake build                                     # the bridge, the files, the end theorems
lake build BoundedFragmentLinkTests.BridgeShape BoundedFragmentLinkTests.BridgeZF BoundedFragmentLinkTests.EndToEndControls
lake env lean MustFail/BridgeWrongBound.lean   # must fail
lake build BoundedFragmentLinkTests.EveryFileTiny BoundedFragmentLinkTests.EveryFileTwo BoundedFragmentLinkTests.EveryFileZeroOne
lake build BoundedFragmentLinkTests.EveryFileControls BoundedFragmentLinkTests.EveryFileDegenerate
lake build BoundedFragmentLinkTests.Axioms.PropextFile BoundedFragmentLinkTests.Axioms.PropextOnly BoundedFragmentLinkTests.Axioms.QuotFile BoundedFragmentLinkTests.Axioms.LeansOwnTests
lake env lean MustFail/EveryFileNoBound.lean   # must fail
lake env lean MustFail/EveryFileNoAccept.lean  # must fail
lake build BoundedFragmentLinkTests.Bytes
lake env lean MustFail/BytesNoCheck.lean       # must fail
lake env lean MustFail/BytesNoSays.lean        # must fail
lake env lean MustFail/BytesNoWritten.lean     # must fail
lake build BoundedFragmentLinkTests.LeftOutNames BoundedFragmentLinkTests.LeftOutBinders
lake env lean BoundedFragmentLinkTests/EtaAxioms.lean # compiles only if two theorems on structure eta use no axioms but Lean's three
```

Typed as above, `lake build` fetches Mathlib's prebuilt cache (about 9,100 files) and builds no
Mathlib module itself. With `MATHLIB_NO_CACHE_ON_UPDATE=1` set, the Mathlib
modules needed are built from source, as in the runs under *What was measured*. The
commands above were run as typed on a fresh copy of the published files; each came out
as its comment says.

The comparison of the copied modules' declarations, the controls, the regeneration and round trip of the four files that have a model theorem here and
the axiom prints are run by this project's build script, which is not published.

The comments of the published files were rewritten from the project's work copy, and so
were the reason fields of the four `*-allowed.txt` lists (the check prints a reason and
never compares it); the code is the same (*What was measured*). The generators'
header strings are code and were left as written: run here, they write a header comment
with version numbers and dates, and in `Decls.lean` the input's name as the caller gives it, so their output differs
from the committed `Decls.lean` and `A.lean` files in that comment only. (In link 0.4.2 that
comment also named an unpublished design record.)

## Licence

The 32 modules under `BoundedFragment/` that are copied from con-leche's
`whitepaper/Fragment/` are under con-leche's licence, Apache-2.0 only, not under the MIT
option: each says so in its licence tag, names the con-leche file it copies, and says what
was changed. So are `BoundedFragmentTests/GateFixture/Src.lean` and `Tgt.lean`, whose
class fields are adapted from con-leche's; `BoundedFragment/Census.lean`, two lemmas of which restate con-leche's; in `BoundedFragment/` also `ProjField.lean`, one lemma of which restates con-leche's, modified, and `Axioms/Given.lean`, `Axioms/Layer.lean`, `Quot/Install.lean`, `Quot/Laws.lean`, `Quot/Model.lean` and `Choice/All.lean`, each with lemmas or passages of proofs that restate con-leche's, as its header says; `Axioms/LeansOwn.lean`, `Quot/Decls.lean` and `Choice/Decls.lean` there, and `BoundedFragmentTests/QuotPins.lean` and `ChoicePins.lean`, which restate types and statements of Lean's own library (Apache-2.0), as their headers say; and in `link/BoundedFragmentLink/` `StaysBelow.lean`, `ConstructorsApart.lean`, `Axioms/CoveredRec.lean`, `Axioms/Sparing.lean` and `Axioms/SparingStatement.lean`, which restate some of con-leche's lemmas, one of its definitions and some of its rules, and
`NoProofOfFalse.lean` and `NoProofOfFalseRun.lean`, in which one step of a proof is con-leche's, modified, and `EveryFile.lean`, `Axioms/GoodWith.lean` and `Axioms/OneModel.lean`, which repeat part of its proof of
`model_exists`, modified; and the 14 files of `BoundedFragment/Eta/` and the 8 of `link/BoundedFragmentLink/Eta/` whose headers say so: a copy of con-leche's rules with one more, and what follows its definitions and proofs, modified. con-leche's `LICENSE` is beside them, as
[`LICENSE-con-leche`](LICENSE-con-leche). Everything else here, `BoundedFragment/Below.lean`
and the rest of the link package included, is MIT OR Apache-2.0, at your option, as
is all material written for this project (the repository README's *Licence* section), except
that the generated `Decls.lean` files in `link/BoundedFragmentLink/` also hold definitions of
Lean's own library, written out as data; those are under Lean's licence, Apache-2.0, and the
MIT option does not cover them. The two in `PStar2/` and `PStar54/` are under Apache-2.0 only as whole files ([NOTICE.txt](../subjects/principia-11.0.0-8d0f35b/NOTICE.txt)). This project is not affiliated with or endorsed by con-leche's authors.
