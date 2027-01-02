# Progress

[&larr; back to the README](../README.md)

The current figures of this record. This page, the other pages under `docs/` and the charts
take each routine update; the README's hand-written text normally changes only at a major milestone, when a code
directory is first published, or to correct an error ([docs/maintaining.md](maintaining.md)).

<!-- generated:chart-milestones:start -->
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="charts/milestones-dark.svg">
  <img alt="Milestone chart: tiles show each of the 51 milestones in the order set, by its state now (42 met); a step line counts milestones by the date each was first met. Every milestone is also in the table of docs/progress.md." src="charts/milestones-light.svg" width="880">
</picture>
<!-- generated:chart-milestones:end -->

## Where it stands

**This project's checker is the proved core** ([proved-core/](../proved-core/README.md), version 0.19.0), published as alpha code. Lean proves that what its checking function accepts follows the rules of con-leche's proof fragment (milestones PC2 and
PC4), to which this project adds Lean's three standard axioms and quotient constants (EF4) and, for definitions and theorems in the second kind of yes since release 0.21.0, structure eta (EF9). The first line of its answer says which kind it is; the exit code is 0 for both. Where this page names no kind, a yes is one by con-leche's rules.

An older program came before it ([checker/](../checker/README.md), version 0.6.0), and this project has no soundness proof of that one. It is kept as history, with its results. The proved core
began as a re-implementation of its checks; since release 0.16.0 it accepts more ([below](#new-in-release-0160)).

### One theorem for every file

Since release 0.15.0 the proved core has a second command, `proved-core verify`. If the proved core accepts every declaration of a file, `verify`
looks at the universe levels that the file reaches, starting from each constant at level values 0. If it finds that they stay below 3, the bound is 3; if not, but below 4, it is 4. Otherwise it says no.
Since release 0.21.0 there is a second kind of yes, with structure eta ([below](#a-second-kind-of-yes-structure-eta)); this section and the next two are about a yes by con-leche's rules, the only kind before.
Since release 0.18.0 a yes also asks that the bytes of the file are what the exporter writes, and that some names are Lean's own ([below](#a-yes-is-about-the-bytes-of-the-file)). Since release 0.22.0 a file can have opaque constants. Here they stand as definitions; what else a yes says of them is [told below](#opaque-constants).
Lean proves what a yes means (milestone EF1). This is the full statement, in words, for a file with neither an axiom nor a quotient constant, called a *plain file* on this page; other pages give one short form of it, or point here. What changes for a file with Lean's own axioms or its quotient constants is in the [next section](#files-with-leans-own-axioms).

> **Suppose `proved-core verify` says yes to a file, at the bound N (3 or 4). Then:**
>
> 1. **The proofs.** Every theorem's proof, and every definition's value, has the type that the declaration states, by con-leche's rules for Lean,
>    given the declarations before it.
> 2. **A model.** The file's declarations have a model in Mathlib's set theory. It covers a constant at those level values at which the constant,
>    and everything it is built from, uses only sorts below N. Level values 0 are always among them. Two closed terms that are *apart* have
>    different values in the model, if both are *within the bound*.
> 3. **What the file states.** No theorem and no definition of the file has one of these three *false statements* as its type, as it is written:
>    `∀ p : Prop, p`; an inductive type of the file that has no constructor; an *equation* between two terms that are *apart*.
> 4. **What can be proved from the file.** No closed term *within the bound* has a type that con-leche's rules make equal to one of these false statements, if
>    that statement is itself a type *within the bound*.
>
> The words in italics:
>
> - *Within the bound*: every sort in the term is below N, and every constant in it stands at level values that the model covers. If the term
>   has level parameters of its own, this is asked at one choice of values for them, the same for all the terms spoken of.
> - *Apart*: two well-typed terms, each a constructor of an inductive type of the file with all its arguments, where that type is never a proposition, whatever
>   its level values. Either the constructors are two different ones of one type; or they are the same, and the terms in one of its fields are apart.
>   So `Nat.zero` and `Nat.succ Nat.zero` are apart, and so are 2 and 5 written in this way, and `true` and `false`.
> - *An equation* between `a` and `b`: by a type of the file that has the shape of Lean's `Eq`, whatever its name, or written `∀ P : A → Prop, P a → P b`.
>
> This is proved in Lean from its three standard axioms, for every list of declarations and every work budget. The model has three (or four) nested
> set-theoretic universes, which come from Lean's own type universes: in ZFC terms, like assuming that many inaccessible cardinals.
> It is about the checking function in Lean. That the compiled program computes that function, and that the file is read right, is trusted.

**Since release 0.18.0 the reading of the file is no longer trusted**: a yes is about the file's bytes ([below](#a-yes-is-about-the-bytes-of-the-file)). The last sentence of the statement is of the releases before.

The checking function is the proved core's, not that of the older program in `checker/`. The theorem is `verify_yes`, for a file without opaque constants (`verifyBytes_means` has the same for every file with this kind of yes); its clauses in Lean, and a few more facts that a yes gives, are in
[bounded-fragment/](../bounded-fragment/README.md#every-file).

**`0 = 1` as Lean itself writes it** is not built from constructors: the numerals are `OfNat.ofNat` with an instance. For a file with
Lean's own `Nat`, `Eq`, `OfNat`, `OfNat.ofNat` and `instOfNatNat`, point 4 excludes it: a theorem of the file is itself a closed term, and con-leche's rules make
this statement equal to `Nat.zero = Nat.succ Nat.zero`. That is proved separately (`EveryFileZeroOne.lean`).

**What a yes does not say:**

- that Lean's own kernel would accept the file: Lean may refuse the statement of a theorem, its proof, a definition or the file. The ways we know of are [in a table](what-a-yes-rests-on.md#what-leans-kernel-does-by-itself), most with a test file; there may be others. We know of no theorem with a yes
  whose statement Lean accepts and that is false for Lean. That is our reading and our tests, not a theorem. (Through release 0.17.0 a file could declare a `Nat.add` of its own and get a yes about that one, while Lean's kernel computes the usual addition by the name. Such a file gets no yes now, [below](#a-yes-is-about-the-bytes-of-the-file));
- that every false statement is excluded. In general nothing is said of one that is not of the three kinds, nor made equal to one by con-leche's rules. This much is proved, for any
  statement A (`Good.consistent`): if a closed term within the bound has a type that reduces to `A → E`, where E is one of the three false statements and is itself a type within
  the bound, then no closed term within the bound has a type that con-leche's rules make equal to A. An equation in a type that is a
  proposition at some of its level values, such as one declared in `Sort u`, is not among the three kinds, even where the type is used as data;
- that nothing proves a false statement that is not itself within the bound. Point 3 excludes such a one only as the type of a theorem or a definition, as it is written;
- that a statement in the file means what its name suggests. One of the test files in [verify-tests/](../verify-tests/README.md) calls an always-true type `Eq` and proves `Eq Two Two.a Two.b` with it, for
  a type `Two` with the two elements `a` and `b`. It gets a yes, rightly, and the program then says that the file has no equality of the shape of Lean's;
- that the model covers a constant at every choice of level values, or even at every choice below the bound. `def big.{u} : Sort (u+2) := Sort (u+1)` gets a yes at 3, and is covered
  at `u = 0` only. In the first subject, `List.below` is not covered at level values 0 and 2, though both are below 3;
- anything about the older program in `checker/`, about plain ZF, or about whether Lean is consistent. A model is not a derivation in
  Principia's system. The proof goes through this project's edited copy of con-leche's proofs, which con-leche's authors do
  not maintain and have not endorsed.

And a no says nothing about the file: it can be correct and use something the proved core does not support, need a larger
work budget, or reach a sort at or above 4. The search through the levels also has a largest number of steps. If it stops there, `verify` says that
the bound is not decided, and that is a no in the sense of the theorem.

Nor is an answer always quick. The work budget is for each declaration, so a file with many hard ones can take long, and some of the work is not
charged to it ([proved-core/](../proved-core/README.md#what-a-run-costs)). That can delay an answer; it cannot make a wrong yes.

**The same statement for the four files below, with no program involved (milestone EF2).** Lean proves points 1 to 4 of each file at the bound 3, with
no hypothesis. That includes the file with all 28 propositions of ✱9, which the proved core did not accept until release 0.16.0. For that file it is
also proved that no closed term within the bound proves `0 = 1`, written with the file's own `Eq`, `Nat.zero` and `Nat.succ`. For the first subject the
statement says less than it seems to: that file has no type without constructors and no `Eq`, so of the false statements only
`∀ p : Prop, p` and equations written `∀ P : A → Prop, P a → P b` concern it. Since release 0.19.0 points 1 to 4 are proved, without assuming a program's verdict, of [two chapters](#two-chapters-with-a-proof-that-leans-own-kernel-checked) of the Principia formalization too (milestone EF7); since release 0.22.0 also of one file with [all numbered propositions of one of its releases](#all-numbered-propositions-of-one-release-with-a-proof-that-leans-own-kernel-checked) (milestone EF12).

### Files with Lean's own axioms

*Since release 0.17.0 (milestone EF4).* The theorem above is about plain files, and through release 0.16.0 a file with an axiom or a quotient constant got a no. Lean's library rests on three standard axioms, `propext`, `Quot.sound` and
`Classical.choice`. (Lean declares a few others, such as `sorryAx`; a file with one of those gets a no.) It also has four quotient constants, `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind`, whose meaning is built into Lean's kernel. `proved-core verify` now takes a file with any of the three axioms,
or with the four quotient constants, which must stand together, if they are Lean's own; and it names them in its yes. A file with any other axiom gets a no.

Lean proves what such a yes means. This is the full statement, in words. The words in italics are those of the [statement above](#one-theorem-for-every-file).

> **Suppose `proved-core verify` says yes, at the bound N (3 or 4), to a file with some of these axioms or with the quotient constants. Then:**
>
> 1. **What is named is Lean's own.** The yes names every axiom of the file, and the four quotient constants if the file has them. Each axiom has the statement that Lean gives it, and each quotient constant Lean's
>    type. What the statement speaks of (`Iff`, `Eq`, `Nonempty`, the quotient constants) is Lean's own too, and comes before it in the file.
> 2. **The proofs.** Every theorem's proof, and every definition's value, has the type that the declaration states, by con-leche's rules for Lean, given what comes before it in the file. The named axioms and
>    quotient constants may be used. con-leche's rules themselves accept no axiom and no quotient constant, so this is an addition of this project.
> 3. **A model.** All constants of the file, the named ones among them, have one model in Mathlib's set theory, at the level values of point 2 of the statement above. So each axiom's statement holds in the model. If the file has the quotient constants,
>    `Quot.lift f h (Quot.mk r a)` is `f a` in the model, for arguments of the right types, at all values below N of the two level parameters of `Quot.lift`. The named constants are covered at all level values below N, and at no others. Two closed terms that are *apart* have different values, if both are *within the bound*.
> 4. **Nothing false, in the sense of points 3 and 4 of the statement above.** No theorem and no definition of the file has one of the three *false statements* as its type, as it is written. And no closed term *within the bound* has a type that con-leche's rules
>    make equal to one of them, if that statement is itself a type *within the bound*. Both hold whichever of the named axioms and constants a proof uses.
>
> That the axioms hold in the model, and that `Quot.lift` computes there where the file has it, is proved, not assumed: the yes is the only hypothesis. The proof is made in Lean from the same three axioms, for every list of records and every work budget, and the model
> rests on Lean's own type universes, as above. So it does not show that Lean, or its axioms, are consistent.
> It is about the checking function in Lean. That the compiled program computes that function, and that the file is read right, is trusted.

Since release 0.18.0 the reading of the file is not trusted any more ([below](#a-yes-is-about-the-bytes-of-the-file)).

The theorem is `verifyWith_yes`, again for a file without opaque constants, and the statement in Lean is the structure `GoodWith`, in [bounded-fragment/](../bounded-fragment/README.md#files-with-leans-own-axioms). For a plain file it says what the theorem above says, neither
more nor less (`goodWith_nil_iff`).

Some details:

- **"Lean's own" is a comparison** with texts written out in Lean. The names of variables, and whether an argument is implicit, are not compared. That the texts are those of Lean 4.36.0, the Lean that builds these packages, is tested, not proved. The level
  parameters of the quotient constants, of `Quot.sound` and of `Classical.choice` must have Lean's names, `u` and `v`: a file with other names gets a no, though Lean would take it.
- **Two constants of ours.** For a file with the quotient constants the checking function stores two more. `Quot.lift` is defined by one of them, and that is how it computes. The other has the statement of `Quot.sound` for its type, which the proof about the model needs. The model has both. No declaration of the file may use or declare
  either: that is part of the theorem, since otherwise a proof could use `Quot.sound` without the yes naming it.

**What a yes does not say.** All that is [listed above](#one-theorem-for-every-file) is not said here either; so a yes does not say that Lean's own kernel would accept the file. Nor does it say which theorem of the file uses which axiom. An axiom that nothing uses is named too.

**One file with the theorems of the Principia formalization's release 11.0.0.** The subject is the
[formalization](https://github.com/willmcginnis/principia-mathematica-lean/tree/8d0f35b) at commit `8d0f35b`.

> **`proved-core verify` says yes, at the bound 4, to one file with 6,532 of the 6,599 theorems of this release.** So the statement above applies to it. The yes names all three axioms and the
> four quotient constants. The file holds the 6,532 theorems and everything they use, and each of its 10,233 records is the same as in the release's export. All 1,725 numbered propositions of volume I that this
> release proves, by its own count, are in it.
> The others are left out. 24 rest on a declaration that the program declines, for want of a rule that Lean's kernel has and con-leche's fragment has not, structure η, as far as we can tell. 43 rest on parts of Lean that the program did not
> read, nested inductive types and opaque constants.
> The run used a work budget of 200,000,000 steps for each declaration, ten times the usual one. At the usual one, `verify` says yes to a smaller file, cut in the same way, with 6,525 of these theorems. con-leche and nanoda accept both files too.

- **What is counted.** A theorem here is a theorem record of the release's export that one of the formalization's own modules defines, whatever its name. By our rule for identifying lemmas that Lean generates (for definitions, types and parts of
  proofs), 367 of the 6,599 are generated and 6,232 are written in the source. Of the latter, 482 are the formalization's checks of itself and 5,750 are other lemmas and results. So this is not a number of propositions of Principia. That number is 1,725, of the
  3,235 that volume I asserts, both as [the formalization counts them](https://github.com/willmcginnis/principia-mathematica-lean/blob/8d0f35b/docs/PROGRESS.md). Whether a Lean statement says what the printed proposition says is that project's question, and was not looked at here.
- **A model, not a derivation.** The formalization states a proposition of Principia in the form: this formula has a derivation in its version of Principia's system. That the file has a model does not by itself give such a derivation
  ([docs/approach.md](approach.md#pass-conditions-for-gate-u-lane-z-and-lane-p)).
- **Which theorems are left out, and why.** By structure η Lean's kernel takes a value of a structure for the same as the one built from its fields, a pair `p` as `(p.1, p.2)` for example. The program declines 13 declarations, and we put this down to that rule, needed in the declaration itself or in one that it uses. For two of them the program says that structure η is missing; for the other eleven, that a recursor did not reduce, which structure η might mend:
  `PM.Arity.two`, `PM.WithoutRed.Entries.no_all2`, `PM.Arity.rep_raise2`, `PM.combines_two`, `PM.QModel.relabel._proof_6`, `PM.QModel.relabel`, `PM.nth_apart_at_thinned`, `PM.comb_red2_iff_agree2`, `PM.qthm_relabel`, `PM.red2_of_generated`, `PM.red2_of_comb_dec`, `PM.nthAx_of_full` and `PM.WithoutRed.Tagged.even_`.
  24 theorems are among them or use them. The other 43 are lemmas that Lean generates for the types of a program in the formalization that searches for proofs. No numbered proposition is left out. Lean, con-leche and nanoda accept every one of these theorems.
- **With seven lines changed.** In a copy of the release, lines were changed so that such a value is taken apart before it is used. To a file with the 6,555 theorems of the copy that the program reads, all but the 43 generated ones, `verify` says yes. The changed lines are all inside proofs, and every theorem written in the source keeps its statement; some lemmas that Lean generates from these proofs and numbers itself do not, and one of them is gone. The changes are not part of the release.
- **How the file was made and compared.** As for [release 3.0.0](#2231-theorems-of-the-principia-formalization-in-one-file): a slicer cuts the export down to a list of theorems and all they use, and another program compares every declaration record of the file with the
  one of that name in the export. The programs and the steps are in [principia-file/ as release 0.17.0 of this repository has it](https://github.com/willmcginnis/proof-checking-across-foundations/tree/6031574/principia-file).

**The runs**, one of each, with proved-core 0.11.2 as in this project's own copy (the published one differs in comments only):

| File | Declaration records | Work budget | `verify` | Its memory | con-leche `4d39834` | nanoda `7aa17cf` |
|---|---|---|---|---|---|---|
| 6,532 theorems of the release | 10,233 | 200,000,000 | yes, at the bound 4 | 1,252 MiB | accepts | accepts |
| 6,525 theorems | 10,220 | 20,000,000, the usual one | yes, at the bound 4 | 542 MiB | accepts | accepts |
| every theorem that the program reads | 10,282 | 200,000,000 | no: 13 declarations declined | 1,248 MiB | accepts | accepts |

No times are given: the machine had other work.

**Small files, right and wrong.** The command was tried on 92 small files, each beside con-leche and nanoda. Two of them have neither an axiom nor a quotient constant. In the wrong ones an axiom has another statement or name, stands over an `Eq`, `Iff`, `Nonempty` or `Quot` that is not Lean's, comes before what it speaks of, or
comes twice; or the quotient constants are altered, out of order or incomplete; or the axioms are right and a proof is wrong; or, beside an axiom or the quotient constants, a declaration uses or takes a name that the program keeps for itself. None of the wrong ones gets a yes. In our tests nanoda accepted altered well-typed statements under permitted axiom names, and refused axioms marked unsafe. So it accepts a proof of a false statement from a `Quot.sound` without its premise, and
`verify` does not. Then each axiom and quotient constant, and the types and rules of `Iff`, `Eq` and `Nonempty`, were changed at one place at a time in four files with a yes, in a fixed set of ways. In 6,137 trials of single changes, counting repeated inputs, none got one. These tests are in [verify-tests/](../verify-tests/README.md).

### A yes is about the bytes of the file

*Since release 0.18.0 (milestone EF5), with proved-core 0.14.3. About a yes by con-leche's rules; for the second kind see [the next section](#a-second-kind-of-yes-structure-eta).* The two statements above are about declarations. That a program had read these from the file as they stand there was trusted. Now a yes is about the file's bytes. This is the full statement, in words.

> **Suppose `proved-core verify` says yes to a file, at the bound N (3 or 4). Then:**
>
> 1. **The bytes are one export.** There are a header and a list of records for which the exporter lean4export writes exactly the bytes of the file, from the first to the last, in its format 3.1.0. There is no other header and no other list of records for which it writes these bytes. Each record stands after those that it
>    speaks of.
> 2. **What was checked is what the records say.** The checked declarations are those of the records: the same constants in the same order (but `Quot.lift` and `Quot.ind`, which a file may have either way round), each with the name, the level parameters, the statement and the proof, or the type and the value, that its record gives. A name is taken as its text, and
>    no two names of the file have the same text. Projections, numbers and strings are written out as other terms (point 4).
> 3. **The statements above hold of these declarations**: for a [plain file](#one-theorem-for-every-file) the first one, points 1 to 4; for a file with Lean's own axioms or quotient constants [the second](#files-with-leans-own-axioms), points 1 to 4.
> 4. **What is written out means the same**, in one model, which is as point 3 says. Where the file has a projection `s.k`, in a statement, a proof, a value, or the type of an inductive type or of a constructor, the term written for it has the value of field `k` of `s`, or it is a proof; this is said at the level values that the model covers. The same holds of any other term that is written in this way for a projection of a structure of the file, if it is well typed, it and the types of its variables are *within the bound*, and the variables have values of these types.
>    For every number the file declares Lean's own `Nat`, and the term for the number has the type `Nat` and the value of `Nat.succ` applied so many times to `Nat.zero`. For every string it declares Lean's own `String.ofList`, `Char.ofNat`, `List` and `Char` too, and the term has the type `String` and the value of `String.ofList` of the list of its characters. A number has at most 10,000 digits, a string at most 10,000 characters.
> 5. **Seventeen names mean what Lean's kernel takes them for.** Lean's kernel computes `Nat.succ` and fourteen operations, `Nat.add` for one, by their names, whatever a file declares under them, and it compares constants called `Bool.true` by the name alone. If the file declares one of these or `Nat.zero`, it is Lean's own: the same as in the library of
>    Lean 4.34.1 or of 4.36.0, with all it is made of (of a theorem among these, its statement; its proof is checked, but not compared). And no constant is called `_nested`, or has a name that begins with `_nested.`, which the kernel keeps for itself.
>
> This is proved in Lean from its three standard axioms, for every list of bytes and every work budget. The yes is the only hypothesis. It is about the function that the program runs on the bytes. The statement does not speak of a reader: how the program found the records does not matter.

**A file with opaque constants:** in point 2 each of them is a definition. Of such a file this statement is always told with [another one](#opaque-constants), which says that what follows them passes the rules without their values.

The theorem is `verifyBytes_means`. The definitions that it rests on, and that have to be read to judge it, are listed [on a page of their own](what-a-yes-rests-on.md#the-theorem).

**What is still trusted:**

- that the program was given the bytes of the file, and that the compiled program computes the function that the theorem is about;
- that lean4export wrote what Lean holds, and that [`ExportFile.lean`](../proved-core/ProvedCore/ExportFile.lean) describes its format and says of each record what Lean means by it;
- that Lean's kernel takes a number and a string as point 4 has it, that the two texts we compare with are parts of Lean's library, and that the names of points 4 and 5 are all those whose name alone gives them a meaning to Lean's kernel. The last is a [reading of the kernel's source](what-a-yes-rests-on.md#the-names-in-the-kernels-source);
- that no projection is written out in a way that makes the yes cover less than it could: the bound, and the level values the model covers, are counted on what is written out. Since release 0.21.0 this is trusted only if the answer has no line that begins `with the widest cover:` ([below](#what-a-yes-covers-and-how-projections-are-written-out));
- the printed answer, but for this: what the program is about to print has the exit code 0 only for a yes, and then its lines that begin `bound:`, `axioms:`, `quotient constants:` and `theorem:` are the right ones, and the first line says which kind of yes it is. That is proved; how a line is escaped and printed, and how the arguments are read, is trusted;
- Lean's kernel, for the proof itself.

Apart from that choice of a universe level, our reader is not among these. [A table](what-a-yes-rests-on.md#what-unproved-code-chooses) goes through every choice that it makes, and says what happens if one is made wrongly.

**What a yes does not say.** All that the [first list](#one-theorem-for-every-file) has, Lean's own kernel first, is not said here either. Nor does it say:

- **that the file is complete.** The format has no end mark. A file that is cut off at the end of a line is a shorter export, and can get a yes, about what is left. The program prints the number of theorems and the last declaration, to be compared with what was exported;
- that what the header says of the exporter and of Lean is so, that a term which no declaration uses is well typed, or that the lists `all` in a record are right.

And a file that is not written byte for byte as lean4export writes it gets a no, whatever it says. Many such files can be rewritten with [`as_exporter.py`](../tools/verify-bytes/README.md).

That Lean's kernel compares `Bool.true` by the name alone is known upstream: [lean4 issue 17202](https://github.com/leanprover/lean4/issues/17202), closed there as not planned.

**Tests.** They are runs of compiled code, which the theorem does not cover.

- **Files written otherwise.** One export was written a little otherwise in 59 ways: spaces, another order of keys, a record twice or out of order, a number left out, escapes, bytes at the end, a cut file. None gets a yes. 15 right copies get one, some with names that need escapes.
- **One byte changed.** At each byte of an export of 17 KB six edits were made: left out, doubled, the next value, the digit 0, a space, a quotation mark. Of the 99,991 files that this made, 1,706 get a yes. Each of these is itself written as the exporter writes, by a second program of ours: the edit changed a letter of a name, for example, or of what the header says of Lean.
- **A program that misreads.** The reader was changed on purpose, in a copy, so that it takes the last theorem of the first subject for the one before it, gives names another text, takes theorems for definitions, or writes a wrong term for a projection. The proofs do not mention this code. Each time the reader and the check were compiled again, and a test program put the file concerned to the function that `verify` calls: it found no bound, so there is no yes.
- **Choices made wrongly.** In [the table](what-a-yes-rests-on.md#what-unproved-code-chooses) of what unproved code chooses, nine wrong choices of the kinds in rows 1, 6 and 8 were made in that copy, one at a time: another version read in the header, the two parts of an application exchanged, the last record lost; for a projection another motive, the parameters in the wrong order, another universe level, another type of a binder, and a needlessly high level; and no budget for the projections. For eight there is no yes. The needlessly high level gives one: at the bound 4, where the right program says 3. And with every refusal of the reader's own switched off at once, 74 of 270 files get a yes: the 72 that get one from the program as it is; a right file
  with a long name; and one with a projection that Lean does not allow, of which what a yes says is still true.
- **What Lean's kernel does by itself.** 43 files were put to `verify` and to Lean's kernel, nanoda and con-leche ([the table](what-a-yes-rests-on.md#what-leans-kernel-does-by-itself)).

The programs that write these files are in [tools/verify-bytes/](../tools/verify-bytes/README.md), but for the changed readers and the edits of one byte, which are not published. [verify-tests/](../verify-tests/README.md) runs the first and the last group, without nanoda and con-leche.

### A second kind of yes: structure eta

*Since release 0.21.0 (milestone EF9), with proved-core 0.16.0.* Lean's kernel has a rule called **structure eta**: a value of a structure is the structure's constructor at the value's fields. So a pair `p` is `(p.1, p.2)`, and any two values of a type like `Unit`, which has no fields, are the same. On these pages *con-leche's rules* are those of its published proof fragment, at commit `4d39834`, and these do not have this rule. (con-leche's own checker, a larger program, has one.)
Through release 0.20.0 a file with a proof that needs structure eta got no yes. Now `proved-core verify` looks at a file a second time, by con-leche's rules together with structure eta, if it rejected no declaration and all that it declined, up to the first declined definition, are theorems and definitions in whose check this rule would have been asked. So there are two kinds of yes, and a file gets at most one of them:

| | A yes by con-leche's rules | A yes with structure eta |
|---|---|---|
| The first line of the answer begins | `ACCEPTED: all` | `ACCEPTED: yes, with structure eta: all` |
| Definitions and theorems follow | con-leche's rules | con-leche's rules together with structure eta |
| Inductive types follow | con-leche's rules | con-leche's rules |
| The theorem that says what it means | `verifyBytes_means` ([above](#a-yes-is-about-the-bytes-of-the-file)) | `verifyBytes_means_eta` |
| Beside that | | a line names the definitions and theorems that were declined without the rule |
| Exit code | 0 | 0 |

A yes of the first kind means what it meant before, by the same theorem. The second look comes only after a no of the first, so a file that has a yes by con-leche's rules keeps it. The exit code does not tell the two apart: whoever wants the first kind alone has to read the first line.

> **Suppose `proved-core verify` says yes, with structure eta, to a file, at the bound N (3 or 4). Then points 1 to 5 of the [statement about the bytes of a file](#a-yes-is-about-the-bytes-of-the-file) hold of it, with these changes and no others:**
>
> - **The proofs.** That a theorem's proof, or a definition's value, has the type that the declaration states is so by con-leche's rules together with structure eta. Each inductive type passes con-leche's rules alone, as before.
> - **The terms spoken of.** Where that statement speaks of terms that are well typed, or equal by con-leche's rules, this one means these rules together with structure eta, so it speaks of more terms. Every condition there stands: what has to be *within the bound*, what a *false statement* is, and which level values the model covers.
>
> All the rest is the same: the bytes and the records, the named axioms and quotient constants, the model and the level values that it covers, the numbers and strings, and the seventeen names.
>
> This is proved in Lean from its three standard axioms, for every list of bytes and every work budget. The yes is the only hypothesis. It is about the function that the program runs on the bytes.

The theorem is in [`Eta/BytesMeaning.lean`](../bounded-fragment/link/BoundedFragmentLink/Eta/BytesMeaning.lean). A table in [`Eta/File.lean`](../bounded-fragment/link/BoundedFragmentLink/Eta/File.lean) sets its clauses beside the older ones. What is trusted is what [was trusted for the other kind](#a-yes-is-about-the-bytes-of-the-file); the rule adds nothing to that list, since it is proved sound.

**The rule, exactly.** [`Eta/Rules.lean`](../bounded-fragment/BoundedFragment/Eta/Rules.lean) is a copy of con-leche's list of rules with one more, which is marked there: a term `t` of a structure type reduces to the constructor at the type's parameters and the projections of `t`. The rule is this project's addition to con-leche's fragment, whose authors have not endorsed it.
Lean proves that whatever con-leche's rules derive is derived with it too, and that the rules together are sound, as long as the universe levels of a term, and of the types of its variables, stay within a bound ([`EtaSound.lean`](../bounded-fragment/BoundedFragment/Eta/EtaSound.lean)). In every model of the declarations that has what the rules need, and whatever values of their types the variables have, this holds: a term to which the rules give a type has a value in the value of that type; and two terms that the rules make equal have the same value, if both have a meaning in the model and neither has the one value that all proofs share. con-leche proves the same of its own rules, without a bound.
The rule asks of the structure type that it has one constructor, no indices and no recursive field; that it is not a proposition at every level value; that no field lives in a higher universe than the type; and that its recursor can eliminate into every sort, or all its fields are propositions. The program also asks for at most 256 fields.

**Where it is narrower than Lean's.** Lean's kernel uses structure eta in three places, by our reading of its source, and the program uses the rule in the same three. But some files that need it and that Lean's kernel accepts get no yes here. We tried two. One has a structure that is a proposition at some level values only and has a field that is data, `structure Box.{u} (α : Sort u) : Sort u where val : α`. The rule does not apply to it, and its projection cannot be written out by con-leche's rules either. (Lean's front end refuses this universe for a structure with a field; we handed it to the kernel.) The other has an inductive type whose own check needs the rule. There may be others.

**What a yes with structure eta does not say.** All that is [listed for the other kind](#a-yes-is-about-the-bytes-of-the-file) is not said here either: not that Lean's own kernel would accept the file, for one, and not that the file is complete. Nor is it a yes by con-leche's rules alone: by these the program declined the file.

**What it brings, as measured:**

- **Lean's library.** An older version of the program was asked for 3,935 theorems of Lean's own library, those with a name in `Nat` or `List` that its reader could take. 143 of them had no yes, 137 of these for a declaration that was declined. All 137 have a yes with structure eta now, and none of the others lost its yes: 3,929 of the 3,935 have a yes, in 50 files, 22 of these with structure eta. con-leche and nanoda accept each of the 50. The other six theorems need a larger budget for writing out projections. That run was of proved-core 0.15.0.
- **The Principia formalization.** Of the seven declarations of [release 13.0.0](#release-1300-of-the-principia-formalization) that version 0.14.4 declined, four are accepted with the rule: `PM.Signif.condIs_settled`, `PM.Signif.samePattern_mem._f`, `PM.Signif.check_couples` and `PM.raise_needs_every_family`. In [release 14.0.0](#release-1400-of-the-principia-formalization) five declarations need it, in [release 16.0.0](#release-1600-of-the-principia-formalization) 49.
- **The Lean Kernel Arena.** Four of its tests, among those that con-leche carries, had no yes before and have one with structure eta: `073_typeSingletonRecReduction`, `105_unitEta1`, `106_unitEta2` and `109_structEta`.
- **Small files.** Of 33 files made for this, the 20 that need the rule get a yes with structure eta, the 3 that do not need it get one by con-leche's rules, and the 10 that must not get a yes get none.

**A definition on which the programs differ.** This one gets a yes with structure eta:

```lean
def major.{a} (x : PUnit.{a}) (A : Type) (y : A) : PUnit.rec (motive := fun _ => Type) A x := y
```

Lean's own kernel accepts it too: Lean 4.34.1 compiled it, and `leanchecker` of Lean 4.36.0 accepts its export. con-leche (`4d39834`) and nanoda (`7aa17cf`) refuse it: con-leche reports a type mismatch in the definition, nanoda stops at a failed assertion that two terms are equal. `PUnit.{a}` is a proposition when `a` is 0 and not otherwise, and we think that this is where the programs part; that is our reading of their answers, not of their code.
A newer con-leche, the one that comes with Lean 4.38.0-rc2, accepts it.
We report it as what these versions of these programs do, not as a fault of any of them. The theorem above covers our yes. The file is [`eta-major.ndjson`](../verify-tests/README.md#two-files-with-a-yes-with-structure-eta).

**What it costs.** A file that con-leche's rules settle is not looked at twice. In the second look a declaration is checked again only when it was declined, or when it comes after a declined definition; so a file with a declined definition near its beginning can be checked almost whole a second time. The second look ends at the first declaration that it does not accept. If the second look took more steps than one declaration is allowed, or checked any declaration again by con-leche's rules, a line of the answer says how much it did.

### Opaque constants

*Since release 0.22.0 (milestone EF11), with proved-core 0.18.0.* Lean's `opaque c : T := v` declares a constant `c` of the type `T`. Lean checks the value `v` and then hides it: to what follows, `c` is a name with a type. Through release 0.21.0 a file with such a declaration got no yes. Now `proved-core verify` checks `v` as it does the value of a definition, and stores `c` without it. The yes has a line that begins `opaque constants:`, with their number and the names of the first twenty.

In the [statement about the bytes of a file](#a-yes-is-about-the-bytes-of-the-file) an opaque constant stands as a definition. **Taken alone, that would let a reader think that the file wrote `def`, or that later proofs used the value.** So of a file with opaque constants that statement is always told with this one:

> **Suppose `proved-core verify` says yes to a file. Take the declarations that the [statement about the bytes of a file](#a-yes-is-about-the-bytes-of-the-file) is about, for a yes with structure eta in [its form](#a-second-kind-of-yes-structure-eta). In that list each opaque constant of the file is a definition with the value that its record gives, so in the model it has this value, at the level values that the model covers. All that is said there holds; and of the same list:**
>
> 1. **Which constants are meant.** Those that the file's own records declare opaque, and no others.
> 2. **No value is needed.** Every declaration is *accepted* after the declarations before it, where each opaque constant among these has its name, its level parameters and its type, and no value.
> 3. **Another value would do as well.** Take one opaque constant of the file, and in the place of its value any other with which it is *accepted* there, the values of the opaque constants before it hidden. Then every declaration of the file, this one with its new value, is *accepted* again, whether the values of the opaque constants are hidden from later declarations or not. This says nothing of the universe levels: the bound N is counted with the file's own values, and with a value of higher levels the file may have a higher bound, or none, and so no yes.
> 4. **None of them is one that Lean's kernel knows by its value.** No constant of the two parts of Lean's library that a yes compares with is opaque in the file. These parts have the constants of point 5 of that statement, those that numbers and strings are written with, and all that these are made of.
>
> *Accepted* means: a definition or a theorem passes con-leche's rules, for a yes with structure eta together with that rule; an inductive type passes con-leche's rules, and its records agree with the type that is checked on the fields that the check compares, once certain annotations are taken off binders of the generated recursor; an axiom or a quotient constant is Lean's own; and a few conditions of the check hold, on the names `outParam`, `semiOutParam`, `optParam` and `autoParam`, whose value has to be the identity, and on two names that the check keeps for itself in a file with the quotient constants.
>
> This is proved in Lean from its three standard axioms, for every list of bytes and every work budget. The yes is the only hypothesis. It is about the function that the program runs on the bytes.

The theorems are `verifyBytes_hides` and, for a yes with structure eta, `verifyBytes_hides_eta`, in [`OpaqueBytes.lean`](../bounded-fragment/link/BoundedFragmentLink/OpaqueBytes.lean). What is trusted is what was trusted before. In a file without opaque constants points 1 to 4 say nothing new.

**What this does not say:**

- **that Lean's own kernel would accept the file.** With opaque constants there is one more way to a file with a yes that Lean refuses. When Lean's kernel looks at an inductive type, it takes `outParam`, `semiOutParam`, `optParam` and `autoParam` off binders' types, by name. The check does not do that in one place, the binder of the hypothesis of a function-valued recursive field, as in `mk (f : semiOutParam D → W) : W`. With `semiOutParam` opaque Lean refuses this type, and `verify` says yes; so do nanoda and con-leche ([row 14 of the table](what-a-yes-rests-on.md#what-leans-kernel-does-by-itself)). What the yes says is true of this file too;
- **that a file without a yes is wrong.** An opaque constant marked unsafe is declined. So is a file that declares a constant of point 4 opaque, also where Lean accepts it.

**Which theorems changed.** `verify_yes`, `verifyWith_yes`, `verifyBytes_yes`, `verifyBytes_means`, `verifyBytes_means_eta`, `verifyBytes_bound` and `verifyBytes_operationsEta` have the same text as in release 0.21.0. All but the first two now speak of files with opaque constants as well, because one definition under them, of what a record says (`DeclSays`), has a clause more; of any other file they say what they said. `verifyBytes_operations` has another text ([below](#the-arithmetic-of-leans-kernel)).

**Tests.** 61 tests of opaque constants, comparisons with `def` among them, were put to `verify` and to Lean's kernel, nanoda and con-leche. Every answer is the one written beside the file, and no file with a wrong proof has a yes from any of the four. Some of the wrong files use a hidden value; for each of these but one, on `Lean.reduceBool`, there is the same file with `def` for `opaque`, which is right. They are written by [`opaque_files.py`](../tools/verify-bytes/README.md); the test `opaque` of [verify-tests/](../verify-tests/README.md) asks the first two.

### What a yes covers, and how projections are written out

*Since release 0.21.0 (milestone EF10), with proved-core 0.16.0.* con-leche's rules have no projections, so for the check a projection `s.k` of the file is written out as another term. The file does not say all of that term: a motive, universe levels, parameters and the types of some binders are left open, and a program has to choose them. The bound of a yes, and the level values at which the model covers a constant, are counted on the terms written out. With a needlessly high level in one of them a yes would stay true, and could say less.
That our program's choices do not make a yes cover fewer level values was trusted. Now they are tested, after a yes of either kind, and a theorem says what follows. This is the full statement, in words. A *reading* of a file is a list of declarations that its records say, with some choice for each projection.

> **Suppose the function `verifyBytes` says yes to a file, of either kind, and a second function, `widestCover`, passes on its result. Then no other reading of the file that is *accepted*, in the sense below, covers more level values than the one that was checked.** That is: take any accepted reading of the same bytes. If, at some bound, a constant is covered at some level values in that reading, then it is covered at them, at that bound, in the reading that was checked.
>
> *Accepted* asks more of a reading than that it passes con-leche's rules together with structure eta. It means that each of its declarations, after those before it, meets these conditions:
>
> - **A definition or a theorem** passes con-leche's rules together with structure eta.
> - **An inductive type** passes con-leche's rules, without structure eta. It is neither mutual nor nested, and the check can read its description off its records (`specOfE`): they have the form that it knows, the counts in them are right, and there are not more fields or constructors than it takes. Its records agree with the type, the constructors and the recursor that are generated for the check, on the fields that the check compares, once certain annotations are taken off binders of the generated recursor; and each annotation taken off is declared earlier as the identity.
> - **An axiom** is `propext`, `Quot.sound` or `Classical.choice`, with Lean's own statement and Lean's names for its level parameters, after Lean's own constants that it speaks of. The quotient constants are Lean's own four, after Lean's own `Eq`.
> - **Names:** Each name is new where it is declared, those of the axioms and the quotient constants too. `outParam`, `semiOutParam`, `optParam` and `autoParam` are declared, if at all, as definitions whose value is the identity on the type argument, in one of the forms of `annIdentValB` ([`InductSpec.lean`](../proved-core/ProvedCore/InductSpec.lean)). In a file with the quotient constants no declaration has either of [two names that the check keeps for itself](../proved-core/README.md#axioms-and-quotient-constants), and none after them uses one.
>
> The reading that was checked is accepted in this sense, for a yes of either kind.
>
> This is proved in Lean from its three standard axioms, for every list of bytes and every work budget. The yes and the test are the only hypotheses. That the compiled program computes both functions, and reports the test rightly, is trusted.

The theorem is `verifyBytes_bound`, in [`Eta/BoundOfBytes.lean`](../bounded-fragment/link/BoundedFragmentLink/Eta/BoundOfBytes.lean); *accepted* is `Eta.FileOk`, in [`Eta/File.lean`](../bounded-fragment/link/BoundedFragmentLink/Eta/File.lean). If the test passes, the answer has a line that begins `with the widest cover:`. If it does not, a line begins `could not show that no other accepted reading` and names the declaration where the test stopped. The yes stands all the same, and that it covers no less than it could is then trusted, as before.

**What this does not say:**

- **that the bound in the answer is the least possible.** The theorem compares what readings cover. That the number N is the smallest is not said;
- **anything of a reading that is not accepted,** also if it passes con-leche's rules together with structure eta, or of a file without a yes.

**Tests.** The test passes on the five subjects of our own tests, on chapter ✱54 and on two files with the theorems of the formalization's release 13.0.0. Of two files, the test of a single projection (`projTest`) refuses each of 49 altered forms of 17 projection functions. A small file made for it shows the other line: a structure that is a proposition, with a number as its first field, of which the second field is taken.

### The arithmetic of Lean's kernel

*Since release 0.20.0 (milestone EF8); since release 0.21.0 `proved-core verify` asks this after a yes.* Lean's kernel computes fourteen operations on numbers by their names: `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.pow`, `Nat.gcd`, `Nat.mod`, `Nat.div`, `Nat.beq`, `Nat.ble`, `Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft` and `Nat.shiftRight`. At two numbers it uses its own arithmetic, not the definition that the file has. So a yes asks that each of them that the file declares is Lean's own ([above](#a-yes-is-about-the-bytes-of-the-file), point 5).
Do these definitions give the values that the names promise? For six of the fourteen this was proved before, on conditions of the same kind (`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.pow`, `Nat.beq` and `Nat.ble`). Now it is proved for all fourteen, and said of a file. This is the full statement, in words.

> **Suppose the function `verifyBytes` says yes to a file, by con-leche's rules, and a second function, `operationsCompute`, is true of its result. Then, for the declarations of this file:**
>
> 1. **The value of an operation.** Take one of the fourteen operations that the file declares, and two terms that *stand for* numbers m and n. By con-leche's rules the operation at these two terms stands for the value of Lean's function of that name at m and n; `Nat.beq` and `Nat.ble` reduce to `Bool.true` or to `Bool.false`, as Lean's function says. This holds at all numbers, and with any variables in scope.
> 2. **Whole terms.** Take terms made of *written numbers*, `Nat.succ` and those of the fourteen that the file declares and that give a number. Two such terms with the same value are definitionally equal by con-leche's rules, for example `Nat.add (Nat.add 1 2) 3` and `6`. And `Nat.beq` or `Nat.ble`, if declared, at two such terms reduces to the truth value that Lean's function gives.
> 3. **The numbers of the file.** Every number in the file is, as it is written out for the check, a *written number*.
>
> The words in italics:
>
> - A term *stands for* the number n if it reduces, by con-leche's rules, to `Nat.succ` of a term that does so in turn, n times, and then to `Nat.zero`.
> - A *written number* is `Nat.succ` applied n times to `Nat.zero`, or the term that the check has for the number n. Above 256 that term is made with `Nat.add` and `Nat.mul`, and it counts as a written number only if the types and the definitions of these two in the file, and the definitions of what computing with them unfolds, are, term for term, those that our proof has from Lean's library. A yes asks this of every file with such a number.
>
> This is proved in Lean from its three standard axioms, for every list of bytes and every work budget. The only hypotheses are the yes of `verifyBytes` and that `operationsCompute` is true of its result. That the compiled program `proved-core verify` computes these functions is trusted.

The theorem is `verifyBytes_operations`, in [`KernelOps.lean`](../proved-core/ProvedCore/KernelOps.lean). `operationsCompute` is what these pages call the second test. Since release 0.21.0 `proved-core verify` runs it after a yes: a line of the answer says that the file declares none of the fourteen, or names those it declares and says of all together whether the test passed. The yes does not depend on it. The theorem speaks of a yes by con-leche's rules; for a yes with structure eta `verifyBytes_operationsEta` says the same, of the values by con-leche's rules alone too.

**Since release 0.22.0 this theorem has another text in Lean, and by itself it is weaker.** It said that one function of ours, asked of the file's declarations, answers yes at the bound N. Now it says in its place what we took from that answer (`Accepted`): N is 3 or 4; every declaration is accepted after those before it, an axiom or a quotient constant by this project's own conditions; and the count of the universe levels passes at N, with every constant covered at level values 0. The statement above, in words, is the same. For a file without opaque constants the older text is still proved, as `verifyBytes_operations_noneOpaque`.
In a file with [opaque constants](#opaque-constants) the statement is about the declarations with the values there: with `opaque c : Nat := 5` it gives `Nat.add c 1` the value 6, which neither Lean nor the check does. With the values hidden, as in the check, points 1 and 2 are another theorem, `verifyBytes_operations_hidden`, with a test of its own that `verify` does not run. It says nothing of point 3.

**Why a second test.** Our proofs ask for the exact terms that our reader makes of the libraries of Lean 4.34.1 and 4.36.0. That a constant is Lean's own, as a yes has it, says a little less: it leaves open how a projection is written out ([here](what-a-yes-rests-on.md#the-theorem)), and some of these definitions have projections in them. Whether a yes alone gives the result is open.
A program of its own, `numbers-pieces-tests`, asks a file for the yes, of either kind, and runs the second test if there is one. In one run we tried 41 files. 33 of them have a yes, 2 of these with structure eta; all 33 pass the second test, and 19 of them declare one of the fourteen. The file with 7,848 theorems of the Principia formalization's [release 13.0.0](#release-1300-of-the-principia-formalization), asked at ten times the usual work budget, passes too; it declares eight of the fourteen. That file omits 60 of the release's 7,908 theorems. We know of no file with a yes that does not pass. A list of declarations made by hand, with one projection written out in another way, does not pass, though the core accepts it.

**What this does not say:**

- **anything about the kernel's own arithmetic.** The theorem compares the definitions in the file with Lean's functions of the same names. That the kernel, which is written in C++, computes the values of these functions is trusted; so is that these are all the operations it computes by name;
- **that everything the kernel does with numbers is covered.** Not covered are: that it takes `Nat.succ` off both sides of an equation; how it compares a number with a term that stands for no number, such as a bare variable; that it takes a large number for `Nat.succ` of the number before it, where the written terms are definitionally equal by con-leche's rules, but not the same term; an operation at a term that stands for no number; and the sizes past which it refuses to compute. ([Rows 2 and 4 of the table](what-a-yes-rests-on.md#what-leans-kernel-does-by-itself) are about two of these; what row 2 calls proved is the value in the model.)

Since release 0.24.0 the check too computes with all fourteen, by these theorems, in a file whose definitions are the ones that they are about. Before, it did so with `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.pow`, `Nat.beq` and `Nat.ble` alone, and unfolded the other eight.

### Release 18.0.0 of the Principia formalization

*Since release 0.26.0, with proved-core 0.19.0. The subject is the
[Principia formalization](https://github.com/willmcginnis/principia-mathematica-lean/tree/75b7083) at commit `75b7083`. What a yes means is said [above](#a-yes-is-about-the-bytes-of-the-file), and [for a yes with structure eta](#a-second-kind-of-yes-structure-eta).*

> **At the usual work budget `proved-core verify` says yes, with structure eta, to one file with 19,930 of the 19,957 theorems that release 18.0.0 has outside the modules `PM.WithoutRed`, its part without the axiom of reducibility; and by con-leche's rules alone to one with 19,854.** Each of the two files has every numbered proposition of volumes I and II that the release proves, 3,090 and 2,937. Both answers are at the bound 4 and name Lean's three standard axioms and the four quotient constants. con-leche and nanoda accept both files, and the one with all 19,957 theorems too.
> Of the 76,253 theorems of `PM.WithoutRed` 1,556 were left out by name. The other 74,697 went into 24 files, and 74,695 of them were asked (two more were left out of one file). 66,167 theorems are in a file with a yes of either kind at the usual budget, 63,946 of these in one with a yes by con-leche's rules alone. Ten times the budget was given only to two of the 24 files, whose projections ran over the usual one; there 6,009 more theorems have a yes of either kind, 5,609 of these by con-leche's rules alone.
> This was measured, by runs of the compiled programs. Each answer is about one file, and the release as a whole was not checked. None of these programs says that a statement is the book's: the propositions are matched by name.

| Files asked with proved-core 0.19.0 | Release 18.0.0 | Release [17.0.0](https://github.com/willmcginnis/principia-mathematica-lean/tree/58e0c8b) |
|---|---|---|
| Exported theorems of the formalization's own modules | 96,210 | 66,760 |
| Outside `PM.WithoutRed` | 19,957 | 14,526 |
| of these, in a file with a yes at the usual budget: with structure eta; by con-leche's rules alone | 19,930; 19,854 | 14,502; 14,431 |
| the same at ten times that budget | 19,948; 19,871 | 14,520; 14,448 |
| Numbered propositions in each of these four files: volume I | all 3,090 | all 3,090 |
| volume II | all 2,937 | 996 of 998 |
| volume III | 3 of 9 (✱300, ✱302) | 3 of 9 (✱300, ✱302) |
| In `PM.WithoutRed`, theorems asked | 74,695 | none of 51,122 |
| left out by name before the run | 1,556 | 1,112 |
| left out after the reader failed | 2 | |

The missing propositions of volumes II and III stand in `PM.WithoutRed` only; the six of release 18.0.0 have a yes there, by con-leche's rules alone.

- **What is counted.** The theorem records of the export that one of the formalization's own modules defines. By our rule Lean made 39,654 of the 96,210 and 56,556 are written in the source. Lean made 18,912 more in these modules, which the exporter leaves out. The numbered propositions are [the formalization's own count](https://github.com/willmcginnis/principia-mathematica-lean/blob/75b7083/docs/PROGRESS.md). By it volume I asserts 3,235. The 2,937 numbered propositions of volume II run through ✱208. Its assertion total is unknown.
- **Without a yes of either kind at the usual budget** are 27 of the 19,957, at ten times it 9. They are or use one of fifteen declarations: twelve in `PM.Signif`, and `PM.not_qthm_taggedRelsUp_given`, `PM.not_qthm_writtenAt_given_two` and `PM.check_star113_not_theorem`. Thirteen of them run out of the usual budget, 20,000,000 steps for each declaration, and eleven of these pass at ten times it. Two, `PM.Signif.check_table_kinds64._proof_1_5` and `_1_6`, go deeper than the program's bound. Nine more need structure eta. In `PM.WithoutRed` 2,519 of those asked have none at all: seven for depth, the others for the usual budget.
- **Left out by name** are 1,552 theorems that rest on a nested or mutual inductive type, which the program does not read, and 4 that use names which the export does not contain. None of these is a numbered proposition. The reader failed on a projection in `PM.WithoutRed.Sup.pw_moved`. We left out that theorem and `PM.WithoutRed.Sup.pw_iff`, which uses it. `verify` also declined the original file.
- **Since release 17.0.0.** Each theorem name that had a yes there has one here, of the same kind and at the same budget. Of the 14,502 names with a yes of either kind at the usual budget 167 have another type (names of bound variables aside) or other level parameters, six of them numbered propositions under their own names (✱120·1, ✱126·011 and ✱174·401·44·45·46); the [formalization's changelog](https://github.com/willmcginnis/principia-mathematica-lean/blob/75b7083/CHANGELOG.md) names all 167 among its changed or removed statements. Among declarations other than theorems, 323 with names outside the prefix `PM.WithoutRed` changed records. We did not compare proofs or follow uses.
- **What we built.** proved-core, con-leche, nanoda and the exporter, from source. We did not compile the formalization: its project, a companion of this one, handed over the compiled files, and Lake found them up to date with the public source. GitHub's check passed; it may reuse files compiled for earlier commits, and we did not compare its files with these.
- **How `PM.WithoutRed` was asked.** Each declaration was asked by itself, all before it taken for accepted. From these answers we selected theorems for a yes of either kind, and for one by con-leche's rules alone. `verify` was given each distinct selection, which could be the whole file, and only its answer counts. The program that compares each answer with the list could not read names with marks (« ») inside marks; it was mended after the run. It and a second program then read the saved answers again, with no check repeated, and both found every name asked for in each file with a yes. A file declined for [the limit on projections](#release-1200-of-the-principia-formalization) went through this again at ten times the budget. One file with a yes has two opaque constants, so [what a yes says of these](#opaque-constants) goes with it.
- **The same text.** Each declaration record of the files outside `PM.WithoutRed` is the same, field for field, as in the release's export, once the numbers by which records refer to each other are looked up. For the 24 files of `PM.WithoutRed`: the same, 115,509 of 115,509.
- **To repeat it.** Some of these files needed [more stack](../proved-core/README.md#what-a-run-costs) in our runs. The steps in [principia-file/](../principia-file/README.md) are for release 16.0.0; for this release the lists and some of the programs are not in this repository yet.

<details>
<summary>The runs, with proved-core 0.19.0 (our own copy; the published one differs in comments only)</summary>

| File | Declaration records | Work budget | `verify` | Its memory | con-leche `4d39834` | nanoda `7aa17cf` |
|---|---|---|---|---|---|---|
| all 19,957 theorems | 27,912 | 20,000,000, the usual one | no: 24 declined, the fifteen and the nine | 4,736 MiB | accepts | accepts |
| 19,930 theorems | 27,795 | 20,000,000 | yes, with structure eta | 4,378 MiB | accepts | accepts |
| 19,854 theorems | 27,570 | 20,000,000 | yes, by con-leche's rules | 4,354 MiB | accepts | accepts |
| all 19,957 theorems | 27,912 | 200,000,000 | no: 13 declined, four of the fifteen and the nine | 12,946 MiB | accepts | accepts |
| 19,948 theorems | 27,821 | 200,000,000 | yes, with structure eta | 12,964 MiB | accepts | accepts |
| 19,871 theorems | 27,591 | 200,000,000 | yes, by con-leche's rules | 12,943 MiB | accepts | accepts |
| the 24 files of `PM.WithoutRed` whole, 74,697 theorems | 278,710, many in several files | 20,000,000 | one declined whole; others: next row | | accepts all 24 | accepts all 24 |
| the selections from these; 66,167 theorems in files with a yes of either kind | 194,584 in the larger selections, many in several files | 20,000,000 | yes to 22 of 24 files: 11 by con-leche's rules, 11 with structure eta; beside each of the latter a smaller file with a yes by con-leche's rules; one asked without two theorems; 2 declined for the limit on projections | at most 6,869 MiB | whole files only | whole files only |
| the selections from two of the 24 files; 6,009 theorems in files with a yes of either kind | 29,295 in the larger selections, many in several files | 200,000,000 | yes to 2 of 2 files: 1 by con-leche's rules, 1 with structure eta; beside each of the latter a smaller file with a yes by con-leche's rules | at most 11,112 MiB | whole files only | whole files only |

</details>

### Release 16.0.0 of the Principia formalization

*Since release 0.22.0, with proved-core 0.18.0. For release 18.0.0 see [above](#release-1800-of-the-principia-formalization). The subject is the
[Principia formalization](https://github.com/willmcginnis/principia-mathematica-lean/tree/b5cada2) at commit `b5cada2`, its release 16.0.0. Its release 15.0.0 was not measured.*

> **At the usual work budget `proved-core verify` says yes, with structure eta, at the bound 4, to one file with 13,388 of the 13,453 theorems of release 16.0.0.** What this kind of yes means is said [above](#a-second-kind-of-yes-structure-eta). All 3,090 numbered propositions of volume I that this release proves, by its own count, are in the file. It holds these theorems and everything they use, and each of its
> 21,409 declaration records is the same, field for field, as in the release's export, once the numbers by which records refer to each other are looked up. The yes names Lean's three standard axioms and the four quotient constants.
> **To a file with 12,819 of the theorems, again with all 3,090 propositions, it says yes by con-leche's rules alone**, so the [statement about the bytes of a file](#a-yes-is-about-the-bytes-of-the-file) applies to that one. The 569 between the two are or use one of 49 declarations that need structure eta.
> The other 65 are left out of both: 43 rest on nested inductive types, which the program does not read, and 22 are or use one of twelve other declarations, for which the usual budget, 20,000,000 steps for each declaration, is not enough. With ten times that budget the program accepts ten of the twelve, and says yes, with structure eta, to a file with 13,404 of the theorems, and by con-leche's rules alone to one with 12,834. con-leche and nanoda accept all four files.

That the propositions, with everything they use, pass con-leche's rules is also [a theorem that Lean's own kernel checked](#all-numbered-propositions-of-one-release-with-a-proof-that-leans-own-kernel-checked). It is about a list of declarations, not about the bytes of a file.

- **What is counted.** As for [release 12.0.0](#release-1200-of-the-principia-formalization): theorem records of the release's export that one of the formalization's own modules defines. By our rule 822 of the 13,453 are generated by Lean and 12,631 are written in the source; of the latter 663 are the formalization's checks of itself. The number of propositions is 3,090, of the 3,235 that volume I asserts, both as
  [the formalization counts them](https://github.com/willmcginnis/principia-mathematica-lean/blob/b5cada2/docs/PROGRESS.md). Whether a Lean statement says what the printed proposition says was not looked at here.
- **Many more need structure eta.** In [release 14.0.0](#release-1400-of-the-principia-formalization) it was five declarations. Of the 49 here 43 are in the modules `PM.WithoutRed`, the part of the formalization without the axiom of reducibility. The answer names all 49.
- **The two that are declined at ten times the budget** are the two of release 14.0.0, `PM.Signif.check_table_kinds63._proof_1_1`, which runs out of the work budget, and `PM.Signif.check_table_kinds64._proof_1_1`, which goes deeper than the program's bound; with structure eta too. The ten that need more than the usual budget are six in `PM.F9` and four more in `PM.Signif`. None of the 65 theorems left out is a numbered proposition.
- **No file here has an opaque constant.** Some of the 43 rest on one, but each of them rests on a nested type as well. So what is [new for opaque constants](#opaque-constants) plays no part in these numbers.
- **The projections** fit the limit at the usual budget now, since [the reader remembers what it worked out](../proved-core/README.md#what-a-run-costs): all that the reader takes costs 8,916,011 of the 10,000,000 units allowed there, by a program of ours that counts them. So no theorem is left out here for that limit; in release 14.0.0 some were. The limit is for a whole file, and a larger release may meet it again.
- **How the files were found.** Each declaration was asked by itself, all before it taken for accepted; the files hold all that rests on no declaration with a no.
- **A model, not a derivation.** That holds here as [for release 11.0.0](#files-with-leans-own-axioms).
- **How the files were made and compared.** The programs and the steps are in [principia-file/](../principia-file/README.md).

**The runs**, one of each, with proved-core 0.18.0 in this project's own copy (the program is the published one but for comments):

| File | Declaration records | Work budget | `verify` | Its memory | con-leche `4d39834` | nanoda `7aa17cf` |
|---|---|---|---|---|---|---|
| 13,388 theorems of the release | 21,409 | 20,000,000, the usual one | yes, with structure eta, at the bound 4 | 3,059 MiB | accepts | accepts |
| 12,819 theorems | 20,389 | 20,000,000 | yes, by con-leche's rules, at the bound 4 | 2,892 MiB | accepts | accepts |
| 13,404 theorems | 21,439 | 200,000,000 | yes, with structure eta, at the bound 4 | 5,507 MiB | accepts | accepts |
| 12,834 theorems | 20,415 | 200,000,000 | yes, by con-leche's rules, at the bound 4 | 5,342 MiB | accepts | accepts |
| the file with 13,404 | 21,439 | 20,000,000 | no: 59 declarations declined, the 49 and the ten | 3,476 MiB | | |
| every theorem that the program reads, 13,410 | 21,445 | 200,000,000 | no: 51 declarations declined, the 49 and the two | 15,354 MiB | accepts | accepts |

No times are given: the machine had other work.

**With proved-core 0.19.0**, since release 0.24.0, the file at the usual budget has seven theorems more: 13,395 with structure eta, 21,422 declaration records, and 12,826 by con-leche's rules alone, 20,402 records. Six of those twelve declarations, all in `PM.Signif`, are still refused there, and no other. con-leche and nanoda accept the larger file; the smaller was not given to them. These runs too are of this project's own copy. The published steps, run with this version, gave the three answers at ten times the budget again. The memory figures above are of 0.18.0.

### Release 14.0.0 of the Principia formalization

*Since release 0.21.0, with proved-core 0.16.0. For the release after the next see [above](#release-1600-of-the-principia-formalization). The subject is the
[Principia formalization](https://github.com/willmcginnis/principia-mathematica-lean/tree/01c1c9f) at commit `01c1c9f`.*

> **With ten times the usual work budget `proved-core verify` says yes, with structure eta, at the bound 4, to one file with 8,482 of the 8,531 theorems of release 14.0.0.** What this kind of yes means is said [above](#a-second-kind-of-yes-structure-eta). All 2,214 numbered propositions of volume I that this release proves, by its own count, are in the file. It holds these theorems and everything they use, and each of its
> 13,590 declaration records is the same, field for field, as in the release's export, once the numbers by which records refer to each other are looked up. The yes names Lean's three standard axioms and the four quotient constants.
> **To a file with 8,465 of the theorems, again with all 2,214 propositions, it says yes by con-leche's rules alone**, so the [statement about the bytes of a file](#a-yes-is-about-the-bytes-of-the-file) applies to that one. The 17 between the two are or use one of five declarations that need structure eta.
> The other 49 are left out of both: 43 rest on parts of Lean that the program did not read, nested inductive types and opaque constants, and 6 are or use one of two other declarations that the program declines. That work budget is 200,000,000 steps for each declaration. At the usual one the program declines the larger file, because of its projections, and says yes, with structure eta, to a file with 8,215 of the theorems, again with all 2,214 propositions. con-leche and nanoda accept all three files.

- **What is counted.** As for [release 12.0.0](#release-1200-of-the-principia-formalization): theorem records of the release's export that one of the formalization's own modules defines. By our rule 567 of the 8,531 are generated by Lean and 7,964 are written in the source; of the latter 573 are the formalization's checks of itself. The number of propositions is 2,214, of the 3,235 that volume I asserts, both as
  [the formalization counts them](https://github.com/willmcginnis/principia-mathematica-lean/blob/01c1c9f/docs/PROGRESS.md). Whether a Lean statement says what the printed proposition says was not looked at here.
- **The five that need structure eta** are `PM.Signif.condIs_settled`, `PM.Signif.nums_sup._f`, `PM.Signif.nums_reduced`, `PM.Signif.samePattern_mem._f` and `PM.Signif.check_couples`. The answer names them. Three of them were declined in [release 13.0.0](#release-1300-of-the-principia-formalization); two are new. `PM.raise_54_43` and `PM.raise_needs_every_family`, which were declined there too, have other proofs now and pass by con-leche's rules.
- **The two that are declined** are each one computation over a whole table. `PM.Signif.check_table_kinds63._proof_1_1` runs out of the work budget, and `PM.Signif.check_table_kinds64._proof_1_1` goes deeper than the program's bound. Both were declined in release 13.0.0 too. Asked with structure eta as well, on the file with every theorem that the program reads, the first runs out of the budget again. The second look ends there, so the other one was not tried with the rule. None of the 23 theorems that rest on the seven declarations named here is a numbered proposition. con-leche and nanoda accept every one of them.
- **At the usual budget** the 8,215 are the theorems of a file that a solver chose, so that its projections fit the limit, without the theorems that run out of the work budget. We do not say that no file could have more. Nor was it measured how many a file with a yes by con-leche's rules alone can have there, or what the program says there to the file with 8,465.
- **A model, not a derivation.** That holds here as [for release 11.0.0](#files-with-leans-own-axioms).
- **How the files were made and compared.** The programs and the steps are in [principia-file/ as release 0.21.0 of this repository has it](https://github.com/willmcginnis/proof-checking-across-foundations/tree/ce60611/principia-file).

**The runs**, one of each, with proved-core 0.16.0 in this project's own copy (the program is the published one but for comments):

| File | Declaration records | Work budget | `verify` | Its memory | con-leche `4d39834` | nanoda `7aa17cf` |
|---|---|---|---|---|---|---|
| 8,482 theorems of the release | 13,590 | 200,000,000 | yes, with structure eta, at the bound 4 | 4,784 MiB | accepts | accepts |
| 8,465 theorems | 13,546 | 200,000,000 | yes, by con-leche's rules, at the bound 4 | 4,777 MiB | accepts | accepts |
| the first file | 13,590 | 20,000,000, the usual one | no: the limit on projections | 1,158 MiB | | |
| 8,215 theorems | 12,819 | 20,000,000 | yes, with structure eta, at the bound 4 | 1,281 MiB | accepts | accepts |
| every theorem that the program reads, 8,488 | 13,596 | 200,000,000 | no: 7 declarations declined, the five and the two | 14,631 MiB | accepts | accepts |

No times are given: the machine had other work.

### Release 13.0.0 of the Principia formalization

*Since release 0.20.0, with proved-core 0.14.4. For the next release of the formalization see [above](#release-1400-of-the-principia-formalization). The subject is the
[Principia formalization](https://github.com/willmcginnis/principia-mathematica-lean/tree/508cb7d) at commit `508cb7d`.*

> **With ten times the usual work budget `proved-core verify` says yes, at the bound 4, to one file with 7,848 of the 7,908 theorems of release 13.0.0.** So the [statement about the bytes of a file](#a-yes-is-about-the-bytes-of-the-file) applies to this file. All 2,026 numbered propositions of volume I that this release proves, by its own count, are in it. The file holds these theorems and everything they use, and each of its
> 12,618 declaration records is the same, field for field, as in the release's export, once the numbers by which records refer to each other are looked up. The yes names Lean's three standard axioms and the four quotient constants.
> The other 60 are left out: 43 rest on parts of Lean that the program did not read, nested inductive types and opaque constants, and 17 are or use one of seven declarations that the program declines. That work budget is 200,000,000 steps for each declaration. At the usual one the program declines this file, because of its projections, and says yes to a file with 7,643 of the theorems, again with all 2,026 propositions. con-leche and nanoda accept both files.

- **What is counted.** As for [release 12.0.0](#release-1200-of-the-principia-formalization): theorem records of the release's export that one of the formalization's own modules defines. By our rule 546 of the 7,908 are generated by Lean and 7,362 are written in the source; of the latter 561 are the formalization's checks of itself. The number of propositions is 2,026, of the 3,235 that volume I asserts, both as
  [the formalization counts them](https://github.com/willmcginnis/principia-mathematica-lean/blob/508cb7d/docs/PROGRESS.md). Whether a Lean statement says what the printed proposition says was not looked at here.
- **The seven that are declined.** Two are those of release 12.0.0, `PM.raise_needs_every_family` and `PM.raise_54_43`. Of the new ones, `PM.Signif.condIs_settled`, `PM.Signif.samePattern_mem._f` and `PM.Signif.check_couples` need structure η, as far as we can tell: in a copy whose proofs take the structures apart first, the program accepts them. (Since release 0.21.0 the program has a rule for it: these three and `PM.raise_needs_every_family` are accepted with it, [above](#a-second-kind-of-yes-structure-eta).) The other two are each one computation over a whole table. `PM.Signif.check_table_kinds63._proof_1_1` runs out of
  the work budget, and `PM.Signif.check_table_kinds64._proof_1_1` goes deeper than the program's bound. None of the 17 theorems is a numbered proposition. Lean, con-leche and nanoda accept every one of them.
- **At the usual budget** the 7,643 are the theorems of a file that a solver chose, so that its projections fit the limit, without the theorems that run out of the work budget. We do not say that no file could have more.
- **A model, not a derivation.** That holds here as [for release 11.0.0](#files-with-leans-own-axioms).
- **How the file was made and compared, and the runs.** The programs and the steps are in [principia-file/ as release 0.20.0 of this repository has it](https://github.com/willmcginnis/proof-checking-across-foundations/tree/4fcfb25/principia-file). The table of the runs, with their memory, is in [this section as release 0.21.0 has it](https://github.com/willmcginnis/proof-checking-across-foundations/blob/ce60611/docs/progress.md#release-1300-of-the-principia-formalization).

### Release 12.0.0 of the Principia formalization

*Since release 0.18.0 (milestone EF6), with proved-core 0.14.3. For the next release of the formalization see [above](#release-1300-of-the-principia-formalization). The subject is the
[Principia formalization](https://github.com/willmcginnis/principia-mathematica-lean/tree/e17d634) at commit `e17d634`.*

> **With ten times the usual work budget `proved-core verify` says yes, at the bound 4, to one file with 7,190 of the 7,235 theorems of release 12.0.0.** So the [statement above](#a-yes-is-about-the-bytes-of-the-file) applies to the bytes of this file. All 1,844 numbered propositions of volume I that this release proves, by its own count, are in it. The file holds these theorems and everything they use, and each of its
> 11,550 declaration records is the same, field for field, as in the release's export, once the numbers by which records refer to each other are looked up. The yes names Lean's three standard axioms and the four quotient constants.
> The other 45 are left out: 43 rest on parts of Lean that the program did not read, nested inductive types and opaque constants, and the program declines two. That work budget is 200,000,000 steps for each declaration. At the usual one the program declines this file, because of its projections, and says yes to a file with 7,131 of the theorems, again with all 1,844 propositions. con-leche and nanoda accept both files.

- **What is counted.** As for [release 11.0.0](#files-with-leans-own-axioms): theorem records of the release's export that one of the formalization's own modules defines. By our rule 480 of the 7,235 are generated by Lean and 6,755 are written in the source; of the latter 531 are the formalization's checks of itself. The number of propositions is 1,844, of the 3,235 that volume I asserts, both as
  [the formalization counts them](https://github.com/willmcginnis/principia-mathematica-lean/blob/e17d634/docs/PROGRESS.md). Whether a Lean statement says what the printed proposition says was not looked at here.
- **The two that are declined** are both in the formalization's module of examples about types, and nothing else uses them. For `PM.raise_needs_every_family` the program says that structure η is missing: a rule by which Lean's kernel takes any two values of `Unit` for the same. For `PM.raise_54_43` it says that a term or a derivation is deeper than its bound. Neither is a numbered proposition. The
  43 are lemmas that Lean generates for the types of a program that searches for proofs, as in release 11.0.0.
- **The projections of a file have a budget.** The program writes each projection out as another term, and works out types for it; the work it spends on this is limited. Before version 0.14.3 the limit did not grow with the budget, and this release exceeds it. Now it is half of what `--budget` allows for a declaration: 10,000,000 units of work at the usual budget, as before, and 100,000,000 in this run. Only a no can come of this limit.
- **With three lines changed.** In a copy of the release, three lines were changed inside the proofs of the two declined theorems, and no statement. `verify` says yes to one file with all 7,192 theorems of the copy that the program reads, at the same budget as above; con-leche and nanoda accept it. The changes are not part of the release.
- **At the usual budget** the 7,131 are the theorems of a file that a solver chose, so that its projections fit the limit, without six that run out of the work budget and a seventh that uses two of these. We do not say that no file could have more.
- **A model, not a derivation.** That holds here as [for release 11.0.0](#files-with-leans-own-axioms).
- **How the file was made and compared.** The programs and the steps are in [principia-file/ as release 0.19.0 of this repository has it](https://github.com/willmcginnis/proof-checking-across-foundations/tree/46f2998/principia-file).

**The runs**, one of each, with proved-core 0.14.3 in the copy used for these runs, this project's own (the published one differs from it in comments, and in the words of one kind of decline):

| File | Declaration records | Work budget | `verify` | Its memory | con-leche `4d39834` | nanoda `7aa17cf` |
|---|---|---|---|---|---|---|
| 7,190 theorems of the release | 11,550 | 200,000,000 | yes, at the bound 4 | 2,032 MiB | accepts | accepts |
| the same file | 11,550 | 20,000,000, the usual one | no: the limit on projections | 878 MiB | | |
| 7,131 theorems | 11,364 | 20,000,000 | yes, at the bound 4 | 1,209 MiB | accepts | accepts |
| every theorem that the program reads, 7,192 | 11,553 | 200,000,000 | no: 2 theorems declined | 2,032 MiB | accepts | accepts |
| the same of the copy with three lines changed | 11,554 | 200,000,000 | yes, at the bound 4 | 2,032 MiB | accepts | accepts |

No times are given: the machine had other work.

### All numbered propositions of one release, with a proof that Lean's own kernel checked

*Since release 0.22.0 (milestone EF12). The subject is release 16.0.0 of the [Principia formalization](https://github.com/willmcginnis/principia-mathematica-lean/tree/b5cada2) (commit `b5cada2`).*
That a file of this formalization passes con-leche's rules is established by running the compiled program, in the sections on its releases. For two chapters of release 11.0.0 it was [a theorem already](#two-chapters-with-a-proof-that-leans-own-kernel-checked). Now it is one for all numbered propositions that a release proves, together in one file.

> **What Lean's kernel accepts is a proof that the declarations of one file pass con-leche's rules for Lean, with all that follows from it.** The file has the 3,090 numbered propositions of volume I that release 16.0.0 proves, by its own count, from ✱2 to ✱97, with everything they use: 6,646 declaration records.
> For these declarations points 1 to 4 of the [full statement for every file](#one-theorem-for-every-file) hold, with N = 4. No hypothesis is left: none about a program, and none about a set theory, since the model is in Mathlib's `ZFSet`. The file has no axiom and no quotient constant.
> The formalization proves the 3,090 under 3,091 names. That these are different, and that each is the name of a theorem of the file, is proved as well.
>
> **What these propositions say in Lean.** Each says that a formula can be derived in a system that the formalization defines, an inductive type in Lean: `PM.Thm` for the 188 names of ✱2 to ✱5, and `PM.QThm`, for every system `S` of rules, for the other 2,903. And 2,740 of the 3,091 names have a premise before that, most of them the axiom of reducibility. What is proved here is proved of the statements with their premises.
>
> **These are theorems about a list of declarations in Lean, not about the bytes of a file.** That the list is what the formalization states is not proved. It rests on Lean's exporter, on our script that cut the propositions out of the export, and on our reader, which made the list.

In Lean they are `propositions_good_zf` and `propositions_are_theorems`, in [kernel-acceptance/](../kernel-acceptance/README.md); Lean prints its three standard axioms for each. The axioms are used in our proofs about the file, not in the file. nanoda, a kernel for Lean that others wrote in Rust, accepts both with everything they use, 165,285 declarations.

**The premises.** We count the names whose statement has a premise of a kind. A condition that is written inside a formula is not counted.

| Premise | Names |
|---|---|
| the axiom of reducibility: the system `S` has the rule for it (`PM.Reducibility S`) | 2,736 |
| that a symbol is given by some predicative function, as in `PM.q50_65` | 652 |
| that a function of a class, of a relation or of another symbol is extensional, as in `PM.q54_44` | 46 |
| a condition on the sign ♀ of ✱38 (`PM.Double`) | 14 |
| that some other formula can be derived: `PM.q14_3`, `PM.q20_62`, `PM.q20_633`, `PM.q21_62`, `PM.q21_633` | 5 |
| none of these | 351 |

There is one name more than there are propositions: `PM.q14_21_neg` is a special case of ✱14·21 that the formalization's rule counts with it. And 15 pairs of names have the same statement, such as those of ✱9·21 and ✱10·27, so there are 3,076 different ones.

702 names have another premise than reducibility, and all but four of them have reducibility too. Which conditions the book does not print, why they are there, and examples that they cannot simply be left out, the formalization says itself: [conditions that PM does not print](https://github.com/willmcginnis/principia-mathematica-lean/blob/b5cada2/docs/FIDELITY.md#conditions-that-pm-does-not-print), and [reducibility](https://github.com/willmcginnis/principia-mathematica-lean/blob/b5cada2/docs/FIDELITY.md#reducibility). It counts propositions there, and by another rule, so its numbers are others.

**What this does not say:**

- **what the propositions mean.** They are matched by name. That `PM.q54_43` states what the book prints at ✱54·43 is the formalization's claim;
- **anything of the system in which the formulas are derived.** The model is one of the file's declarations, the definition of `PM.QThm` among them; it is not a model of the book's formulas. That the system is the book's, or that only truths can be derived in it, is not said;
- **that a proposition holds without its premises;**
- **that the 3,090 are all of volume I.** By the formalization's count the volume asserts 145 more: the 115 of ✱63 to ✱65, 24 of ✱9, and two each of ✱10, ✱20 and ✱21. Four of the 145 the formalization states and does not count, since they are the book's primitive propositions said again; two of these, `PM.q10_1` and `PM.q10_12`, are theorems of the file, because others use them. ✱9 by the book's own method is in another part of it;
- **anything of the rest of the release.** The file has 5,678 of the 13,453 theorems that the release's own modules define;
- **that Lean's kernel accepts every declaration record as our reader wrote it.** It refuses 5 of the 6,646: `LT.lt`, `LE.le`, `Pow.pow`, `NatPow.pow` and `List.hasDecEq._f`, all of Lean's library and the same five as in ✱54. There the reader writes a projection as the type's recursor, at a universe level that is equal to Lean's and written in another way. The export's own records it accepts, all 6,646; each of the reader's was tried by itself, on top of these;
- what a yes does not say of the model and of false statements ([above](#one-theorem-for-every-file)): that holds here too.

**How.** As for the two chapters: a program that nobody has to trust writes, for each declaration record, a proof that it passes con-leche's rules, and Lean's kernel checks that proof like any other. For ✱54·43 with a changed statement or a changed proof the program finds none, and a wrong proof that it was made to write is refused by the kernel. Of the list in which ✱54·43 states `0 = 1` the statement above is proved false.

**Still trusted:** Lean's kernel, with its three axioms and its universes; that con-leche's rules are Lean's; the exporter, the script and the reader, as said above; and the formalization's rule for which theorems are numbered propositions. The compiled proved core is not: it says yes to this file too, by con-leche's rules and at the usual work budget, and no theorem uses that. What the proofs cost is in [kernel-acceptance/](../kernel-acceptance/README.md#what-was-measured).

### The 188 propositions of ✱2 to ✱5, over the same laws

*Since release 0.23.0 (milestone U2). The subject is release 16.0.0 of the [Principia formalization](https://github.com/willmcginnis/principia-mathematica-lean/tree/b5cada2) (commit `b5cada2`). The laws are the 28 of milestone U ([below](#new-in-release-0130)), with none added.*

> **The declarations of one file have a model in every structure with the 28 laws about sets that [`zf-stages/`](../zf-stages/README.md) states.** The file has all 188 numbered propositions of ✱2 to ✱5 that release 16.0.0 proves (67, 25, 58 and 38), with everything they use: 659 declaration records, 252 of them theorems, and no axiom. Nothing of the formalization's text was changed, and Lean's strings are kept.
>
> 1. **One model, at every level value.** In it the declared type of each constant denotes a type, and the constant is a member of it. A definition is the set that its value denotes, and a recursor computes by its rules. The value of each definition and the proof of each theorem denote a member of their type, with two limits: the type written on a `let` is not covered, and of a type passed as an argument it is only said that it has a value. Every inductive type is stored as its records describe, on the fields that the check compares. Every `Sort n` denotes a set that is a member of the next one.
> 2. **Nothing proves `∀ p : Prop, p`, within limits.** No constant of the file has the type `∀ p : Prop, p`, "everything is true". No closed term over the file has by con-leche's rules a type equal to that, if the term meets the condition below.
> 3. **The names.** The 188 names are different, and each is the name of a theorem of the file.
>
> No program's verdict is assumed: Lean's own kernel checks a proof that the declarations follow con-leche's rules, and evaluates the condition. **For the members of the set V<sub>ω³</sub> in Mathlib's `ZFSet` Lean proves the 28 laws**, so there 1 and 2 hold with no hypothesis left.

In Lean they are `star2_5_types_have_values`, `star2_5_blocks`, `star2_5_consistent_constant`, `star2_5_consistent` and `propositions_are_theorems`, in the new package [zf-wider/](../zf-wider/README.md); those at V<sub>ω³</sub> are in its `link/`. For these theorems Lean prints no axiom beyond its three standard ones.

**The label is "ZF-style axioms stated in Lean", not "proved in plain ZF".** That ZF without choice proves each of the 28 laws is an argument on paper, [docs/zf-laws.md](zf-laws.md); no proof checker has checked it. And the proof from the laws is a Lean proof, in a logic that is stronger than ZF.

**Beside milestone U and beside EF12:**

| | Milestone U | Here | [EF12](#all-numbered-propositions-of-one-release-with-a-proof-that-leans-own-kernel-checked) |
|---|---|---|---|
| The file | 195 theorems of ✱1 to ✱5 of an older version, Lean's `String` swapped for `Nat` | all 188 numbered propositions of ✱2 to ✱5 of release 16.0.0, unchanged | all 3,090 numbered propositions of release 16.0.0 |
| The model is in | any structure with the 28 laws | any structure with the 28 laws | Mathlib's set theory, with four nested universes |
| At which level values | all | all | those at which a constant stays below the bound 4 |
| What is asked of the file beside con-leche's rules | a condition on the form of its terms | a weaker one | a count of its universe levels |

**The condition, and why a weaker one was needed.** In a stage of the hierarchy a function type passed on as a value need not be a member of the set for its sort. The older condition asks that such a type never depends on its variable, and that outside `Prop` no ordinary field speaks of an earlier one. 29 of the 659 records here fail it, by a count with compiled code; Lean's kernel evaluated that the file as a whole does. Among them are `DecidableEq`, whose value passes on `(a b : α) → Decidable (a = b)`, and `Fin` and `String`, whose values carry a proof about a part of them.
The new condition lets three more kinds of function types through, if both their parts pass as well: where the body is a proposition by its form, where the domain is, or where the body has one bound that is plain from its form. A proposition by its form is a constant from a given list, such as `Eq`, with all its arguments, or a `∀` that ends in one. So with a variable `P : Nat → Prop` the type `(x : Nat) → P x` is not let through. And a field whose type is a proposition by its form may speak of an earlier field ([the table](../zf-wider/README.md#the-condition)). A file that meets the older condition meets this one.

**What this does not say:**

- **anything of a proof in plain ZF.** Milestone Z, soundness against plain ZF, stays not started: the laws are not proved in set.mm, and nothing here is about what a checker accepts;
- **anything of the propositions after ✱5**, or of ✱1;
- **that a formula is true, or what the propositions mean.** Each of the 188 theorems says that a formula can be derived in the calculus that the formalization defines (`PM.Thm`), for any formulas in place of its letters and with no premise. What has a model are these Lean statements. That a statement is what the book prints is the formalization's claim: the propositions are matched by name only;
- **that no closed term at all proves `∀ p : Prop, p`.** Point 2 leaves out terms that pass on a function type which the condition does not let through, as `fun B => (x : Nat) → B x` does;
- **that the list of declarations is what the file says.** As for EF12, that rests on Lean's exporter, on our script that cut the propositions out, and on our reader, which made the list and wrote its projections, numbers and strings as other terms;
- **that Lean's kernel accepts every declaration record as our reader wrote it.** Of the five records that it refuses in EF12's list, for a universe level written in another way, four are in this file too: `LT.lt`, `LE.le`, `Pow.pow` and `NatPow.pow`. What Lean's kernel accepts is the proof about the list;
- anything about con-leche's rules for files that do not meet the condition, or about Lean.

### Levels of Lean's types: a copy of 195 theorems of ✱1 to ✱5 within five

*Since release 0.27.0 (milestones FT1 and FT2). The subject is the first subject ([its table](#the-files-and-the-older-theorems-about-them)), from the [Principia formalization](https://github.com/willmcginnis/principia-mathematica-lean)'s commit `6b95af9`, and a part of it.*

> 1. **The general theorem.** Take con-leche's rules for Lean, and give every type that is formed a height, a number that is at most N, for an N of 1 or more. A function type has to stand strictly above its domain, unless it is a proposition; the type that the rules infer for a `fun` is not tested for this. In many places where con-leche asks that two types are equal, a sort may also stand for a higher one; the domains of function types still have to be equal. Axioms and nested inductive types are not let in, and of level parameters only the one into which a recursor eliminates ([the changes](../finite-tower/README.md#the-rules)). **A file of declarations that passes these rules has a model in a finite tower of sets:** the natural numbers, all sets of them, all sets of those, and so on, N + 1 times. In the model each constant is a member of what its type denotes, a definition is what its value denotes, and a recursor's rules hold, at the level numbers for which the recursors were checked. No theorem of such a file states `∀ p : Prop, p`, and none states, by its bare name, an inductive type that the file declares without constructors, parameters and indices.
> 2. **The file.** The first subject with Lean's strings kept has 195 theorems of ✱1 to ✱5 and everything they use, 631 declaration records. **A copy of it, with other numbers in its sorts, passes these rules within 5 levels,** so the copy has a model in six levels of sets above the numbers. In the copy 12 records stand twice. Of the file itself only this follows here: no theorem in it states `∀ p : Prop, p` or `False`.
> 3. **With Lean's own numbers,** and strings read as numbers, 192 of the 195 theorems with what they use, 364 records, pass within 2 levels; there the model is of the file itself.
>
> No program's verdict is assumed: Lean's own kernel checks the proofs.

**The levels are those of Lean's types** (`Prop`, `Type`, `Type 1`, …). **They are not the orders of Principia's ramified theory of types, and nothing here is about Principia's logic or its orders.** The tower is one of simple types, with all sets at each level.

In Lean they are `tower_model`, `not_every_proposition`, `no_proof_of_empty` and, of the last two, versions for a file with an accepted copy, in [finite-tower/](../finite-tower/README.md); and for the files `accepted` and `model`, with `relabels` where there is a copy, in [finite-tower-acceptance/](../finite-tower-acceptance/README.md). The general theorem takes any correct way to decide which of two universe levels is higher; that there is one is proved. For all of them Lean prints no axiom beyond its three standard ones. nanoda, a kernel for Lean that others wrote in Rust, accepts them as well, with everything they use.

(A record is one entry of the file; an inductive type with its constructors and its recursor is one. The table of the first subject counts constructors and recursors by themselves, so it has 726 declarations where 631 records are counted here.)

**What this does not say:**

- **that the file itself, with Lean's numbers, has such a model.** For the whole first subject the model is of the copy;
- **anything of a yes of `proved-core verify`,** whose rules are con-leche's. Neither set of rules contains the other: these accept `def X : Type 1 := Prop`, which con-leche's refuse, and refuse within 3 levels a file that con-leche's accept (within 5 they accept it, with another number in its sorts);
- **that every file passes within some N.** Not every one does, and for a given file it has to be proved. Nothing is said of ✱9 or later, or of any release of the formalization;
- **that the file passes Lean's own rules.** What ties the copy to the file asks of the numbers in the file's sorts only which of them are 0;
- **that fewer levels would not do;**
- **that the tower is enough for the proof.** The proof is a Lean proof, in a logic that is far stronger than the tower;
- **that a list of declarations says what its file says.** That rests on our reader. That the 364 records are records of the first subject was compared by a program, and is not proved.

**Choice.** The files have no axiom, so no proof in them uses the axiom of choice. Our proofs about them use Lean's three axioms, and choice is one of these.

**Who has read it.** AI reviewers read the statements; no logician and no set theorist has. Corrections, issues and pull requests are welcome.

### One small Lean file inside a fixed-type fragment of Principia's logic

*Since release 0.27.0 (milestone P2, a step towards milestone P). `pm-ramified.mm` is that of release 18.0.0 of the [Principia formalization](https://github.com/willmcginnis/principia-mathematica-lean/tree/75b7083) (commit `75b7083`), which describes it in its [PM_RAMIFIED.md](https://github.com/willmcginnis/principia-mathematica-lean/blob/75b7083/docs/PM_RAMIFIED.md).*

> In a fixed-type fragment of Principia's logic, `pm-ramified.mm` of the Principia formalization with three kinds of variable that we add, with the axiom of reducibility (✱12·1, ✱12·11) assumed for every formula and the axiom of infinity (✱120·03) as a premise, the 364 declarations of one small file have a nontrivial interpretation by numbers and relations on numbers. No rule of it tests the order of a formula. Every stated obligation of that interpretation has a checked Metamath proof.

- **The 364 declarations** are those of point 3 of the [section above](#levels-of-leans-types-a-copy-of-195-theorems-of-1-to-5-within-five): 192 of the 195 theorems, strings read as numbers, and all that they use, which is three data types (the natural numbers, the formulas, and "is a theorem") and 169 functions that give a formula. A data type with its constructors and its recursion counts as one.
- **Numbers** are meant as the book's inductive numbers (✱120·101). Here each is a predicative function of predicative functions of individuals, read as a class of classes; the signs of ✱20 are not used, and extensionality is not assumed. Two numbers count as equal when they have the same members.
- **A formula** of the file becomes a number, its code, and "is a theorem" the smallest class of numbers that has the codes of the five kinds of primitive proposition and is closed under inference. A function of the file becomes a relation that has one value for codes of formulas. A theorem becomes the statement that for all codes put for its letters, if the codes of its premises are theorems, so is the code of its conclusion; 21 of the 192 have premises.
- **Nontrivial** means two statements that are proved as well: each way to make a formula is one-to-one on codes, and no two ways give the same code; and some formula is not a theorem, and a formula and its negation never both are.
- **It is an interpretation of this one file,** made for it declaration by declaration. It is not one of Lean, and not a theorem about a checker.

**A fragment, at fixed types.** Of the book's orders it keeps one distinction, between predicative functions and all others: a predicative function has a letter, over which one can say "for all", as over individuals. Any other function is a formula with no order stated. Whether the fragment is the book's logic is read, and not proved.

**What is assumed.** Eight statements say all of it: six for the declarations, two for "nontrivial". Each rests on the same 26 rules that assert something:

- 13 are from `pm-ramified.mm`, which has one more, ✱12·11 for individuals, that is not used: inference, ✱1·2 to ✱1·6, three of ✱10 at two kinds of variable, and the axiom of reducibility ✱12·1;
- twelve we add, the book's own at three more kinds of variable: the same three of ✱10, and ✱12·1 (twice) or ✱12·11. ✱13·101 is not assumed; identity is the book's ✱13·01;
- one, `cv-mp`, goes from a formula to another that is the same once definitions are written out, a letter is put in, or a bound letter is renamed. What is the same is said by judgment rules and by definitions, of which we add 49 and 201. None of them asserts a formula; all are trusted.

**The axiom of infinity (✱120·03, for classes of individuals) is a premise inside each of the eight.** All the rules and this premise are true together if the individuals are the natural numbers and each kind of function has every set or relation of its kind; that is an argument on paper, not checked by a program. **No axiom of choice is assumed or used,** and no declaration of the file is an axiom.

Six Metamath verifiers accept the proofs, and refuse a copy with one statement turned round. Since a verifier cannot say what a statement is about, a program of ours reads the 364 records, makes from them the statement that each function and theorem should have, and finds the one that is proved. All of it can be run again: [pm-ramified-interpretation/](../pm-ramified-interpretation/README.md).

**What this does not say:**

- **that a proposition of ✱2 to ✱5 is true.** It says that in the small system of ✱1, seen as an object, its code is among the theorems;
- **that the interpretation is a model of Lean's rules,** or that whatever Lean derives from these declarations keeps its reading. That our list of what to ask of each declaration is the right one is an argument, not a proof;
- **anything of Principia's logic without the axiom of reducibility,** or that reducibility or infinity is needed;
- **anything of ✱9 or later,** of a file in general, or of what a checker accepts. So milestone P stays not started ([what it asks beyond this](approach.md#pass-conditions-for-gate-u-lane-z-and-lane-p)).

**Known before.** Crabbé proves that a ramified theory of classes, with extensionality and the axiom of reducibility, proves the same as the simple theory of types, up to translation (*Ramification et prédicativité*, Logique et Analyse 84 (1978), 399–419, Theorem 8, p. 418). That is about his system, not about this fragment. We make no claim that anything here was unknown.

**Who has read it.** AI reviewers read the setting and the statements; no logician and no set theorist has. Corrections, issues and pull requests are welcome.

### Lean's own library

*Since release 0.22.0; the numbers here are of release 0.24.0, with proved-core 0.19.0. The subject is `Init` and `Std`, two parts of the library that comes with Lean 4.34.1, whole: 71,839 theorem records in the export.*

> **At the usual work budget `proved-core verify` says yes, with structure eta, at the bound 4, to one file with 70,318 of these 71,839 theorems, and by con-leche's rules alone to one with 38,895.** With ten times that budget it is 71,506 with structure eta, and 39,156 by con-leche's rules alone. Each file holds its theorems and everything they use. In each of them two notes of Lean's are written out first, `autoParam` and `optParam`, so some of its records are not those of the library, letter for letter; what that changes is said below. The yes names Lean's three standard axioms and the four quotient constants; and it says how many opaque constants the file has, 35 in the one with 71,506 theorems and 27 in the others, with the names of twenty. con-leche and nanoda accept the two files with structure eta; the other two were not given to them.
> This is measured, by runs of the compiled program. What a yes means is said [above](#a-yes-is-about-the-bytes-of-the-file), [with structure eta](#a-second-kind-of-yes-structure-eta) and [for opaque constants](#opaque-constants). It is not a statement about the theorems that are left out, and it does not show that Lean or its axioms are consistent.

With version 0.18.0 the files at the usual budget had 44,808 theorems with structure eta, and 37,432 by con-leche's rules alone. Only the search for derivations changed ([how](../proved-core/README.md#what-changed-from-version-0180-to-version-0190)): what a yes means, and the rules, are the same.

- **Not every yes of version 0.18.0 is kept.** We asked both versions about each declaration by itself, at the usual budget: 121,299 in all, from this library and from releases 14.0.0 and 16.0.0 of the Principia formalization, one that is in several files counted in each. No declaration lost its yes, of either kind; 974 that had none have one, 146 of these with structure eta. All together the declarations with a yes from both take fewer steps: 1,181 million for 4,997 million in this library, 542 for 679 and 745 for 900 in the two releases. Some take more, the worst, of those with 20,000 steps or more now, eleven times as many: 109,110 for 9,890.
  At the usual budget `proved-core check` 0.19.0 declines two valid files, made by hand, that 0.18.0 accepts ([known limits](../proved-core/README.md#known-limits)).
- **What is counted.** The theorem records of the export, with private lemmas and those that Lean generates.
- **The two notes.** `autoParam P s` is `P`, with a note `s` for the part of Lean that reads source text: which tactic finds this argument when it is left out. `optParam P d` is `P` with a default value. Both are definitions of Lean's library that unfold to `P`. A program writes `P` for each. The reason is that the tactics are written with the type `Lean.Syntax`, a nested inductive type, which our program does not read.
  Of the 101,286 records of the export 931 change, and each is the old one once both notes are read as `P`. Separately, Lean's kernel was asked about the constants of `Init` and `Std`, unsafe and partial ones left out. There 867 types and 168 values of definitions and opaque constants change, and for each it accepts by `rfl` that the old and the new are equal; for none of 313 wrong pairs does it. The `rfl` test skipped proof terms; those in the files with a yes are checked there, as proofs of the changed statements.
- **How the files were found.** First a file was cut whose projections fit the reader's limit. Then we used the program's answers about single declarations, each with all before it taken for accepted. At the usual budget nearly all of these answers were taken over from an earlier run. At ten times it the refusals for depth, on which 67 theorems rest, were taken over too, so more may pass there. Then a file was cut with the theorems that rest on no refused declaration, without those whose universe levels go above the bound, and `verify` was asked about that file. Only its answer counts here.

**What keeps the others out.** A theorem is counted once, under the first declaration in its way. So with less in the way more of them reach the limit on universe levels, 142 where it was 64.

| Why | At the usual budget, version 0.18.0 | At the usual budget | At ten times it |
|---|---|---|---|
| the reader's limit for the projections of a file | 1,245 | 1,245 | 38 |
| universe levels above the bound 4 | 64 | 142 | 142 |
| too deep | 1,112 | 67 | 67 |
| nested inductive types, which the program does not read | 65 | 65 | 65 |
| the work budget for a declaration | 24,532 | 0 | 19 |
| a reduction that did not come, with structure eta too | 11 | 0 | 0 |
| a record that names something the export does not have | 2 | 2 | 2 |
| together | 27,031 | 1,521 | 333 |

"Too deep" is a limit of the program on terms and derivations, and "a reduction that did not come" is that a recursor met a value which the program could not bring into the form of a constructor. The 142 all rest on one declaration, `Std.BundledIterM.Equiv._proof_1`. No declaration was rejected in any of these runs.

**The runs**, one of each, on machines that had other work:

| File | Declaration records | Work budget | `verify` | Its processor time | Its memory | con-leche `4d39834` | nanoda `7aa17cf` |
|---|---|---|---|---|---|---|---|
| 70,318 theorems | 86,026 | 20,000,000, the usual one | yes, with structure eta, at the bound 4 | 2,362 s | 5,493 MiB | accepts | accepts |
| 38,895 theorems | 50,341 | 20,000,000 | yes, by con-leche's rules, at the bound 4 | 754 s | 3,321 MiB | | |
| 71,506 theorems | 87,606 | 200,000,000 | yes, with structure eta, at the bound 4 | 3,020 s | 6,421 MiB | accepts | accepts |
| 39,156 theorems | 50,697 | 200,000,000 | yes, by con-leche's rules, at the bound 4 | 828 s | 3,218 MiB | | |

con-leche took 91 s of processor time for the first file, and nanoda 82 s. The runs of `verify` are of this project's own copy (the program is the published one but for comments). The programs that wrote out the notes and cut the files are not in this repository yet.

### Two chapters, with a proof that Lean's own kernel checked

*Since release 0.19.0 (milestone EF7). The subject is release 11.0.0 of the [Principia formalization](https://github.com/willmcginnis/principia-mathematica-lean/tree/8d0f35b) (commit `8d0f35b`).*
For the files of the formalization's releases above, that the proved core accepts them is established by running the compiled program. For these two chapters, as for the four older files, no run is needed: that their declarations pass con-leche's rules, and that the universe levels they reach from level values 0 stay below a bound, is itself a theorem.

> **What Lean's kernel accepts is a proof that the declarations of two files pass con-leche's rules for Lean, with all that follows from it.** The files are ✱2, the 67 numbered propositions of that chapter that the formalization has, and ✱54, the 32 of that one, ✱54·43 among them, each with everything it uses: 401 and 1,236 declaration records.
> For the declarations of each, points 1 to 4 of the [full statement for every file](#one-theorem-for-every-file) hold, with N = 3 for ✱2 and N = 4 for ✱54. No hypothesis is left: none about a program, and none about a set theory, since the model is in Mathlib's `ZFSet`. Neither file has an axiom or a quotient constant.
> That each of the 67 and of the 32 names is the name of a theorem in the file is proved as well.
>
> These are theorems about two lists of declarations, written out in Lean. That the lists are what the formalization states is not proved. It rests on Lean's exporter, on our script that cut the chapters out of the export, and on our reader, which wrote the lists. The theorem about the [bytes of a file](#a-yes-is-about-the-bytes-of-the-file) is not applied to them here.

In Lean they are `pstar2_good_zf`, `pstar54_good_zf`, `pstar2_propositions` and `pstar54_propositions`, in [kernel-acceptance/](../kernel-acceptance/README.md#two-chapters-of-the-principia-formalization); Lean prints its three standard axioms for each. nanoda, a kernel for Lean that others wrote in Rust, accepts all four, with everything they use.

**What this does not say:**

- **that Lean's kernel accepts every declaration record as our reader wrote it.** It refuses 4 of the 401 (`LT.lt`, `LE.le`, `Pow.pow` and `NatPow.pow`) and 5 of the 1,236 (these and `List.hasDecEq._f`). There our reader writes a projection as the type's recursor, at a universe level that is equal to Lean's and written in another way, and Lean's kernel does not find the two equal. Each was given to it on top of the export's own declaration records, all of which it accepts;
- **that a statement in a list is the formalization's,** or that it says what the printed proposition says. What is proved matches the propositions by name only;
- **anything of ✱54 without reducibility.** Each of its 32 propositions is stated in the formalization, and so here, under a hypothesis `PM.Reducibility`, the axiom of reducibility for the system in question. None of the 67 of ✱2 has it;
- **that a proposition has a derivation in Principia's system.** A model is not a derivation ([docs/approach.md](approach.md#pass-conditions-for-gate-u-lane-z-and-lane-p));
- what a yes does not say of the model and of false statements ([above](#one-theorem-for-every-file)): that holds here too. And nothing here is about the rest of the formalization.

**How.** A program that nobody has to trust writes, for each declaration record, a proof that it passes con-leche's rules, and Lean's kernel checks that proof like any other. For ✱2·12 and ✱54·43 with a changed statement or a changed proof the program finds none; and a wrong proof that it was made to write is refused by the kernel.

**With Lean's axioms.** For one small file, Lean's own proof of the excluded middle (81 declaration records, among them Lean's three axioms and the quotient constants), points 1 to 4 for [files with Lean's own axioms](#files-with-leans-own-axioms) are proved in the same way, at the bound 4 (`em_good`, a test).

**Still trusted:** Lean's kernel, with its three axioms and its universes; that con-leche's rules are Lean's; and the exporter, the script and the reader, as said above. The compiled proved core is not: it says yes to both files, at the same bounds, and no theorem uses that. What the proofs cost is in [kernel-acceptance/](../kernel-acceptance/README.md#what-was-measured).

### 2,231 theorems of the Principia formalization in one file

*Since release 0.16.0 (milestone EF3). The subject is release 3.0.0 of the
[Principia formalization](https://github.com/willmcginnis/principia-mathematica-lean/tree/11fd166) (commit `11fd166`). Later releases
are larger; for release 11.0.0 see [above](#files-with-leans-own-axioms), for release 12.0.0 [here](#release-1200-of-the-principia-formalization), for release 13.0.0 [here](#release-1300-of-the-principia-formalization), for release 14.0.0 [here](#release-1400-of-the-principia-formalization), for release 16.0.0 [here](#release-1600-of-the-principia-formalization), for release 18.0.0 [here](#release-1800-of-the-principia-formalization). What this section says of the proved core is of version 0.9.3, which took no axioms.*

> **`proved-core verify` says yes, at the bound 4, to one file with 2,231 of the 2,282 theorems whose names begin with `PM.` in release 3.0.0 of the Principia formalization. So the
> [theorem for every file](#one-theorem-for-every-file) applies to it.** Both numbers count theorem records of the export, with helper theorems, lemmas that Lean generates, self-checks and restated copies.
> The export has 24 more theorem records from the formalization's own modules, under other names, which neither number counts: 14 private lemmas of its source, and 10 lemmas that Lean writes for one type, `Star9Drinker.Fm`. All 744
> numbered propositions of volume I that this release proves, by its own count, are in the file. The file holds the 2,231 theorems and everything they use, and each of
> its 4,164 records is the same as in the release's full export. The other 51 theorems are left out. Four are not accepted, because there Lean's
> kernel has to take two values of the one-element type `Unit` for the same, by a rule that con-leche's fragment does not have. Ten use one of those four. The last 37 use
> axioms of Lean's. The run used a work budget of 200,000,000 steps for each declaration, ten times the usual one; at the usual one, `verify` says yes to a smaller file, cut in the same way, with 2,224
> of these theorems. Checking the larger file took 181 seconds of processor time (226 by the clock) and 1.2 GB of memory, in one run on a busy machine. con-leche and nanoda accept it too, in about 5 and
> 3 seconds of processor time. Two things are trusted, and no theorem covers them: that the compiled program computes the checking function, and that the reader, which now also
> takes string literals and dependent projections, hands the file to it as written.

Since release 0.18.0 the reader is no longer trusted for a yes of `verify`: that yes is [about the bytes of the file](#a-yes-is-about-the-bytes-of-the-file). This section is about version 0.9.3.

**What this does not say.**

- **Not 2,231 propositions of Principia.** The count is of the theorems whose names begin with `PM.`. Among them are helper theorems, checks (`check_…`), parts of proofs that Lean names itself
  (`…_proof_1`) and 188 copies, restated for formulas with apparent variables. The number of the book's own propositions is 744, of the 3,231 that volume I asserts, both as
  [the formalization counts them](https://github.com/willmcginnis/principia-mathematica-lean/blob/11fd166/docs/PROGRESS.md). Whether a Lean statement says what the
  printed proposition says is that project's question, and was not looked at here.
- **A model, not a derivation.** A yes means what the [full statement](#one-theorem-for-every-file) says. The formalization states Principia's propositions in the form: this formula has a derivation in its version of Principia's
  system. That the file has a model does not by itself give such a derivation ([docs/approach.md](approach.md#pass-conditions-for-gate-u-lane-z-and-lane-p)).
- **Not the whole export.** That has 168,558 declaration records, most of them from Lean's own library, and declares things that the proved core declines, among them, in version 0.9.3, axioms and quotients.
- **A no is not a proof that something is wrong.** Only a yes has a theorem. The four theorems that are not accepted are valid: Lean, con-leche and nanoda accept them. More valid files get
  no yes; the kinds we know of are listed in [proved-core/](../proved-core/README.md#valid-files-that-get-no-yes). The program could in principle even reject a valid file. In our tests it rejects none that both con-leche
  and nanoda accept.
- **The larger budget does not weaken the yes.** The theorem holds for every work budget. A budget only decides how long the program tries before it gives up. Six theorems were not accepted at the usual one, and a seventh
  uses two of them.
- **The times are of one run each.** They compare programs that do different work ([docs/speed.md](speed.md#what-each-program-checks)). con-leche and nanoda ran with several threads, the proved core with one.

**How the file was made.** This project's slicer (milestone N3) starts from a list of theorems, follows every name they use, and copies the declaration records it meets from the
release's export. First came all of the 2,282 that need no axiom and nothing else the reader declines: 2,245. The proved core accepts all of the
declarations in that file but four. The file was then cut again without these and without the theorems that use them. It holds 2,389 theorems, 1,663 definitions and 112
inductive blocks: the 2,231 theorems, 158 other theorems that they use, and the definitions and types.

**How it was compared with the export.** A program works out, for every declaration record, a digest of all it is made of (kind, name, level parameters, type, value, constructors, recursors and their rules), and
looks the record up in the full export by its name. Of 4,164 declaration records 4,164 are the same. As a control, the statement of the last theorem was changed, and the changed file compared with the
file of 4,183 declaration records that it was cut from: the program reports that theorem and no other.

**How to repeat it.** The file is not in this repository. The list of 2,245 theorems, the slicer, this program and the one that counts the book's propositions are in [principia-file/ as release 0.16.0 has it](https://github.com/willmcginnis/proof-checking-across-foundations/tree/24c51e0/principia-file), with the steps from the
formalization's public release to the file, its sha256 and the answer to expect. The steps for release 3.0.0 were run as written twice, from the public repositories, each time in a fresh container: the export, both files and the answers were the same. (The directory as it is now has the steps for release 16.0.0.)

**The runs**, one of each, with proved-core 0.9.3 as in this project's own copy (the published one differs in comments only):

| File | Declaration records | Work budget | `verify` | Processor time and clock | Memory | con-leche `4d39834` | nanoda `7aa17cf` |
|---|---|---|---|---|---|---|---|
| 2,231 theorems of the release | 4,164 | 200,000,000 | yes, at the bound 4 | 181 s, 226 s | 1,160 MiB | accepts: 4.9 s, 1.7 s | accepts: 3.4 s, 1.5 s |
| 2,224 theorems | 4,151 | 20,000,000, the usual one | yes, at the bound 4 | 98 s, 129 s | 455 MiB | accepts: 4.3 s, 1.7 s | accepts: 3.2 s, 1.6 s |
| all 2,245 that need no axiom | 4,183 | 200,000,000 | no: four theorems declined | 185 s, 234 s | 1,160 MiB | accepts: 5.4 s, 2.7 s | accepts: 3.7 s, 1.7 s |

So the proved core takes some 37 times con-leche's processor time on the first file. con-leche and nanoda read the file with readers of their own. Their yes is a second opinion on the file. It says
nothing about how ours reads it.

**What the reader does.** A string literal is written out as the list of its characters. That the term stands for the string is proved, if the names in it mean what they mean in Lean; for that, the
file's `String.ofList`, `Char.ofNat`, `List` and all they use must have the same text as Lean 4.34.1's (of a theorem its statement only; its proof is not compared, but the core checks it), and otherwise the file is declined. A projection whose type depends on an earlier field is
rewritten to a use of the type's recursor. That the rewrite means the projection was not proved for version 0.9.3; for a yes of `verify` it is proved [since release 0.18.0](#a-yes-is-about-the-bytes-of-the-file). Nor is the result the same term for Lean's kernel: [a yes does not say that Lean's kernel accepts the file](#one-theorem-for-every-file). Since release 0.16.0 a projection out of a recursive structure is rewritten too; it was read wrongly before, and such a valid file was rejected.

<details>
<summary>The 51 theorems left out, by name</summary>

**Not accepted (4)**: `PM.lvl_iff_order`, `PM.lvlArg_iff_orderArg`, `PM.trap_unit`, `PM.trap_unit_compr`. In all four, one side of a comparison has a variable of type `Unit` where the
other has its one element, `()`.

**Use one of these (10)**: `PM.instDecidableLvlU._proof_1`, `PM.check_phi_implication_not_first_order`, `PM.check_second_order_not_first_p55`, `PM.check_phi_applied_order_two_p170`,
`PM.check_existential_equivalence_order_two_p171`, `PM.check_lowest_order_refuses_p171` and `PM.check_universal_phi_refused_comprehension` use the first; `PM.instDecidableLvlArgU._proof_1` uses the second;
`PM.trap_unit_compr_of` and `PM.check_pinned_trap_unit_compr` use the last.

**Use the axiom `propext` only (29)**: the lemmas `….injEq` that Lean writes for a constructor, that two of its values are equal exactly when their parts are. They are those of

- `PM.F`: `var`, `neg`, `or`;
- `PM.QF`: `atom`, `app1`, `app2`, `neg`, `or`, `all`;
- `PM.Ty`: `fn1`, `fn2`; `PM.Sh`: `prod`; `PM.Sys`, `PM.Style`, `PM.QModel` and `PM.F9.Reading`: `mk`;
- `PM.F9.EF`: `atom`, `app1`, `app2`, `neg`, `or`; `PM.F9.PE`: `pf`, `neg`, `or`, `all`, `ex`; `PM.F9.PF`: `el`, `all`, `ex`.

**Use quotients and `Quot.sound` as well (4)**: `PM.sound`, `PM.not_thm_of_countermodel`, `PM.star1_4_variant_not_a_theorem`, `PM.check_pinned_star1_4_variant`.

**Use `Classical.choice` too (4)**: `PM.classicalAll_spec`, `PM.QModel.classical._proof_1`, `PM.consistent_collapse`, `PM.consistent_collapse_of_style`.

**In the larger file only (7)**. Six run out of the usual budget: `PM.F9.Convention.t1_5` and `.t1_6`, `PM.F9.PrenexSwitch.t1_5` and `.t1_6`, `PM.F9.PrintedDrinker.t1_5` and `.t1_6`. The seventh, `PM.F9.rep_oneVar_printed`, is accepted at the usual budget, but uses the
last two.

None of the 51, and none of these seven, is among the 744.

**The 37 since release 0.17.0.** They were left out for their axioms, which `verify` now takes. With proved-core 0.11.2 it says yes to a file with every theorem of this release
but the 14 of the first two kinds. Counted by module, as in the [section above](#files-with-leans-own-axioms), that is 2,292 of 2,306.

</details>

### The files, and the older theorems about them

The proved core and the older program both accept these three files:

| File | What it holds | Declarations |
|---|---|---|
| the first subject | 195 of the 218 theorems of ✱1 to ✱5 on this project's list, those whose slice does not reach the hypothesis rule, with everything they use, `String` swapped for `Nat` | 399 |
| the first subject with `String` kept | the same slice without the swap | 726 |
| the ✱9 file | ✱9 without ✱9·31: 27 of its 28 propositions, with ✱9·31 absent in every form; each stated for every reading of ✱9 (below), with everything they use, `String` swapped for `Nat` | 361 |

A *reading of ✱9* fixes which definitions of "or" for quantified propositions are used (the
printed ones, or one of two variants), and which extra rule, if any, is added to ✱9's own.
Each of the 27 is stated with the reading as a variable.

**There is a fourth file, with all 28 propositions of ✱9 (since release 0.14.0, milestone BF5,
[below](#new-in-release-0140)).** Since release 0.16.0 the proved core accepts it; the older program does not, at the work budgets tried. Lean proves the same two statements about it as about these three,
in the form without a condition, and with one limit more: ✱9·31 is in it only under the printed definitions of "or".

Before release 0.15.0 there were two statements about each of the three. Since release 0.12.0 neither has a condition
about a program (milestone BF4, [below](#new-in-release-0120)). **They say less than a reader could take from them**
([next section](#what-the-older-theorems-leave-open)).

- **A model.** The file's constants have a model in Mathlib's `ZFSet.{3}`, with no assumed
  universe structure. Constants with level parameters are covered only at listed level
  values; at any other values nothing is said (milestones BF1 and BF2).
- **No proof of `False`, within a stated bound.** After the file's declarations, no closed
  term within the bound has a type equal, by the fragment's rules, to `∀ p : Prop, p`. The bound:
  its sorts are below 3, and its constants occur only at the listed level values
  (milestone BF3).

The versions of milestones BF1 to BF3 assume that the proved core's checking function accepts
the file's declarations, which was established by running the compiled program, outside Lean. In place of that, Lean now proves for each file
that its declarations follow the rules of con-leche's fragment and that the records of its inductive
types agree with the generated ones, on named fields (with `String` kept, for six types only after Lean's
binder annotation `outParam` is removed; that the file's own recursor type is definitionally equal to the generated one is not proved).
That the proved core, or the older program,
accepts a file is still a matter of running them, not a theorem.

**For the first subject there is also a model over "ZF-style axioms stated in Lean" (milestone U,
[below](#new-in-release-0130)), and not for the other files here.** (Since release 0.23.0 there is one for [the 188 propositions of ✱2 to ✱5](#the-188-propositions-of-2-to-5-over-the-same-laws) of a newer release.) "ZF-style axioms stated in Lean" is the label of both. Neither is a result in plain ZF: that ZF proves the
axioms they start from is an argument on paper, and the proof from them uses Lean's own logic.

A model is not a derivation: that a statement is true in a model does not by itself
give a derivation of the formula it is about. None of these statements is about the older program in
`checker/`, about Lean as a whole, or about plain ZF. All rest on this project's edited
copies of con-leche's fragment, which con-leche's authors do not maintain and have not
endorsed.

If `check` accepts all declarations its reader produces, they have a model at every level value given an instance of con-leche's set-theory class or its chain
of universes. Neither con-leche's pinned fragment nor this project supplies one (PC3); [`bounded-chain/`](../bounded-chain/README.md) has instances only of bounded versions of con-leche's classes, for the bounds 3 and 4 (BC1). The theorem for every file above has no such assumption, and covers the constants only below its
bound.

### What the older theorems leave open

**The two statements of milestones BF1 to BF5, a model and no proof of `False`, do not by themselves exclude a false equation, such
as `0 = 1`, among a file's theorems.** This record did not say so before release 0.15.0. Both statements are true as they stand.

The reason is the list of level values. The model is asked about a constant only at the listed ones, and at those alone it may
read two different elements of a type as one. In the first subject's list, for example, `Nat.rec` stands only at level 0, where it
cannot tell 0 from 1; in the other files' lists it stands at higher levels too, but the two statements say nothing of equations for those files either. Lean proves of an example that this
can happen: a small file whose one theorem says that the two elements of a two-element type are equal has a model of this kind at its listed
level values (`old_good_of_refutable` in
[`EveryFileDegenerate.lean`](../bounded-fragment/link/BoundedFragmentLinkTests/EveryFileDegenerate.lean)).

None of the four files has a theorem that states an equation between two terms that are apart, in the sense of the
[full statement](#one-theorem-for-every-file): that is part of what EF2 proves. It needed more than the two statements: that the
declarations follow con-leche's rules (known since BF4 and BF5), some more facts about the file that Lean's kernel evaluates, and the proof of the theorem for every file.

Which theorems this concerns:

- in `bounded-fragment/link/`, for the first subject, the `String`-kept file and the ✱9 file: those named `…_model`, `…_model_closed`,
  `…_no_proof_of_false`, `…_not_infer_forallProp`, `…_no_theorem_of_false` and `…_no_proof_of_False_constant` (the first subject has no
  theorem of that last name, since the file has no `False`); `qf_model`; and the general ones, named `run_…_bounded`, `run_model_bounded_of` and `run_model_bounded_covered`;
- in the same package, two general lemmas under these, `no_closed_proof_of_forallProp` and `no_proof_of_False_constant_of`, and in `bounded-fragment/` itself
  `model_exists`: in all three the set of level values is a parameter;
- in `kernel-acceptance/link/`, their versions without the acceptance condition, for the same three files and the full ✱9 file, and the
  general ones, named `checked_…_bounded` and `checked_model_bounded_of`.

It does not concern the theorems that a file's declarations follow con-leche's rules (`…_checks`), which have no such list, or
[`zf-stages/`](../zf-stages/README.md) and [`zf-wider/`](../zf-wider/README.md), whose models cover every level value.

### Other results

Separately, and without any model, each of the first subject's 195 theorem statements is
proved in Lean with no axiom, 193 from certificates checked by a small checker that is
proved sound and 2 by induction from those (milestone DC1). In the same way, each of the 28
numbered propositions of ✱9 is re-derived at the Principia formalization's own declared type
under one reading of ✱9's definitions, in one direction only (milestone DC2). Those are
results about the statements, not about the proof checker.

What is proved about the proved core is [above](#one-theorem-for-every-file). The model for a yes of `verify` rests on universes that Lean supplies. Plain ZF, set.mm
and the ramified theory of Principia Mathematica are further goals.

### New in release 0.29.0

**What the checker covers of Lean's kernel now has pass conditions, milestones K.1 to K.6.** They were worded after the results were seen, and each says so. K.1 (Π types and β), K.2 (proof irrelevance), K.5 (universe levels) and K.6 (literals) are met, each within limits that its condition states. K.3 (structures) and K.4 (inductive families) are in progress. What they say about coverage rests on named files, not on a theorem. The conditions are in the [milestone table](#milestones).

**Sentences that said more than was proved are corrected.** No theorem changed. These are the main ones; the [changelog](../CHANGELOG.md) has them all.

- Of the test after a yes (milestone EF10) these pages said that it compares with any reading of the file that passes con-leche's rules together with structure eta. The theorem compares with *accepted* readings, and that asks more: [above](#what-a-yes-covers-and-how-projections-are-written-out).
- Of the certificate checker in [derivation-certificates/](../derivation-certificates/README.md) milestone DC1 said that every entry it accepts is derivable from its premises. The theorem says: if the premises are derivable, so is the conclusion, whatever formulas are put for the letters. The 195 results need no more than that.
- Of the certificates for ✱9 (milestone DC2) these pages said that each one that is accepted yields the formalization's theorem. That holds wherever each real variable of the certificate (a free one, in today's words) has a value. The 28 results are as they were.

### New in release 0.28.0

**These pages call one program this project's checker: the proved core, [proved-core/](../proved-core/README.md).** The older program, [checker/](../checker/README.md), is kept as history, with its results. Until now "the checker" was the older one, and the pages said that it had no proof. No program, no theorem and no number changed, and what a yes means is the same.

### New in release 0.27.0

- **Change con-leche's rules for Lean so that no type higher than N can be formed, N being at least 1. A file that passes the changed rules has a model in a finite tower of sets over the natural numbers, at the level numbers for which its recursors were checked. The first subject, 195 theorems of ✱1 to ✱5 with everything they use and with Lean's strings kept, passes them within 5 levels of Lean's types as a copy with other numbers in its sorts. These levels are not the orders of Principia's ramified theory.** This is milestones FT1 and FT2. The statement in full, and what it does not say: [above](#levels-of-leans-types-a-copy-of-195-theorems-of-1-to-5-within-five).
- **In a fixed-type fragment of Principia's logic, with the axiom of reducibility assumed for every formula and the axiom of infinity as a premise, the declarations of one small Lean file have a nontrivial interpretation by numbers and relations on numbers. No rule of it tests the order of a formula.** This is milestone P2. The statement in full, what is assumed, and what it does not say: [above](#one-small-lean-file-inside-a-fixed-type-fragment-of-principias-logic).

### New in release 0.26.0

**At the usual work budget `proved-core verify` says yes, with structure eta, to one file with 19,930 of the 19,957 theorems that release 18.0.0 of the Principia formalization has outside the modules `PM.WithoutRed`, its part without the axiom of reducibility; and by con-leche's rules alone to one with 19,854.** Each of the two files has every numbered proposition of volumes I and II that the release proves, 3,090 and 2,937. Of the 76,253 theorems of `PM.WithoutRed` 74,695 were asked, in 24 files of their own: 66,167 are in a file with a yes of either kind at the usual budget, 63,946 of these in one by con-leche's rules alone, and 6,009 more, 5,609 of these by con-leche's rules alone, at ten times it, which was given only to files whose projections went beyond the usual one. This was measured, by runs of the compiled programs, file by file; the release as a whole was not checked, and the propositions are matched by name. The numbers, beside those of release 17.0.0: [above](#release-1800-of-the-principia-formalization).

### New in release 0.25.0

**Other projects, read again** ([docs/upstream.md](upstream.md)). What this record said about them had become wrong in places:

- soulgem's main theorems no longer have a hypothesis about universes. That they had one, and this project's theorems about a yes of `proved-core verify` have none, was the first difference that this record named between the two. In general it does more than this project does.
- con-leche-hol now proves in HOL4 what con-leche proves about its checking function, not only the theorem about the fragment.
- Lean itself comes with verified checkers, con-leche and con-ron.

New on that page are projects that [carry Lean proofs to set theory or to another prover](upstream.md#lean-proofs-carried-to-set-theory-or-to-another-prover). By their READMEs two of them have proofs in plain ZFC of what some Lean theorems say; this project has none.

### New in release 0.24.0

**At the usual work budget `proved-core verify` says yes, with structure eta, to one file with 70,318 of the 71,839 theorems of `Init` and `Std`, two parts of Lean's own library; with version 0.18.0 it was 44,808.** By con-leche's rules alone it is 38,895 theorems, where it was 37,432. In both files two of Lean's notes are written out first. This is measured, by runs of the compiled program. At the usual budget `proved-core check` 0.19.0 declines two valid files, made by hand, that 0.18.0 accepts ([known limits](../proved-core/README.md#known-limits)). The numbers, and what stops the rest: [above](#leans-own-library).

What changed is the search for derivations, in proved-core 0.19.0. The rules, the theorems about a yes and what a yes means are the same. How the search changed, and its known limits: [proved-core/](../proved-core/README.md#what-changed-from-version-0180-to-version-0190).

### New in release 0.23.0

**The 188 numbered propositions of ✱2 to ✱5, as release 16.0.0 of the Principia formalization proves them, have a model over the 28 laws of milestone U (milestone U2).** The label is again "ZF-style axioms stated in Lean". The statement, how it stands beside milestones U, Z and EF12, and what it does not say: [above](#the-188-propositions-of-2-to-5-over-the-same-laws).

Also: **other projects, read again**. Several verified checkers that are new to this record read all of Mathlib, and two of them, Doppio and soulgem, have a theorem about a finished program file: [docs/upstream.md](upstream.md).

### New in release 0.22.0

**Lean's own kernel has checked a proof that all 3,090 numbered propositions that release 16.0.0 of the Principia formalization proves, with everything they use, pass con-leche's rules (milestone EF12).** The statement, the premises that the propositions have, what is still trusted and what it does not say: [above](#all-numbered-propositions-of-one-release-with-a-proof-that-leans-own-kernel-checked).

Also:

- **Files with opaque constants (milestone EF11).** The statement, what it does not say, and which theorems changed: [above](#opaque-constants).
- **Lean's own library**: a yes to one file with 44,808 of the 71,839 theorems of `Init` and `Std` of Lean 4.34.1 at the usual work budget, and, by an earlier build of version 0.18.0, to one with 51,414 at ten times it; both are with structure eta, and two of Lean's notes are written out first ([above](#leans-own-library)).
- **The reader remembers what it worked out** when it looks for the type of a projection. Files with many projections cost it less, and one projection may cost it 10,000,000 units at most ([proved-core/](../proved-core/README.md#what-a-run-costs)).
- **Release 16.0.0 of the Principia formalization**: at the usual work budget a yes with structure eta to one file with 13,388 of its 13,453 theorems, and by con-leche's rules alone to one with 12,819 ([above](#release-1600-of-the-principia-formalization)).

### New in release 0.21.0

- **A second kind of yes, with structure eta (milestone EF9)**, for files that con-leche's rules alone do not settle. The two kinds are told apart by the first line of the answer, and each has its theorem. The statement, the rule and its limits: [above](#a-second-kind-of-yes-structure-eta).
- **After a yes, a test of how the projections are written out (milestone EF10)**: if it passes, no other accepted reading of the same bytes covers more level values ([above](#what-a-yes-covers-and-how-projections-are-written-out), with what *accepted* asks). That takes one item off the list of what is trusted, for an answer that has the line.
- **After a yes, a line on the operations that Lean's kernel computes by name** (milestone EF8, [above](#the-arithmetic-of-leans-kernel)). Before, a program of its own did this.
- **Release 14.0.0 of the Principia formalization**: with ten times the usual work budget a yes with structure eta to one file with 8,482 of its 8,531 theorems, and by con-leche's rules alone to one with 8,465 ([above](#release-1400-of-the-principia-formalization)).

The theorems about what a yes by con-leche's rules says of a file keep their statements, word for word: `verify_yes`, `verifyWith_yes`, `verifyBytes_yes`, `verifyBytes_means` and `verifyBytes_operations`. Those about the report that the command prints speak of both kinds of yes now.

### New in release 0.20.0

**For all fourteen operations that Lean's kernel computes by name, it is proved that the definitions in a file give the values of Lean's functions (milestone EF8)**, for a file with a yes that passes a second test, which `verify` runs since release 0.21.0 only. The statement, its conditions and what it does not cover: [above](#the-arithmetic-of-leans-kernel).

Also:

- **Release 13.0.0 of the Principia formalization**: with ten times the usual work budget a yes to one file with 7,848 of its 7,908 theorems ([above](#release-1300-of-the-principia-formalization)).
- **proved-core 0.14.4** is faster on the four crafted files on which `verify` had become slow, and says of each what it said before, or now ends where it had not ([proved-core/](../proved-core/README.md#what-a-run-costs)).

### New in release 0.19.0

**Lean's own kernel has checked a proof that two chapters of the Principia formalization, ✱2 and ✱54 of its release 11.0.0, pass con-leche's rules (milestone EF7).** The statement, what is still trusted and what it does not say: [above](#two-chapters-with-a-proof-that-leans-own-kernel-checked).

What is behind it:

- **The program that writes the proofs** (`KernelAcceptance/`, 0.4.0, not trusted) handles larger files: it computes with numbers by proved theorems, keeps longer steps to use them again, and can do a file in several modules.
- **The older theorems about four files** keep their statements. Their proofs were written again by the new program, and Lean's kernel checked them. nanoda was not run on the new ones.
- **The two chapters are published**, as parts of the formalization's export, in `subjects/`.

### New in release 0.18.0

**A yes of `proved-core verify` is about the bytes of the file (milestone EF5).** The statement, what is still trusted and what it does not say: [above](#a-yes-is-about-the-bytes-of-the-file). And, with ten times the usual work budget, it says yes to a file with 7,190 of the 7,235 theorems of the Principia formalization's release 12.0.0 (milestone EF6, [above](#release-1200-of-the-principia-formalization)).

What is behind it:

- **A description of the export format** in Lean, [`ExportFile.lean`](../proved-core/ProvedCore/ExportFile.lean): how a file is written, and what its records say. That no two files are written as the same bytes is proved.
- **The program writes back what it read** and compares it with the file, byte for byte. Each declaration is made from its record with a proof that the record says it.
- **Projections, numbers and strings**: for `verify`, milestone EF5 proves the literal values and, at covered levels in the specified declaration parts, the field value or that the term is a proof. ([bounded-fragment/](../bounded-fragment/README.md#the-bytes-of-a-file)) Before this release that was trusted.
- **Seventeen names.** Two files of release 0.17.0's tests lost their yes by this, and have to: one has a `Nat.add` of its own, the other a `Nat` whose recursor names a level parameter otherwise than Lean's.
- **`check` is as before**, but that the limit on projections grows with `--budget` for it too. For it the reader is still trusted.

### New in release 0.17.0

**`proved-core verify` takes files with Lean's three standard axioms and its quotient constants, and a theorem says what its yes means (milestone EF4).** With ten times the usual work budget it says yes to a file with 6,532 of the 6,599 theorems of the
Principia formalization's release 11.0.0. The statement, the measurement and the limits: [above](#files-with-leans-own-axioms).

What is behind it:

- **A model for the axioms.** [bounded-fragment/](../bounded-fragment/README.md#files-with-leans-own-axioms) proves that the model it builds along the check extends by `propext`, by the quotient constants, by `Quot.sound` and by `Classical.choice`, each
  where it is Lean's own and stands after what it speaks of. This has conditions, on scope, on the level values covered and on what the model does so far; every file with a yes meets them. `Classical.choice` holds in the model by the choice of the Lean in which the proof is made.
- **A second checking function** in [proved-core/](../proved-core/README.md#axioms-and-quotient-constants) 0.11.2, over the same core. It judges each declaration as before, and compares each axiom, and the quotient constants, with Lean's own. For a plain file the
  first function runs, and nothing changed: the [theorem for every file](#one-theorem-for-every-file) keeps its statement.
- **`check` still declines a file with an axiom or a quotient constant,** and the older theorems, which are about lists of declarations, do not cover one.

### New in release 0.16.0

**`proved-core verify` says yes to a file with 2,231 of the 2,282 theorems whose names begin with `PM.` in release 3.0.0 of the Principia formalization (milestone EF3).** The run used ten times the usual work budget. What the yes means, and what it does not:
[above](#2231-theorems-of-the-principia-formalization-in-one-file).

What is behind it is a rebuilt proved core, [proved-core/](../proved-core/README.md) 0.9.3. The one of release 0.15.0 could not read this file.

- **It remembers.** While it checks a declaration, it keeps types, reductions and pairs of terms found equal, each with its derivation by con-leche's rules, and can use them again.
- **It computes with whole numbers.** For adding, multiplying, subtracting, powers and two comparisons, theorems about all numbers say that the usual result follows from con-leche's rules. The core computes
  the result and returns that derivation. It does this only where the facts that these theorems assume of the file's `Nat` and of the operation hold, which it checks.
- **It uses η for functions**, a rule that con-leche's fragment has and the older core did not use.
- **Its reader takes string literals, and projections whose type depends on an earlier field.** No theorem covers the reader. (Since release 0.18.0 a yes of `verify` does not rest on it; for `check` it is still trusted.)

The [theorem for every file](#one-theorem-for-every-file) keeps its statement. The checking function it is about is the new one. The other published theorems about a run of the proved
core keep their statements too; what "accepted by the proved core" means in them is acceptance by the new core.

**The full ✱9 file is accepted now.** The proved core used to run out of its work budget on a lemma that ✱9·31 needs. The new one accepts the whole file, all 28 propositions of ✱9 (✱9·31 only under the
definitions as printed), at the usual budget, and `verify` says yes to it at the bound 3. Milestones BF5 and EF2, about the same file, do not rest on this: no program's answer is used there.

**The proved core and the older program have parted.** The proved core began as a re-implementation of the older program's checks, and through release 0.15.0 the two gave nearly the same answers. On the same 1,012 test files, with version 0.19.0 of the proved core (0.9.3 accepted one file fewer):

- the proved core accepts 279: the 264 that the older program accepts, and 15 more, which con-leche and nanoda accept too. Two of the 15 are the valid fixtures that the older program [wrongly
  refuses](../checker/corpus/README.md#three-rows-a-known-fault-of-ours-refuses);
- it declines 19 that the older program rejects. con-leche and nanoda accept eight of these;
- it rejects 14 that the older program declines. Seven of these are fixtures that con-leche's own list expects to be accepted: they use constants that con-leche has built in and the files do not declare. con-leche rejects the other seven, one by that list and six when run on them.

**`verify` remembers larger shared parts of terms and levels** when it follows the universe levels. In release 0.15.0 a small file could keep it busy there for a very long time. A file made to be awkward may still take long or be declined; that is never a yes.

### New in release 0.15.0

**One theorem for every file (milestone EF1), and the same for four named files (milestone EF2).** The statement and its limits are
[above](#one-theorem-for-every-file). Until now the theorems with no assumed universe structure were about named files.

What is behind it:

- the command `verify`, in [proved-core/](../proved-core/README.md#the-command-verify) (then version 0.7.6), and tests of it that a reader can run,
  [verify-tests/](../verify-tests/README.md);
- the theorem, in [bounded-fragment/](../bounded-fragment/README.md#every-file) (link package 0.6.2). It describes the levels
  without a list, and its model gives different values to two closed terms that are apart, if both are within the bound;
- the four files, in [kernel-acceptance/](../kernel-acceptance/README.md#the-four-files-in-full) (link package 0.5.1). As a control, for the full ✱9 file with
  one theorem's statement altered to `0 = 1` Lean proves that the statement fails.

**A correction to what was published before.** The theorems of milestones BF1 to BF5 do not by themselves exclude a false equation such as
`0 = 1`. They are true as stated:
[what the older theorems leave open](#what-the-older-theorems-leave-open).

**The older program's corpus lists are now of its version 0.6.0.** Until this release they were of version 0.3.2. Of con-leche's 755 fixtures the
older program accepts 170; official Lean 4.36.0's program `leanchecker` refuses two of these, each over the name of a recursor's level parameter only, which Lean's kernel itself does not read. A
known fault of ours wrongly refuses two valid files. The lists and the causes: [checker/corpus/](../checker/corpus/README.md).

**Lane S says what it is.** It was described as the same kind of soundness result in set.mm. Its milestones S1 and S2 are about something
else: whether Principia's propositions, as formalized, match assertions of set.mm. The lane is reworded, and both have pass conditions
([docs/approach.md](approach.md#pass-conditions-for-lane-s)). S1 is met, for ✱4·21; S2 is in progress. The comparison is this project's own.

### New in release 0.14.0

*The two statements about `False` and a model in this section leave a false equation such as `0 = 1` open
([above](#what-the-older-theorems-leave-open)).*

**Theorems about all 28 propositions of ✱9 (milestone BF5).** The ✱9 file of the earlier releases has 27 of them: ✱9·31 was left out,
because the proved core did not finish a lemma its proof needs. The full ✱9 file has ✱9·31 too, only under the definitions as printed: 657 declarations, with
`String` swapped for `Nat`. Lean proves about it, with no assumption about any program:

- its declarations follow the rules of con-leche's fragment, one after another from the empty
  environment, at every level oracle (any correct way to decide when two universe levels are equal or ordered);
- the records of its 45 inductive types agree with the generated ones, on the fields
  [proved-core/README.md](../proved-core/README.md) names; for three of them (`HAdd`, `Membership`, `HAppend`) only
  after Lean's binder annotation `outParam` is removed, that `outParam` is stored as the identity is proved, and
  that the file's own recursor type is definitionally equal to the generated one is not proved;
- it has a model in Mathlib's `ZFSet.{3}`; and after it no closed term within the bound of sorts below 3
  and the listed level values proves `False`, neither `∀ p : Prop, p` nor the file's own constant;
- it stores ✱9·31, `((∃x)φx ∨ (∃x)φx) ⊃ (∃x)φx`, at the statement written out in the theorem.

Each of these but the last is the statement proved for the ✱9 file without ✱9·31 (that about `outParam`: for the `String`-kept file), with the other
declarations and list of level values put in.

**Why it could be done.** The proof of ✱9·31 needs a propositional tautology in four letters, and Lean's proof of
that evaluates a truth table. The derivation checked here writes each step once and refers to it where it is
needed again. The lemma has 22,236 distinct reduction steps; with no step shared there would be 66,201,080. Both were counted
on the derivation checked here. Why the proved core of that time ran out of its budget was not measured.

**The limits.**

- ✱9·31 is covered only under the definitions as printed, with or without an added rule. The other 27 are stated for every reading.
  ✱9·31's proof in the file is the formalization's own and takes another way than Principia's printed one.
- 204 constants with level parameters are covered only at 332 listed entries (each a constant with its level values), sorts below 3. The other 453 have none and are
  covered outright.
- The proved core as it was then (0.7.0) does not accept this file, and the older program (0.6.0) does not either. (The proved core of [release 0.16.0](#new-in-release-0160) does.) At 200,000,000 steps a declaration,
  each accepted 655 of the 657 and ran out of the work budget on two, `PM.not_or_intro` and that lemma
  (`PM.F9.Star9_31Printed.tautF_thm`). On the lemma an earlier version of the core, 0.6.0, ran out at 2,000,000,000 and 20,000,000,000 steps too.
  So there is no theorem about this file with a program's acceptance as its condition, and this
  says nothing about the older program in `checker/`.
- What stays outside Lean: that the Lean term is the file's content; that the file is ✱9 of the
  formalization at its commit `757ca2d`, and how it was cut and `String` swapped; and that the reader's terms for
  142 projections and for the numbers 0 to 4 mean what they replace.
- A model, not a derivation in Principia's system. Not a result about plain ZF, and not that Lean is consistent.
  It uses this project's edited copy of con-leche's proofs, which con-leche's authors have not endorsed.
  (Milestone DC2 is a different result: a derivation of each of the 28 in a small system, under the printed reading.)

The ✱9 file without ✱9·31, and the theorems about it, are unchanged. Details:
[kernel-acceptance/](../kernel-acceptance/README.md#the-full-9-file-and-why-it-could-be-done).

**Licence tags corrected.** Seven files that repeat or restate parts of con-leche's text are now under
Apache-2.0 only, and each says which. In four it is one step of a proof: `EndToEnd.lean` in `proof-slice/`, `NoProofOfFalse.lean` and
`NoProofOfFalseRun.lean` in `bounded-fragment/link/`, and `General.lean` in `kernel-acceptance/link/`. In three it is definitions
or statements: `Induct.lean` and `TupleTag.lean` in `proved-core/`, and `Census.lean` in `bounded-fragment/`.

### New in release 0.13.0

**The first subject has a model over ZF-style axioms stated in Lean (milestone U).** This is about one file: 195
of the 218 theorems of ✱1 to ✱5 on this project's list, with everything they use, `String` swapped for `Nat`.
The new package [zf-stages/](../zf-stages/README.md) states a set interface of 28 laws. In place of the universes of con-leche's
proof it has stages of the cumulative hierarchy: in the intended structure, V<sub>ω²·n</sub> for n ≥ 1, and at n = 0 the
set of all subsets of a one-element set. No law is replacement or choice, and none asks for
an inaccessible cardinal. Lean proves that in every structure satisfying the laws:

- each of the file's 399 constants lies in the set its declared type denotes, at every level value: the six
  inductive types and `List` eliminated into every sort are among them;
- every definition's value and each of the 195 proofs lies in the set its type denotes, with two limits: the type written on a `let`
  is not covered, and of a type passed as an argument it is only said that it has a value;
- every sort is a set that is a member of the next one;
- no constant has the type `∀ p : Prop, p`, and no closed term of [a stated shape](../zf-stages/README.md#why-this-file-does-not-need-more) has a type equal to it by con-leche's rules.

No program's verdict is assumed: as in release 0.12.0, Lean checks a derivation which shows that the file's declarations
follow con-leche's rules. The weaker laws are enough because the file has
[a certain shape](../zf-stages/README.md#why-this-file-does-not-need-more), which Lean checks separately. Above all, a
function type passed on as a value never depends on its variable. Files without that shape are outside the theorem.

**What it does not show.**

- **Not "plain ZF".** That ZF without choice proves each of the 28 laws is an argument on paper,
  [docs/zf-laws.md](zf-laws.md). This project's own reviews read it; no proof checker has checked it. The proof from the
  laws uses Lean's logic, which is stronger than ZF.
- One structure that satisfies the laws is built inside Mathlib's `ZFSet`. That shows that the laws hold together, given Lean and
  Mathlib. It does not show that ZF proves them.
- Nothing about the other files, about every file a checker accepts, or about the older program in `checker/`. A model,
  not a derivation. What stays outside Lean about the file itself is as in release 0.12.0.
- Milestone Z stays not started. Its proposed first stage says, with no limit on the terms, that the file does not prove `False`;
  here that is shown for the file's constants and for closed terms of the stated shape only. (The theorems also hold with the
  proved core's acceptance as their premise, which is the form that stage has.) Proving the laws in set.mm belongs to Z's
  later goal, and none has been proved there.

**Six Metamath verifiers on the Principia formalization's ramified files.** That project publishes, beside `pm.mm`, two databases that go from
✱1 to ✱13·101: `pm-ramified.mm`, with the axiom of reducibility, and `pm-ramified-compr.mm`, without it and with two assumptions
of comprehension at the lowest order. At its commit `1679157` all six verifiers accept the proofs of all three files, and reject every copy
with a fault in a proof, a statement or a condition. A copy with a false rule added is accepted, since a verifier takes the assumptions as given.
420 verdicts, each as expected. One qualification: mmj2's grammar pass, which is separate from
its proof check, refuses the notation of `pm-ramified-compr.mm`. In that file 10 of 376 theorems rest on comprehension;
in `pm-ramified.mm` three rest on reducibility, ✱12·1, ✱12·11 and ✱13·101. This shows that each proof follows from its file's assumptions. Whether those
are Principia's was not judged. It meets no milestone. The harness now pins every verifier:
[metamath-harness/](../metamath-harness/README.md).

**Five Lean checkers timed on the same files (milestone B1, in progress).** On a shared, busy machine,
this project's two programs, the older one and the proved core, took 63 and 72 times con-leche's processor time on the ✱9 file, about 2.5 to 5 times on the other two, and they
decline the whole Principia export, which con-leche, nanoda and official Lean accept. The five do not do the same work, and different things are proved about them.
Tables and conditions: [docs/speed.md](speed.md). B1's pass condition was worded after these results were
seen, and one clause is not met: that the script asks each program for one thread. Only con-leche and nanoda have an option for that.
Besides, three of the four files were not published then, so others could not repeat those runs. (Two of the three are [here](../finite-tower-acceptance/files/NOTICE.txt) since release 0.27.0.)

### New in release 0.12.0

*What these theorems leave open: [above](#what-the-older-theorems-leave-open).*

**The theorems about the three files are now also proved without assuming that a program accepts
the file (milestone BF4).** Until now each of them had a hypothesis: that the proved core's checking function accepts every
declaration of the file. That was established by running the compiled program, outside Lean.
The new package [kernel-acceptance/](../kernel-acceptance/README.md) proves all 19 theorems of
`bounded-fragment/link/` about these files that had it, with it removed and nothing else changed.

What Lean proves in its place, for each file:

- its declarations pass con-leche's checks, one after another from the empty environment: each
  satisfies the rules of con-leche's proof fragment, at every level oracle (any
  correct way to decide when two universe levels are equal or ordered);
- every inductive type's records agree with the generated ones that are stored, on the fields
  [proved-core/README.md](../proved-core/README.md) names. The type record's `numIndices` is not one of
  them, as in Lean's own kernel. In the `String`-kept file six types (`HPow`, `HAdd`, `HMod`, `HSub`,
  `HMul`, `HDiv`) agree only after `outParam` is removed from the generated recursor; that the file's own recursor type
  is definitionally equal to the generated one is not proved.

How: a program that is not trusted writes each derivation as a proof term, and Lean's kernel
checks it. The proof does not run the proved core. nanoda, a separate checker, accepted the two facts
of each file with everything they depend on; it was not run on the 19 theorems.

What did not change:

- the coverage. Constants with level parameters are covered only at listed level values (17 at
  32 entries, 165 at 244, 103 at 197, for the first subject, the `String`-kept file and the ✱9 file), and
  "no proof of `False`" is about closed terms within that bound and with sorts below 3;
- the files. The first two hold 195 of the 218 theorems of ✱1 to ✱5; the third, 27 of ✱9's 28
  propositions, with ✱9·31 absent in every form. In the first and the third `String` is swapped for `Nat`;
- what is outside Lean about each file: that the Lean term is its reading, how it was cut
  from the Principia formalization's compiled code, the swap, and what the reader's terms for projections and
  number literals mean;
- what is not claimed. This is not a proof that the proved core accepts the files, not a proof
  about the older program in `checker/`, not a consistency result for Lean, and a model is still not a
  derivation in Principia's system. It uses this project's edited copy of con-leche's proofs, which
  con-leche's authors have not endorsed.

The older theorems are still there, with their hypothesis. `qf_model`, about the small test
file `QF`, still has it and has no version without.

`bounded-fragment/link/` is now 0.4.3: its generators no longer write the path of an unpublished design
record into the files they generate. No theorem in it changed.

### New in release 0.11.0

This section describes release 0.11.0. For the three files, release 0.12.0 (above) also proves these theorems
without the condition this section speaks of, acceptance by the proved core. `qf_model` and the general theorems keep it.
What all of them leave open: [above](#what-the-older-theorems-leave-open).

**More of Lean is covered (milestone PC4).** The proved core and the older program now check four things that the
versions published before declined or rejected:

- K-like reduction: a recursor of a type like `Eq` reduces when the types allow it, without
  waiting for its argument to become a constructor;
- binder annotations: Lean removes `outParam`, `semiOutParam`, `optParam` and `autoParam`
  from binder types when it writes a recursor, and the comparison of recursors now allows
  for that;
- function-valued recursive fields, also called reflexive fields;
- number literals, read as terms built from `Nat.zero`, `Nat.succ`, `Nat.add` and `Nat.mul`.

Still declined: mutual and nested inductive types, string literals, axioms, quotients.
Neither program uses η. (Since [release 0.16.0](#new-in-release-0160) the proved core takes string literals and uses η for functions, and since [release 0.17.0](#new-in-release-0170) its command `verify` takes Lean's three axioms and its quotient constants. The older program does none of this.)

**Number literals rest on the reader, not on a proof.** (For a yes of `verify` they no longer do, [since release 0.18.0](#a-yes-is-about-the-bytes-of-the-file).) That the term built for a literal
denotes the number is proved, if the four names mean zero, successor, addition and
multiplication. That a file's own constants do mean that is not proved. Without a guard, a
crafted file whose `Nat.add` returns its first argument made `(1000 : Nat) = 0` provable. So a
file with any number literal is accepted only if its `Nat`, and each `Nat` operation on a
fixed list that it declares, have the same text, once read, as Lean 4.34.1's own. This
declines many genuine files too: 7 of the 16 listed operations have no recorded text, the
text can change with the order of the declarations, and other versions of Lean may define the
operations differently. A literal above 256 is also declined unless `Nat.add` and `Nat.mul`
are declared before the declaration it is in. The recorded texts were made from this project's own exports:
the `String`-kept file, and the slice of all 28 propositions of ✱9 that the ✱9 file is cut
from. So for those two files the guard compares Lean's text with itself.

**A published term changed its meaning.** Theorems published in earlier releases
(`run_accepts`, `run_model` and `run_blocks_faithful` in `proved-core/`; `run_model_bounded`
and `firstSubject_model` in `bounded-fragment/link/`) say that a file's inductive types are
stored as the file describes them, by the predicate `BlockMatches`. Their text is unchanged
and their meaning is not:

- before, the file's recursor had to equal the generated one exactly; now it has to equal
  the generated one after Lean's binder annotations are removed from that, at the places
  where Lean removes them, except the binders inside the induction hypothesis of a
  function-valued recursive field, where Lean removes them and our programs do not;
- for a type from which nothing is removed the two meanings are the same, and that is every
  inductive type of the first subject (both proved). In the `String`-kept file, `outParam` is
  removed in six types (`HPow`, `HAdd`, `HMod`, `HSub`, `HMul`, `HDiv`); in the ✱9 file, in
  none;
- the theorems' hypothesis, acceptance by the proved core, is now about version 0.7.0,
  which accepts more than 0.4.1 did.

What is stored, and what the model is a model of, is the generated type. That each removed
annotation is stored as the identity function is a separate theorem. That the file's own
recursor type therefore equals the stored one, up to unfolding the identity, is argued, not proved.

**Files that replace Lean's own `outParam`.** Both programs used to accept some of them where
official Lean refuses, and no longer do:

- Lean's kernel removes the four annotations by their names. If a file declares `outParam`
  as something other than the identity function, for example `fun α => α → α`, removing it
  changes a type. The removal by name is known: [lean4 issue 15704](https://github.com/leanprover/lean4/issues/15704) was
  closed with the answer that the kernel assumes the official prelude and
  makes no guarantees if a file replaces its definitions. con-leche looks at the definition
  instead of the name, and states this as a difference from official Lean.
- So verdicts can differ. We replayed 45 test files through Lean 4.36.0's kernel, which builds
  the recursors itself. It refused 25. con-leche (`4d39834`) and nanoda (`0da9f98`) both
  accepted 15 of those, and our two programs, at unpublished versions 0.6.3 and 0.5.3,
  accepted 14. Fourteen of the 15 are about these names; the other is the level difference below.
- We found no false statement accepted this way: the model theorem is about what our proved
  core stores. Both programs now accept no file that declares any of the four names as
  anything but the plain identity function. The versions published earlier have no such check.

Three harmless differences from official Lean remain, of those we know:

- Official Lean 4.36.0 refuses
  `def X.{u,v} : Sort (succ (max u (imax u v))) := Sort (max u v)`. The two levels are equal
  for every `u` and `v`. Our level comparison finds that, and so do con-leche's and nanoda's;
  con-leche lists this difference in its overview.
- In a file with no number literal, a `Nat` operation defined differently from Lean's is
  judged by the file's own definition; official Lean and nanoda compute such operations by
  name, so verdicts can differ. On one crafted file, whose statement is false by the file's
  own `Nat.add`, nanoda accepts, con-leche declines and our programs reject.
- Our programs and con-leche accept a recursor whose level parameters have other names than
  Lean's; official Lean's program for export files, `leanchecker`, does not. (Lean's kernel does not read those names.)

**The two new files (milestones BF2 and BF3).** In numbers, what the models cover:

| File | Constants without level parameters, covered outright | Constants with level parameters, covered only at the listed values |
|---|---|---|
| the first subject | 382 | 17, at 32 entries |
| the first subject with `String` kept | 561 | 165, at 244 entries |
| the ✱9 file | 258 | 103, at 197 entries |

- ✱9·31, `((∃x)φx ∨ (∃x)φx) ⊃ (∃x)φx`, is not in the ✱9 file in any form. Its proof uses a
  truth-table evaluation that version 0.6.0 of the proved core did not finish within
  2,000,000,000 steps, nor within 20,000,000,000; version 0.7.0 was run on it at 200,000,000,
  and ran out too. (The rebuilt core of [release 0.16.0](#new-in-release-0160) accepts it at the default budget.) The model
  theorem needs every declaration accepted, so the file was cut without it. (✱9·31 is among
  the 28 propositions that milestone DC2 re-derives, without the proved core. Release 0.14.0, above, adds
  theorems about a file that has it, under the definitions as printed, also without the proved core.)
- Both programs accept the ✱9 file at a budget of 200,000,000 steps a declaration. That is
  the budget they were run at, not a measured minimum. At the default of 20,000,000, version
  0.6.0 of the proved core declined three of its theorems because the budget ran out; that was
  not run again with 0.7.0. The core of release 0.16.0 accepts the file at the default.
- The `String`-kept file and the ✱9 file declare a `False` of their own; for them the
  statement is also proved with that constant in place of `∀ p : Prop, p`.
- What stays outside Lean for each file, besides acceptance: that the Lean term the theorem
  names is the reading of the file (checked by regeneration, byte comparison and a round
  trip); that the reader's rewriting of projections (`s.1`) as recursor applications keeps their
  meaning (2, 46 and 73 projections in the three files, in the table's order); and, for the two files with number literals,
  that Lean 4.34.1's `Nat` operations are what their names say.

One more file, `QF`, has the same model theorem. It is a test, not mathematics: four
inductive types and no theorem, there because one of them has a function-valued recursive
field.

Details: [proved-core/README.md](../proved-core/README.md),
[checker/README.md](../checker/README.md) (with the valid files that the older program wrongly
refuses) and [bounded-fragment/README.md](../bounded-fragment/README.md).

**The upstream checks are complete (milestone E2).** con-leche, con-ron and con-agua each
accepted the full export of the Principia formalization's release 3.0.0 and rejected two bad
files, and the axioms of all their main theorems were printed
([docs/verification.md](verification.md)).

### How it got here

What was measured while the plan was made:

- **The subject.** The Principia Mathematica derivations use no axioms, so the target is
  ZF rather than ZFC. They reach at most universe level 2 and use no quotients.
- **The kernel features they need**, found by switching off, in an
  instrumented nanoda, each feature that could be switched off: eta for functions (17 declarations); K-like reduction (only through
  `eq_of_heq`); proof irrelevance (only through `String`); structure eta or unit (2 test
  theorems). Nat literal arithmetic is used in 269 declarations, but with it switched off the
  run ran out of stack or memory, so which declarations need it was not measured; string
  literals, used in 200, could not be switched off.
- **The Metamath side.** All six verifiers in set.mm's own CI accept set.mm at `405ce88`
  and reject a planted bad proof. The 346 set.mm theorems that cite Principia use only
  logic and ZF: no axiom of infinity, no choice. Two programs agree on that.
- **con-leche**, the Lean FRO's verified checker, accepted all 167,603 declarations of the
  Principia build, at the formalization's commit `8dbf6e2` (whose export is byte-identical to that of the subject pin `6b95af9`), in that formalization's own
  release check, which its `docs/VERIFICATION.md` documents. This project's own run is separate: in
  it con-leche, con-ron and con-agua each accepted the full export of release 3.0.0,
  168,558 declaration records ([docs/verification.md](verification.md)).

Surveyed: the upstream projects ([docs/upstream.md](upstream.md)). Built,
and later checked again: con-leche, con-ron and con-agua; each step and its result, with the one that is marked *differs*, is in
[docs/verification.md](verification.md).

Done: the slicer (milestone N3), a tool that cuts a self-contained export holding
exactly the declarations a chosen set of theorems depends on. Its slices of ✱1 to ✱5 were
accepted by con-leche and by nanoda.

Published as alpha code, work in progress: the older program ([checker/](../checker/README.md)), then at version
0.2.0, with a small proof experiment over con-leche's proof fragment
([proof-slice/](../proof-slice/README.md)) and the Metamath harness that measured
milestone M1 ([metamath-harness/](../metamath-harness/README.md)).

Published in release 0.5.0, and replaced by version 0.6.0 in release 0.11.0: version 0.3.2
of the older program. It checked inductive blocks, computing for each the conditions of
con-leche's fragment, and implemented ι-reduction; no proof connects that code to the
fragment. On one run,
on the first subject (the slice of the 195
theorems of ✱1 to ✱5 whose slice does not reach the hypothesis rule, with `String`
swapped out: 399 declarations), it accepted all 399: the 195 theorems, the 177
definitions and the 27 members of the six inductive blocks; the file exits 0. Each of 19
deliberately broken variants of the subject was rejected, and 3 correct controls were
accepted; 106 of 106 checks of that run passed. Four independent reviews read the code of
versions 0.3.0 to 0.3.2; none of them is a proof. Of the two that read 0.3.0, the first
reported no finding and the second found three defects. Version 0.3.1 fixed the first two,
and the third for the case found; a review of it found the first two fixed and two narrower
routes to the third, on which one declaration's own verdict could be wrong while the file
still exited 2. Version 0.3.2 closed both routes, and a review of it found them closed and
reported no new finding. Each fix has a test (its
README).

The older program, at version 0.6.0, implements parts of K.1 (Π types, β-reduction), K.2 (proof
irrelevance), K.3 (structures: projections), K.4 (inductive types: single blocks, reflexive
ones included, not mutual or nested, and ι), K.5 (universe levels) and K.6 (number
literals, not string literals). The proved core implements parts of all six too (milestones PC2 and PC4), and K.1 to K.6 are about that
program: K.1, K.2, K.5 and K.6 are met, each within the limits that its condition states, and K.3 and K.4 are in progress
([below](#milestones)). What they say about coverage rests on named files, not on a theorem.

Done: milestone PC1, a re-implementation of checker 0.2.0's definition and
theorem checks, proved against con-leche's fragment, met by proved-core 0.2.0 (published
in tracker release 0.5.0, replaced in release 0.6.0 by version 0.3.3; the 0.2.0 copy and
its README are in this repository's history). For any declaration list the trusted reader
produced, every definition and theorem that version marked accepted satisfied
con-leche's `DefOk`/`ThmOk` against the declarations before it; inductive-block members and
declined declarations were unchecked assumptions. That proof was not about checker 0.3.2.
On the first subject it accepted 367 of the 372 definitions and theorems, 192 of the 195
theorems, and exited 2. Its agreement with checker 0.2.0's core was measured, not proved:
on the subject the 399 per-declaration lines were identical, and on 11 altered and control
files the output and exit code were identical. Its statement
that a model exists needs an instance of con-leche's `IndLib` that neither con-leche's
fragment at the pinned commit nor this development supplies.

Run beside this: an independent check of `pm.mm`, the Metamath database of ✱1 to ✱5
that the Principia formalization's project makes, as published at that project's commit
`7c9b1fa` (sha256 `84943fbd…f04c97e1`). Six Metamath verifiers accepted it, each of seven
altered copies was rejected by all six, and an unfolded copy whose only assumptions, beside
the two rules that build formulas, are PM's ✱1·1 to ✱1·6 was accepted by all six: 78 of 78
verdicts as expected (`verify_matrix.sh` 0.2.0, which for three of the verifiers now also
needs exit status 0 and, for two of them, the line that shows the run finished). That
project's own unfolded database at the same commit has the same statements as ours and
differently written proofs, and all six accepted it too. An earlier run, on the file at
commit `4aae893`, gave the same verdicts; outside comments the two files are the same. This
shows that each proof follows from the database's assumptions, not that the statements are
PM's as printed. Details: [metamath-harness/](../metamath-harness/README.md).

Done: milestone PC2, a re-implementation of checker 0.3.2's checks, proved
against con-leche's fragment ([proved-core/](../proved-core/README.md), version 0.3.3). It
is separate code, not checker 0.3.2, and not a proof about checker 0.3.2. For any
declaration list the trusted reader produces, every definition, theorem and inductive
block the re-implementation marks accepted satisfies con-leche's `DefOk`, `ThmOk` or
`IndOk` against the declarations before it (for a block: the specification read off its
records satisfies `IndOk`, and the records are proved to agree with the block generated
from it on the fields its README names, not on every field), and ι reduces by rules of
the fragment. On the
first subject it accepts all 399 declarations and exits 0. What that rests on:

- its statement that a model exists needs an instance of con-leche's `IndLib` that
  neither con-leche's fragment at the pinned commit nor this development supplies, so it
  says nothing yet about any particular set theory;
- the reader, the projection rewrite, the report and Lean's compiled code are trusted,
  outside every theorem (what is trusted for the later command `verify`
  is [above](#a-yes-is-about-the-bytes-of-the-file));
- mutual and nested inductive blocks are declined, not covered;
- its agreement with checker 0.3.2 was measured, not proved: output identical on the
  subject, on the subject at 7 small work budgets and on 22 altered copies; on 329 rows of
  con-leche's test corpus, 320 identical, 1 identical once an escape of a line break in a
  name is undone, and 8 where it rejects and checker 0.3.2 declines; on none of these files does
  it accept a file or a declaration that checker 0.3.2 does not.

The figures are in [proved-core/README.md](../proved-core/README.md#what-was-measured);
the run was repeated on the published copy, with the same results.

Added: milestone P, the end goal of lane P (soundness against the ramified
theory of Principia), and proposed pass conditions for it, for gate U and for lane Z
([docs/approach.md](approach.md#pass-conditions-for-gate-u-lane-z-and-lane-p)).
They are proposed wording; none of the three is started.

Milestone PC3, met by [proved-core/](../proved-core/README.md) version 0.4.0: the
assumption of PC2's model statement is reduced, not removed. PC2's statement holds for any
`V` with an instance of con-leche's `IndLib`. Version 0.4.0 builds `IndLib` from any
instance of con-leche's `UnivLib` (a chain of universes), builds `UnivLib` from any
instance of con-leche's set-theory class `ConLeche.SetTheory`, and restates the model
statement under each, with the conclusion unchanged; a separate package, which depends
on Mathlib, restates it for Mathlib's `ZFSet` assuming ω strongly inaccessible
cardinals, through con-leche's bridge package. `UnivLib` and `IndLib` each give the
other; the set-theory class suffices on the same `V`, and ω inaccessible cardinals
suffice on `ZFSet`. What that does and does not give:

- every one of these statements is conditional: no hypothesis is shown to hold, here or
  in con-leche's fragment at the pinned commit;
- a written argument, not machine-checked, says that Lean 4 cannot prove that any `V`
  carries an instance of the full `UnivLib` interface (its infinite chain of universes
  together with its operations and their membership laws). It rests on two premises: that Lean 4 is
  consistent, and a consistency comparison that Carneiro's *The Type Theory of Lean*
  establishes for the Lean 3-era theory and that is assumed here for Lean 4. It gives no
  obstruction to a finite chain
  ([proved-core/README.md](../proved-core/README.md#why-the-assumption-is-not-removed)).
  Bounded classes, with instances for the bounds 3 and 4, are milestone BC1, below; models
  over them, for three named files and under the conditions they state, are milestones
  BF1 and BF2, and for a fourth, all 28 propositions of ✱9 (✱9·31 only under the definitions as printed),
  milestone BF5. For every file with neither an axiom nor a quotient constant that `proved-core verify` says yes to, it is milestone EF1 (with either, EF4);
- none of it is a result about plain ZF: the hypotheses ask for an ω-chain of
  Grothendieck universes;
- the model statement says a model exists. It does not say that an accepted
  `PM.Thm φ` yields a derivation of φ: no lemma here takes truth in such a model back to a
  derivation ([docs/approach.md](approach.md#pass-conditions-for-gate-u-lane-z-and-lane-p));
- PC2's other conditions (the trusted reader, projection rewrite and report; mutual and
  nested blocks declined; agreement with checker 0.3.2 measured, not proved) are unchanged.

The full run on the published copy of version 0.4.0 gave the same verdicts and counts on
the first subject, its altered copies and the corpus rows as the runs for PC2
([proved-core/README.md](../proved-core/README.md#what-was-measured)).

Version 0.4.1 of proved-core changes no Lean statement and no check. It builds con-leche's
proof fragment from an unchanged copy of the part it uses, at con-leche's commit `4d39834`,
kept in [proved-core/vendor/](../proved-core/vendor/con-leche-fragment-4d39834/README.md),
where through version 0.4.0 it fetched that commit when built. con-leche's maintainer, asked whether
`whitepaper/Fragment` is meant to stay usable as a library
([leanprover/con-leche#29](https://github.com/leanprover/con-leche/issues/29)), answered
that it has no stability guarantee and serves to check the whitepaper's prose, and
suggested copying it. So what proved-core is proved against is that pinned copy; con-leche's
authors do not maintain it and have not endorsed this use. The full run on the published
copy of 0.4.1 again gave the same verdicts and counts.

Milestone DC1, met by [derivation-certificates/](../derivation-certificates/README.md)
version 0.1.2: for each of the first subject's 195 theorems, a Lean theorem whose statement
is the subject theorem's own declared type, proved with no axiom and without citing any
theorem of the subject (the certificates were extracted from the subject's exported proof
terms; the Lean proofs do not depend on them). It goes through a hand-written copy of the subject's propositional derivation
system (modus ponens and the five axiom schemes ✱1·2 to ✱1·6), proved equivalent to the
subject's `PM.Thm`; a boolean checker for derivation certificates, proved sound; and 193
certificates that this checker accepts by evaluation in Lean's kernel. Of the 195, 171
state that a formula is derivable, 22 are derived rules, and 2 speak of every list of
hypotheses and are proved by induction from certified results, with no certificate. What that does and does not give:

- it is the conclusion the model statement above does not reach, for these 195 statements
  only: each of the 171 formulas has a derivation in the system as the subject defines it,
  each of the 22 rules holds in it, and so do the 2 statements about every list of
  hypotheses;
- it is not a result about this project's proof checker. Nothing in it shows that
  `checker/` or `proved-core/` is sound, and it uses neither;
- the certificates were extracted from the subject's exported proof terms by a program
  that is not trusted and not published; Lean checks them. That the Lean proofs cite no
  theorem of the subject is checked by a program run in Lean, with controls, not by a
  theorem;
- taken by inspection: that commit `6b95af9` of the Principia formalization is the subject
  and the 195 names are the theorems selected from its ✱1 to ✱5 as the first subject; the
  link between the subject's source and
  the export file the certificates were made from; and the statements of the translation
  between the two formula types.

Milestone DC2, met by
[derivation-certificates/star9/](../derivation-certificates/star9/README.md) version 0.3.0
with its fidelity package 0.1.3:

✱9, 28 of 28. Each of the 28 numbered propositions of ✱9 in the Principia Mathematica formalization (release 2.0.0, commit `757ca2d`) is re-derived in Lean from a checked derivation certificate, under reading A (the definitions ✱9·01–✱9·08 as printed, no exchange rule; `Reading.printed`). Each result is a closed Lean theorem at the formalization's own declared type, and Lean reports no axioms for any of them. The link runs one way: a certificate the checker accepts yields the formalization's theorem wherever each real variable of the certificate (a free one, in today's words) has a value. No equivalence is claimed, because over a type with no member, the formalization's ✱9·13 proves every universally quantified statement over that type, and the certificate system does not. The propositional step in ✱9·31 comes from a checked certificate for the one tautology that proof uses. Nothing is claimed about other readings or about ✱10.

What that does and does not give:

- it is not a result about this project's proof checker. Nothing in it shows that
  `checker/` or `proved-core/` is sound, and it uses neither;
- the certificates are derivations in a small first-order system that takes the primitive
  propositions ✱9 uses as rules (the formalization's opt-in comprehension and reducibility
  rules are not among them); they are not the book's printed proofs and are not claimed to
  follow them;
- the certificates and the tautology's derivation were written by programs that are not
  trusted and not published; Lean checks them. That the 28 restatements cite no theorem of
  the formalization is checked by a program run in Lean, with controls, not by a theorem;
- taken by inspection: that commit `757ca2d` of the formalization is the subject meant;
  that `Reading.printed` is reading A; Lean's kernel.

Milestone BC1, met by [bounded-chain/](../bounded-chain/README.md) version 0.1.1:
bounded versions of con-leche's three set-theory classes (`SetLib`, `UnivLib`, `IndLib`),
in which each law about the universe `univ n` at a variable index is asked only up to a
bound `N`, and instances of them in Mathlib's `ZFSet` for the bounds 3 and 4 with no
hypothesis, every field proved; Lean prints no axiom for them beyond its standard three.
Every instance of con-leche's classes gives one of the bounded classes, at every bound, on
the same data (proved). What that does and does not give:

- BC1 itself holds no soundness or model theorem. Those over the bounded classes, for three
  named files at bound 3 and under the conditions they state, are milestones BF1 (below)
  and BF2 ([above](#new-in-release-0110)); BF4 removes their condition that the proved core accepts
  the file, and BF5 has a fourth file, all 28 propositions of ✱9 (✱9·31 only under the definitions as printed), without that condition.
  EF1 has a theorem for every file with neither an axiom nor a quotient constant that `proved-core verify` says yes to (EF4 for files with either), at the reported bound, 3 or 4.
  The model statement of PC2 and PC3 still assumes an instance of con-leche's unbounded
  classes, or a hypothesis that gives one;
- that the bounded classes are strictly weaker than con-leche's is not proved: it rests on
  the written argument above, which is not machine-checked;
- the instances are built in Mathlib's `ZFSet`, inside Lean's own type theory, one Lean
  universe per stage of the chain; none of it is a result about plain ZF;
- that each bounded class keeps con-leche's fields, with a bound added only where a law
  names `univ` at a variable index, is checked by a program run in Lean, with controls,
  not by a theorem.

Milestone BF1, met by [bounded-fragment/](../bounded-fragment/README.md) version 0.1.0
with its link package 0.1.0: Lean proves, with no `sorry` and within its standard three
axioms, that if the proved core (`proved-core/`, a re-implementation of the older program's
checks, not checker 0.3.2) accepts every declaration of the first subject, then the
subject's stored constants have a model in Mathlib's `ZFSet.{3}`, using the bounded classes
of milestone BC1 at bound 3, with no assumed universe structure. Acceptance is the one
hypothesis; it is established by running the compiled proved core, outside Lean. That the
Lean term the theorem names is the reading of the subject's export file is also checked
outside Lean, by regeneration, byte comparison after rewriting the generated header
comment, and a round trip. The 382 stored constants
with no level parameter get con-leche's model clause unrestricted; the 17 level-generic
ones are modelled only at the 32 level valuations listed in the package's README (`List`,
for example, only at universe 0). It is a model, not a derivation, and it says nothing
about an unbounded chain of universes or about plain ZF. The proof edits a copy of
con-leche's proof fragment, made from the unchanged copy at con-leche's commit `4d39834`;
con-leche's authors do not maintain that copy and have not endorsed this use. What else that does and does
not give:

- it rests on Lean, Mathlib's `ZFSet` at universe level 3 (built from source) and the
  three standard axioms; "no assumed universe structure" means no instance or set-theoretic
  hypothesis is assumed, not that nothing is trusted;
- given an instance of the bounded classes at a bound `N` on some `V`, an accepted run
  whose level census at `N` passes has a model in `V` at each listed valuation of the
  right length for its constant; a separate coverage check guarantees at least one such
  valuation for every stored constant; for the first subject the instance at bound 3 is
  built in Lean and Lean evaluates both checks;
- a Lean program, with controls, not a theorem, compared the declarations of the 32 copied
  modules with con-leche's: 568 identical under its comparison rules (the copied names
  mapped), 266 equal after its allowed binder and argument erasures, and 4 separately
  allowed restatements, each pinned by a hash; code reviews made for this project (not published)
  read the statements;
- taken by inspection: that commit `6b95af9` of the Principia formalization is the subject
  meant; Lean's kernel.

The account of BF1 above describes version 0.1.0 of the link package. Since release 0.11.0 the
hypothesis is acceptance by the proved core as version 0.7.0 changed it, and since release 0.16.0 by the rebuilt one; and `BlockMatches`, a term in the conclusion,
has a new general meaning that is proved to change nothing for this subject
([above](#new-in-release-0110)). Milestone BF4 proves the same theorem without that hypothesis
([above](#new-in-release-0120)). By itself it leaves a false equation such as `0 = 1` open
([above](#what-the-older-theorems-leave-open)).

Two smaller measurements. con-leche at its commits `f619b39` and `2605918` gave the same
verdicts on the first subject and its 22 altered copies as at the pinned `4d39834`
([docs/upstream.md](upstream.md)). And Rocq, through the importer rocq-lean-import,
accepted the first subject. Of the 19 wrong copies run, it rejected 14, among them all six
picked in advance for a wrong proof or type (one of these, a false proof of `False`, was
refused by the importer's parser as made, and by Rocq's type checker once the field the
parser wanted was added); two of the 14 ended in a crash, not a type error. It accepted the
other five, made the same way as ones con-leche and nanoda rejected in earlier runs: four alter only a recursor record, which the importer does not
read, and one adds a duplicate name, which it renames. So it is a third opinion on proofs
and types only ([below](#other-checking-work), task `rocq`).

Added: two milestones beside the main work, neither of them a gate: B1, timing
the checkers on the same inputs (in progress, [above](#new-in-release-0130)), and T1, a proof about nanoda itself. Also,
the checking tasks of the Principia formalization's roadmap are tracked on this page
([below](#checking-work-for-the-principia-formalization)), with the states that roadmap
records.

Decided in outline (milestone A): the gate is that the checker never accepts a
proof of `False`. The goal stays the strongest option: everything accepted is true in a
model, and the accepted file holds exactly the Principia statements, unchanged. Which one
statement is to stand for this is not chosen yet; milestones EF1, EF4, EF5 and EF9 have theorems about what a yes of the checker means. The lanes and where trust stops: [docs/approach.md](approach.md).

## Summary

<!-- generated:progress-status:start -->
| What | Count | Breakdown | Detail |
|---|---|---|---|
| Milestones | 51 | 42 done, 5 in progress, 4 not started | [docs/progress.md](progress.md#milestones) |
| Checks of upstream's claims (step results across 3 checkers) | 12 | 11 pass, 1 differs | [docs/verification.md](verification.md) |
| Related projects followed | 25 | 1 build on, 16 compare against, 8 background | [docs/upstream.md](upstream.md) |
| Lean Kernel Arena checkers | 42 | 10 marked as verified, 32 not | [docs/upstream.md](upstream.md#the-lean-kernel-arena) |
| Checking tasks of the Principia formalization tracked here (states as its roadmap records them at `e17bcd9`) | 23 | 2 done, 21 not started | [docs/progress.md](progress.md#checking-work-for-the-principia-formalization) |

<sub>Generated from `data/milestones.json`, `data/verification.json`, `data/upstream.json`, `data/checking-taken-in.json` by `scripts/render.py`.</sub>
<!-- generated:progress-status:end -->

## Milestones

<!-- generated:progress-milestones:start -->
Milestones, in the order they were set. A date in First met is when the pass condition was first met; Started is when an open milestone was marked started. A pass condition marked as not worded yet is written down before the milestone is marked started; code for it may come earlier.

|  | Milestone | Pass condition | State | First met | Started | Evidence | Notes |
|---|---|---|---|---|---|---|---|
| N1 | The subject fixed | What the Principia Mathematica derivations rely on is measured: axioms used, the highest universe level, quotients | done | 2026-10-15 | - | measured | Measured 2026-10-15: the derivations use no axioms, so the target is ZF rather than ZFC; they reach at most universe level 2; they use no quotients. |
| N2 | Kernel features measured, first pass | Each optional kernel feature that can be switched off is switched off in an instrumented checker, and what then fails is recorded; those that cannot be measured this way are named | done | 2026-10-15 | - | measured | Measured 2026-10-15 with an instrumented nanoda: eta for functions (17 declarations); K-like reduction (only through eq_of_heq); proof irrelevance (only through String); structure eta or unit (2 test theorems). Not measured: with Nat literal arithmetic off (it fires in 269 declarations) the run exhausted its stack or memory, so which declarations need it is not known; string literals (200 declarations) could not be switched off, since the export contains them. The pass condition was reworded on 2026-12-21; as first worded it was not met for these two features. |
| M1 | Metamath harness: six verifiers on set.mm | Every verifier in set.mm's own CI accepts set.mm at a pinned commit and rejects a planted bad proof | done | 2026-10-15 | - | measured | All six accepted set.mm at 405ce88 and rejected the planted bad proof. |
| M2 | Axiom audit of the set.mm theorems citing Principia | Every set.mm theorem that cites Principia has its full axiom list read, by two programs that agree | done | 2026-10-15 | - | measured | The 346 theorems use only logic and ZF: no axiom of infinity, no choice. Two programs agree. |
| C1 | con-leche accepts the Principia build | con-leche, the verified Lean checker, accepts every declaration of the Principia Lean build | done | 2026-10-15 | - | measured | All 167,603 declarations accepted, measured 2026-10-15 at the formalization's commit 8dbf6e2 (whose export is byte-identical to that of the subject pin 6b95af9) by that formalization's own release check (its docs/VERIFICATION.md); separate from this project's own run on a later export, that of release 3.0.0, on 2026-12-21 (milestone E2). |
| E1 | Upstream survey re-measured | Each related project's last commit and licence read again; the stated claims of con-leche, con-ron, con-agua, metalean and Lean4Lean read again from their own text; the Lean Kernel Arena's checker list counted | done | 2026-11-28 | - | measured | 36 arena checker files, against 26 in October. lean4lean-model, MetaRocq, CakeML and Metamath Zero were read as metadata only: last commit and licence. Metamath Zero's licence was read again on 2026-11-29. Read only: nothing built or run. docs/upstream.md. |
| E2 | Upstream claims verified by build and axiom print | con-leche, con-ron and con-agua each built at a recorded commit, the axioms of each main theorem printed, and each run on the Principia export and on a known-bad input | done | 2026-12-21 | 2026-11-28 | measured | con-leche at 4d39834, con-ron at 62cd8ab and con-agua at 472e4a8 were built on 2026-11-29. On 2026-12-21 the axioms of all their main theorems were printed: only Lean's three standard ones for con-leche and con-agua; for con-ron a fourth as well, which its OVERVIEW at that commit documents, so that step is marked differs (upstream removed it on 2026-12-02; that version was not built here). The same day each accepted the export of the Principia formalization at release 3.0.0 (commit 11fd166; 168,558 declaration records) and rejected both a known-bad fixture and a copy of the export with one proof replaced by another theorem's. These runs do not discharge the hypotheses the theorems take. Results: docs/verification.md. |
| A | The soundness contract chosen | One statement chosen for what the checker's acceptance must prove | in progress | - | 2026-12-21 | not measured | Decided by this project on 2026-11-28: the gate is that the checker never accepts a proof of False. The goal stays the strongest option: everything accepted is true in a model, and the accepted file holds exactly the Principia statements, unchanged. Since release 0.28.0 the checker meant here is the proved core, in proved-core/; until then it was the older program in checker/, and this project has no such proof of that one. Which one statement is to stand for the gate and the goal is not chosen yet. A related statement about the proved core, for three files and within a stated bound, is milestone BF3; milestone BF4 proves the same conclusion for those files directly, with no assumption about any program, and BF5 for a fourth file, all 28 propositions of ✱9 (✱9·31 only under the definitions as printed); neither says anything about what a program accepts. Until 2026-12-21 this record showed milestone A as not started. Milestone EF1 is about every file with neither an axiom nor a quotient constant that the proved core's command `proved-core verify` says yes to by con-leche's rules (docs/progress.md, "One theorem for every file"). It is about that program's Lean function, not about the older program in checker/. For the file of milestone EF3 a program compared every declaration record with the formalization's own export and found it unchanged; that is measured, not proved, and it is about the file, not about a program. |
| N3 | The slicer | A tool cuts a self-contained export for a chosen set of theorems, by following what each declaration names, and independent checkers accept the result | done | 2026-11-29 | - | measured | Measured 2026-11-29 on the formalization's ✱1 to ✱5 at its commit 6b95af9, four slices, cut from two lists of theorems drawn up by this project: 218 theorems of that part (843 declarations, and 597 with String swapped for Nat), and the 195 of them whose slice does not reach the hypothesis rule (726 and 399). Each was accepted by con-leche and by nanoda (0da9f98). Swapping back reproduces the unswapped slice byte for byte. |
| S1 | Lane S: a first statement matches | Worded after the comparison was made. For one named proposition of the Principia formalization at its commit 6b95af9, PM.t4_21 (✱4·21), the translation described in docs/approach.md gives, up to renaming letters, the statement of a named theorem of set.mm at a pinned commit, with no hypotheses and no condition that letters be distinct; every verifier in set.mm's own CI accepts that set.mm and rejects a planted bad proof; and two programs that agree list the axioms the theorem uses, with no axiom of set theory among them | done | 2026-12-22 | - | measured | ✱4·21 says that p ≡ q is equivalent to q ≡ p. The set.mm theorem is bicom, at 405ce88; it uses set.mm's rule of inference and its three axioms of propositional logic, by metamath-knife and metamath.exe. The verifiers are those of milestone M1. **The comparison of the two texts is this project's own, made on 2026-12-22 by two programs that are not published, and nobody has repeated it independently.** One program reads the statement from the Lean export, the other from the Metamath database pm.mm. It is a match of formulas, not of theorems: PM.t4_21 says that the formula has a derivation in Principia's system, bicom asserts the formula for any two formulas of set theory, and neither gives the other without a further argument. Nothing here is about a proof checker or its soundness. set.mm proves the statement in its own way, so this does not check Principia's proof. |
| K.1 | Checker coverage, within stated limits: Π types and β-reduction | Worded after the results were seen. Coverage rests on named files, not on a theorem: none says that the checker accepts every right file of this kind. (a) Each yes of `proved-core verify` rests on the theorems of milestone EF11, in which Π types, functions, application and β follow con-leche's published rules. (b) In a run that prints each file's name, `verify` says yes to `003_arrowType`, `004_dependentType`, `006_betaReduction`, `007_betaReduction2` and `beta-right`. (c) It says yes to none of `009_forallSortBad`, `beta-wrong`, whose proof would fit its false statement if the β step gave the wrong term, and `app-arg-type`, a copy of the first subject with an argument of the wrong type. (d) The limits: a term or a derivation deeper than the checker's bound is declined, and so is what runs out of the work budget. Some right files of the arena that test speed get no yes, two of them, `beta-ladder` and `app-lam`, for their depth. | done | 2027-01-02 | - | measured | By proved-core 0.19.0. Files whose names begin with a number, and beta-ladder and app-lam, are con-leche's copies of the Lean Kernel Arena's tests. `bash run.sh ARENA-DIR` in verify-tests/ prints the answer to each; beta-right and beta-wrong are in that directory and differ in one variable, and Lean's own kernel accepts the first and refuses the second. app-arg-type is one of the altered copies that the older program's command `mutate` writes. beta-ladder and app-lam are in the arena's folder perf/; in each one declaration is declined for its depth, and with ten times the usual work budget too. Three more steps of the kernel stand in no title of K.1 to K.6, and con-leche's rules have them: η for functions, and the unfolding of definitions (δ) and of let (ζ). |
| K.2 | Checker coverage, within stated limits: proof irrelevance | Worded after the results were seen. Coverage rests on named files, not on a theorem: none says that the checker accepts every right file of this kind. (a) Each yes of `proved-core verify` rests on the theorems of milestone EF11, in which two proofs of one proposition are equal by con-leche's published rule. (b) In a run that prints each file's name, `verify` says yes to `102_proofIrrelevance` and `104_proofIrrelevanceWhnf`. (c) It says yes to neither `103_proofIrrelevanceBad` nor `098_ruleKbad`. (d) The limits: a comparison that comes down to whether two terms are proofs can be declined where that depends on a universe parameter; and the limits on depth and work are those of K.1. | done | 2027-01-02 | - | measured | By proved-core 0.19.0. Files whose names begin with a number are con-leche's copies of the Lean Kernel Arena's tests. `bash run.sh ARENA-DIR` in verify-tests/ prints the answer to each. 098_ruleKbad is declined, not rejected. The arena's right file proof-irrel gets no yes, since it has an axiom of its own. |
| K.3 | Checker coverage: structures | Worded after the results were seen. Coverage rests on named files, not on a theorem: none says that the checker accepts every right file of this kind. (a) In the model of an accepted file (milestones EF5 and EF9), at the level values that it covers, a projection in a statement, a proof, a value, or the type of an inductive type or of a constructor has the value of the field, or it is a proof. (b) Structure eta, and that all values of a type like Unit are equal, is a rule that is proved sound and is used wherever Lean's kernel uses it. (c) In a run that prints each file's name, `verify` says yes to `082_Prod.snd`, `096_projRed`, `105_unitEta1`, `106_unitEta2` and `109_structEta`, and to none of `085_projOutOfRange`, `108_indexedUnitEta` and `110_indexedStructEta`. | in progress | - | 2027-01-02 | not measured | (a) and (c) hold with proved-core 0.19.0; the yes to 105, 106 and 109 is the one with structure eta. Of (b) the rule is proved sound (EF9), but it is narrower than Lean's: it is not used in the check of an inductive type, nor for a structure that is a proposition at some level values only and has a field that is data, nor for one with more than 256 fields. Structure eta is this project's addition to con-leche's rules. Some projections cannot be written out for the check, and such a file is declined. In the other direction `verify` accepts two files with projections that Lean's kernel refuses, rs-rec-is-proj and stmt-needs-rec-is-proj in verify-tests/. |
| K.4 | Checker coverage: inductive families | Worded after the results were seen. Coverage rests on named files, not on a theorem: none says that the checker accepts every right file of this kind. (a) For each inductive type of an accepted file the block that is generated from its records is stored, and has a model at the level values that the yes covers; the fields that the check compares agree with the records, once certain annotations are taken off binders of the generated recursor. (b) In a run that prints each file's name, `verify` says yes to named files with an indexed family, a recursive type, a recursive field that is a function, K-like reduction, several types declared together, and a nested type. (c) It says yes to none of `052_indNeg` (a field that is not positive), `049_inductWrongCtorResParams` (a wrong constructor), `071_BogusRecursor` (a wrong recursor) and `rec-rule` (a wrong rule of a recursor). | in progress | - | 2027-01-02 | not measured | **Types declared together (mutual) and nested types are declined, and support for them is not planned for now.** So (b) is not met. The rest is, with proved-core 0.19.0: (a) by the theorems of milestone EF11; of (b) `067_eqRec` has an indexed family, `078_nRecReduction` a recursive type, `121_rtreeRecReduction` a recursive field that is a function, and `097_ruleK` is the arena's file for K-like reduction, with a type whose recursor is marked K; each gets a yes. (c) holds, but the no to 049, 052 and 071 is for the counts that the recursor in the file declares, so these three do not test whether the other fault would be found. In an earlier run of the same version three altered copies of the first subject were refused for faults of these kinds: non-positive for a field that is not positive, ctor-result for a constructor whose result is not the type, and rec-type for a wrong type of the recursor. Files whose names begin with a number are con-leche's copies of the Lean Kernel Arena's tests. rec-rule is one of the altered copies of the first subject that the older program's command `mutate` writes. Also declined is a type that has the right form only after computation. Not every field of the records is compared (numIndices and isRec of the type's record are not). |
| K.5 | Checker coverage, within stated limits: universe levels | Worded after the results were seen. Coverage rests on named files, not on a theorem: none says that the checker accepts every right file of this kind. (a) Lean proves: where the checker takes one level to be at most another, or equal to it, this holds at all values of the parameters. (b) `verify` says yes to named files with the successor, max, imax, level parameters, and a constant used at a given level: `sort-0`, `sort-1`, `sort-2`, `generic-0`, `022_levelMaxComm`, `021_imax2`, `levels-max-same`, `levels-max-imax`. (c) It says yes to none of `050_inductWrongCtorResLevel` and `level`, each with a wrong level, `decl-level-name-unknown`, with a level parameter that is not declared, and `decl-level-name-twice`, with one declared twice. (d) The limits: a file that reaches a sort at or above 4 gets no yes; the model of an accepted file covers some level values, not all; a comparison of two levels that splits on more than 16 parameters is declined; and so is a file where the search for the level values that it covers does not finish. | done | 2027-01-02 | - | measured | By proved-core 0.19.0. (a) is `ProvedCore.Level.le_sound` and `eq_sound`, and `LevelFacts.leD_sound` and `eqD_sound` for the comparison with the limit of 16. In (d), levels are counted as sorts: Sort 4 and above. The no to 050 is for the counts that the recursor in the file declares, so it does not test whether the wrong level would be found; the other three do test what (c) says of them (level in an earlier run of the same version). The files are those of the tests levels, kernel, leanchecker and arena in verify-tests/; level is one of the altered copies of the first subject that the older program's command `mutate` writes. Lean's kernel refuses levels-max-imax, whose two levels are equal at all values, and it gets a yes here (docs/what-a-yes-rests-on.md). |
| K.6 | Checker coverage, within stated limits: literals | Worded after the results were seen. Coverage rests on named files, not on a theorem: none says that the checker accepts every right file of this kind. (a) Lean proves: in the model of an accepted file (milestones EF5 and EF9) each number and each string in the file has the value of that number or string, and the constants that it is built from are Lean's own. (b) `verify` says yes to `B0-seven-is-a-Nat` and `F-a-string`, and to a file with 2 + 2 = 4. (c) It says yes to none of `A0-zero-is-one-honest-Nat`, `A-zero-is-one`, `B-seven-is-a-Foo`, `C-a-is-b`, `D-a-is-a-Foo` and `E-zero-is-Prop`, nor to a file with 2 + 2 = 5. (d) The limits: the constants have to be those of Lean 4.34.1's or 4.36.0's library; a number has at most 10,000 digits and a string at most 10,000 characters; and where a proof computes with a long number or string the limit on depth comes much sooner: a theorem n + 1 = m with numbers of 1,100 digits gets a yes, and the same with 4,000 digits is declined for its depth. | done | 2027-01-02 | - | measured | By proved-core 0.19.0. (a) is the part `FileLiterals` of `verifyBytes_means` and `verifyBytes_means_eta`. The named files are those of the test literals in verify-tests/. The files for 2 + 2, and those with long numbers, were made by this project and are not published; with ten times the usual work budget the theorem with 4,000 digits is declined all the same. That arithmetic by name, as Lean's kernel does it, agrees with the file's definitions is another matter: milestone EF8. |
| U | Gate U: the first subject's types and universes in stages of the cumulative hierarchy (ZF-style axioms stated in Lean) | Worded before the work; the list of types in docs/approach.md was corrected the day the work began (List at level 0 added). For the first subject, one of: (1) a written set interface whose every law is a theorem of ZF (stages of the cumulative hierarchy in place of universes; no inaccessible cardinal; no choice), with a proof checked by Lean, with no sorry and no axiom beyond Lean's standard three, that each type the subject reaches has a value in it; or (2) a located failure: one named declaration of the subject and one named rule, with a written, reviewed argument that no such interface can give that declaration's type a value. An instance of con-leche's own interface does not count. docs/approach.md. | done | 2026-12-22 | 2026-12-21 | measured, except that every law is a theorem of ZF: that is an argument on paper | Branch (1), met by zf-stages 0.1.0 with its packages subject/ and link/. The result's label is "ZF-style axioms stated in Lean". It is not a result in plain ZF, and it is about this one file only. **The clause "every law is a theorem of ZF" rests on paper:** docs/zf-laws.md argues it for each of the 28 laws; this project's own reviews read it, and no proof checker has checked it. The rest is checked by Lean: in every structure satisfying the interface, each of the file's 399 constants lies in the set its declared type denotes, at every level value; so does every definition's value and each of the 195 proofs; and every sort is a member of the next. "Each type the subject reaches" is meant as docs/approach.md lists it: the sorts at levels 0 to 3, the six inductive types, and List eliminated at levels 0, 1 and 2. Two limits inside definitions and proofs: the types written on the file's 172 lets are outside that list and not covered, and of a type passed as an argument it is only said that it has a value. One such structure is built in Mathlib's ZFSet, which shows that the laws hold together, given Lean and Mathlib, not that ZF proves them. The proof from the laws uses Lean's own logic, which is stronger than ZF. It needs a shape of this file (zf-stages/README.md) that Lean checks: above all, a function type passed on as a value does not depend on its variable. A model, not a derivation. Nothing about the older program in checker/. zf-stages/README.md. This milestone's title was reworded when it was met: it said "built from plain ZF", which is more than was shown. Its pass condition was not changed when it was met. |
| Z | Lane Z: soundness against plain ZF | Proposed wording, not final. First stage: a Lean development with no sorry and no axiom declaration, its printed axioms limited to Lean's standard three, proves that, for the first subject (for this file only, not every file the checker accepts), in any structure satisfying the gate-U interface, if the proved core (the checking function of `proved-core check`) accepts all declarations of the file, they have a model, so the file does not prove False; the result is labelled 'ZF-style axioms stated in Lean', not 'plain ZF'. Goal: the same with every accepted theorem true in the model (which does not by itself give a derivation of the Principia formula: that step is unproved), the accepted file shown to hold the pinned Principia statements unchanged, and the interface's laws proved in set.mm. If gate U ends in a located failure, lane Z closes as not possible for this subject as stated. docs/approach.md. | not started | - | - | not measured | - |
| S2 | Lane S: matching Principia's statements of ✱1 to ✱5 with assertions of set.mm | Worded after most of the comparison was made, and made more exact later. A table covers every Principia proposition of ✱1 to ✱5 on the formalization's pinned list of 218 theorems, with the rule ✱1·1, the primitive propositions ✱1·2 to ✱1·6 and the definitions ✱1·01, ✱3·01 and ✱4·01; each row names an assertion of set.mm (a theorem, an axiom or, for ✱1·1, its rule) at one pinned commit whose text is the translated statement up to renaming letters, or that is joined to it by a named chain of set.mm theorems, and no row is a mismatch or left open; two programs that share no code agree on every row; every verifier in set.mm's own CI accepts that set.mm and rejects a planted bad proof; and each named assertion is set.mm's rule or one of its axioms of propositional logic, or is a theorem that by two programs that agree uses only these | in progress | - | 2026-12-22 | not measured | In this project's own comparison of 2026-12-22, which is not published and which nobody has repeated independently, all 193 theorems of ✱2 to ✱5 on the list (188 numbered propositions; five are there under two names) have an assertion of set.mm at 405ce88 with exactly the translated text, and so have the nine entries of ✱1 and the definitions. Three of the 188 are set.mm's own axioms ax-1, ax-2 and ax-3, and ✱1·1 is its rule; the others are theorems there. **Two clauses are open.** The two programs that compared the texts take the statements from different files and agree wherever both read one, but their readers of set.mm are alike and by the same author, so they do not count as sharing no code; and 22 of the 193, and the nine, were read by only one of them. For ✱4·01 (dfbi2) the axioms were listed by one program only; for every other theorem named, two programs list the same. Until 2026-12-22 the title said "certified in set.mm". A match is of formulas, with set.mm's own theorems, axioms and rule of inference: nothing here checks Principia's proofs or says anything about a proof checker. |
| P1 | Lane P: boundary experiment at ✱13·101 | Not worded yet | not started | - | - | not measured | - |
| B1 | Speed: the checkers timed on the same inputs | Worded after the results were seen. A published script times five programs, each at a written commit or version: this project's checker, its proved core, con-leche in its verified mode, nanoda, and official Lean's replay of an export file. It asks each for one thread and runs it on four files named by checksum: the first subject, the first subject with String kept, the ✱9 file, and the full Principia export. All five must accept the first three files, and at least one proved checker must accept the fourth. Each program that accepts a file is run on it at least five times after a warm-up, in shuffled order, with a fixed yardstick job among the runs. The yardstick's median processor time must be within 10% of its lowest; otherwise the run does not count. The published table gives the median and the range of processor time and wall time, the peak memory, the start-up time on a one-definition file, and the machine's load, with every option used and the raw log. A program that declines or rejects a file gets no time, and the table says so. Beside each program the table says what it checks and what is proved about it. No speed has to be reached. | in progress | - | 2026-12-22 | measured | The five programs were timed on 2026-12-22, on a shared, busy machine: docs/speed.md. In the pass condition 'this project's checker' is the older program, checker 0.6.0. The pass condition was worded after that run, so meeting it would show less than it sounds. One clause is not met: that the script asks each program for one thread. con-leche and nanoda were asked by option; the other three have no such option, and by their source they check one declaration after another. Not a clause, but missing too: the script is published (speed-test/), and of its files the ✱9 file is not. The tool that cut it is published since release 0.16.0 (principia-file/), its list of theorems is not. So nobody outside this project can repeat the runs on it. The first subject and the version with String kept are published with milestone FT2 (finite-tower-acceptance/files/). The one-definition file is public, in con-leche's repository (speed-test/README.md). This project's two programs decline the full Principia export. The proved core timed is version 0.7.0; the rebuilt one of release 0.16.0 was not run with this script, and docs/speed.md has other measurements of it. Beside the main work, not a gate. The aim is a checker that is both proved and fast. |
| T1 | Long tail: a proof about nanoda itself | Not worded yet | not started | - | - | not measured | nanoda is the Rust checker used here as an independent referee; we know of no proof about nanoda itself. A goal for later, never a gate. |
| PC1 | A re-implementation of checker 0.2.0's definition and theorem checks, proved against con-leche's fragment | A Lean development with no sorry and no axiom declaration re-implements checker 0.2.0's definition and theorem checks so that every definition and theorem it accepts is proved to satisfy con-leche's DefOk or ThmOk against the declarations before it, at every level oracle; and on the first subject and its altered copies it gives the same verdicts as the checker 0.2.0 core it re-implements | done | 2026-11-29 | - | measured | Met 2026-11-29 by proved-core 0.2.0, a re-implementation of checker 0.2.0's definition and theorem checks (not of checker 0.3.2), proved against con-leche's fragment. Inductive-block members and declined declarations are unchecked assumptions. On the first subject: exit 2; 367 of 372 definitions and theorems accepted, 192 of 195 theorems. Its agreement with checker 0.2.0's core was measured, not proved: on the subject all 399 per-declaration lines are identical, reasons included; on 11 altered and control files the output and exit code are identical. The model statement needs an instance of con-leche's IndLib that neither its fragment at 4d39834 nor proved-core supplies. The reader, the report and Lean's compiled code are trusted. proved-core 0.2.0 was published in tracker release 0.5.0 and replaced in release 0.6.0 by version 0.3.3; its README, with these figures, is in this repository's history. |
| PC2 | A re-implementation of checker 0.3.2's checks, inductive blocks and ι included, proved against con-leche's fragment | A Lean development with no sorry and no axiom declaration re-implements checker 0.3.2's definition, theorem and inductive-block checks and its ι-reduction so that every definition, theorem and inductive block it accepts is proved to satisfy con-leche's DefOk, ThmOk or IndOk against the declarations before it, at every level oracle (for a block: the specification read off its records satisfies IndOk, and the records are proved to agree with the block generated from it on the fields proved-core/README.md names, not on every field); it accepts all 399 declarations of the first subject; and on the first subject, the 22 altered copies of it that checker 0.3.2's test tool generates and the rows of con-leche's test corpus that checker 0.3.2's own test script runs, it accepts no file and no declaration that checker 0.3.2 does not | done | 2026-11-30 | - | measured | Met 2026-11-30 by proved-core 0.3.3, a re-implementation of checker 0.3.2's checks, proved against con-leche's fragment. It is separate code: this project has no soundness proof of checker 0.3.2 itself. Conditions: the model statement needs an instance of con-leche's IndLib that neither its fragment at 4d39834 nor proved-core supplies, so it says nothing yet about any particular set theory; the reader, the projection rewrite, the report and Lean's compiled code are trusted, outside every theorem; mutual and nested inductive blocks are declined, not covered. On the first subject: exit 0, 399 of 399 accepted (195 theorems, 177 definitions, 27 members of six inductive blocks). Its agreement with checker 0.3.2 was measured, not proved: identical output on the subject (401 lines), on the subject at 7 small work budgets and on 22 altered copies; on 329 corpus rows, 320 identical, 1 identical once an escape of a line break in a name is undone, 8 where proved-core rejects and checker 0.3.2 declines; on none of these files does it accept a file or a declaration that checker 0.3.2 does not. Run again on 2026-12-02 on the published copy, with the same results. Milestone PC3 later replaced the model statement's assumption by others (an instance of UnivLib, which it and IndLib each give; an instance of con-leche's set-theory class, or ω inaccessible cardinals on Mathlib's ZFSet, which suffice), without removing it. proved-core/README.md. |
| P | Lane P: soundness against the ramified theory of Principia Mathematica | Proposed wording, not final. With reducibility: (1) Principia's primitive propositions through ✱12, and identity (✱13), exist as a formal system that six Metamath verifiers accept, with ✱12·1 and ✱12·11 separately named, the quantifier base and the reading of orders named, and the axiom of infinity carried as a named hypothesis or a separately labelled added axiom, not among Principia's own; (2) a machine-checked proof, from that system's primitive propositions and the listed hypotheses only, through a written encoding, that the first subject's accepted declarations have a model: first that the file does not prove False, then that every accepted theorem is true in the model; (3) an audit read from the proof by a program, printed as three lists: primitive propositions used, added hypotheses used, definitions used. Without reducibility: the same with ✱12·1 and ✱12·11 absent from the audit, or a located failure, labelled with the reading of orders it is for. docs/approach.md. | not started | - | - | not measured | Set 2026-12-02 as the end goal of lane P, of equal standing with lane Z; P1 is a step toward it. Whether Principia's theory is strong enough to hold the model is not known: the first result may be a located failure for the full subject, or a pass for a smaller one. P2, an interpretation of 364 declarations, is a first step: that it is a model in the sense of (2), one that keeps what Lean's rules derive, is not proved, and the system keeps one distinction of the book's orders only. docs/approach.md says what it meets of (1) to (3). |
| PC3 | The model statement's assumption reduced to con-leche's set-theory class | A Lean development with no sorry and no axiom declaration, its printed axioms within Lean's standard three, builds con-leche's IndLib from any instance of its UnivLib, builds UnivLib from any instance of con-leche's ConLeche.SetTheory class, and restates the model theorem of milestone PC2 under each of those two hypotheses with its conclusion unchanged; and the run of milestone PC2 on the first subject, its altered copies and the corpus rows gives the same verdicts as before | done | 2026-12-02 | - | measured | Met 2026-12-02 by proved-core 0.4.0. A reduction, not a removal: the model theorem's assumption (an instance of con-leche's IndLib) is replaced by an instance of UnivLib (UnivLib and IndLib each give the other) or by a hypothesis that suffices for it, and no hypothesis is shown to hold. New in ProvedCore/IndModel/: indLibOfUnivLib (IndLib from any UnivLib, a chain of universes), univLibOfSetTheory (UnivLib from con-leche's ConLeche.SetTheory class), run_model_of_univLib and run_model_of_setTheory. In a separate package that depends on Mathlib (built from source in our run): run_model_of_omegaInaccessibles, a model in Mathlib's ZFSet assuming ω strongly inaccessible cardinals, through con-leche's bridge package. A written argument, not machine-checked and resting on two named premises, says Lean 4 cannot prove that any V carries an instance of the full UnivLib interface (its infinite chain of universes with its operations and their membership laws); it gives no obstruction to a finite chain. None of this is a result about plain ZF. The conditions of PC2 on the reader, the projection rewrite, the report, mutual and nested blocks and the measured agreement with checker 0.3.2 are unchanged. Also not proved: that truth of an accepted `PM.Thm φ` in such a model gives a derivation of φ (docs/approach.md). Milestone PC4 changed what the proved core accepts and what BlockMatches, a term of these statements, means. proved-core/README.md. Milestone EF1 has a model with none of these assumptions, for every file with neither an axiom nor a quotient constant that the proved core's command `verify` says yes to by con-leche's rules; it covers the constants only below a universe bound of 3 or 4. |
| DC1 | The first subject's 195 theorem statements proved with no axiom: 193 from checked derivation certificates, 2 by induction from those | A Lean development with no sorry and no axiom declaration holds (a) a hand-written copy of the subject's propositional derivation system, proved equivalent to the subject's own `PM.Thm` through a translation of formulas proved to be a bijection; (b) a boolean checker for derivation certificates, proved sound: for every entry of a library it accepts, whatever formulas are put for the letters, if the premises are derivable in that system, so is the conclusion; (c) a library of certificates that the checker accepts by evaluation in Lean's kernel; and (d) for each of the 195 theorems of the first subject, a theorem whose statement is the subject theorem's own declared type, proved from (a) to (c), citing no theorem of the subject; and Lean prints no axiom for any of them | done | 2026-12-02 | - | measured | Met 2026-12-02 by derivation-certificates 0.1.2. Not a result about this project's proof checker: nothing here shows that checker/ or proved-core/ is sound. Through release 0.28.0 part (b) said that every accepted entry is derivable from its premises; that is more than the theorem `check_sound` says, and parts (c) and (d) do not need it. It reaches the 195 conclusions by another road, with no model of Lean's type theory: what is trusted is Lean's kernel on these files. Of the 195, 171 state that a formula is derivable, 22 are derived rules (the conclusion is derivable when the premises are), and 2 speak of every list of hypotheses and are proved by induction from certified results, with no certificate. The 193 certificates were extracted from the subject's exported proof terms by a program that is not trusted and not published; Lean checks them (`check lib = true` by kernel evaluation) and checks each written-out statement against the subject's declared type. That the Lean proofs cite no theorem of the subject is checked by a program run in Lean, with controls, not by a theorem. Taken by inspection: that commit 6b95af9 of the Principia formalization is the subject and the 195 names are the theorems selected from its ✱1 to ✱5 as the first subject; the link between the subject's source and the export file the certificates were made from; the statements of the translation. derivation-certificates/README.md. |
| DC2 | ✱9, 28 of 28: each numbered proposition of ✱9 re-derived under reading A from a checked derivation certificate, one direction | A Lean development with no sorry and no axiom declaration holds (a) a first-order system whose rules are the primitive propositions ✱9 uses (✱1·2 to ✱1·6, ✱9·1, ✱9·11, ✱9·12, ✱9·13) as the Principia formalization's system `Thm9` states them under reading A (the definitions ✱9·01 to ✱9·08 as printed, no exchange rule), without its opt-in comprehension and reducibility rules; (b) a boolean checker for certificates in that copy, proved sound; (c) a library of 28 certificates that the checker accepts by evaluation in Lean's kernel; (d) a proof that a derivation in the copy yields the formalization's theorem under `Reading.printed` wherever each of its real variables has a value; and (e) for each of the 28 numbered propositions of ✱9 at the formalization's commit 757ca2d, a theorem whose statement is that proposition's declared type at `Reading.printed`, proved from (a) to (d), citing no theorem of the formalization; and Lean prints no axiom for any of them | done | 2026-12-02 | - | measured | Met 2026-12-02; the version published is star9-certificates 0.3.0, with its fidelity package 0.1.3. ✱9, 28 of 28. Each of the 28 numbered propositions of ✱9 in the Principia Mathematica formalization (release 2.0.0, commit `757ca2d`) is re-derived in Lean from a checked derivation certificate, under reading A (the definitions ✱9·01–✱9·08 as printed, no exchange rule; `Reading.printed`). Each result is a closed Lean theorem at the formalization's own declared type, and Lean reports no axioms for any of them. The link runs one way: a certificate the checker accepts yields the formalization's theorem wherever each real variable of the certificate (a free one, in today's words) has a value. No equivalence is claimed, because over a type with no member, the formalization's ✱9·13 proves every universally quantified statement over that type, and the certificate system does not. The propositional step in ✱9·31 comes from a checked certificate for the one tautology that proof uses. Nothing is claimed about other readings or about ✱10. Through release 0.28.0 part (d), and this note, left out that the real variables need a value; the theorem `link` asks it, and the 28 theorems of (e) are as they were. Not a result about this project's proof checker: nothing here shows that checker/ or proved-core/ is sound, and it uses neither. The certificates are derivations in the copy's rules, not the book's printed proofs. That the restatements cite no theorem of the formalization is checked by a program run in Lean, with controls, not by a theorem. Taken by inspection: that commit 757ca2d is the subject meant; that `Reading.printed` is reading A; Lean's kernel. derivation-certificates/star9/README.md. |
| BC1 | Bounded versions of con-leche's three classes and hypothesis-free instances for bounds 3 and 4 | A Lean development with no sorry and no axiom declaration, its printed axioms within Lean's standard three, states versions of con-leche's SetLib, UnivLib and IndLib in which each law about `univ n` at a variable index is asked only for n up to a bound N, every other field as con-leche's fragment states it; proves that every instance of con-leche's classes gives an instance of the bounded ones, at every N, on the same data; and builds instances of the bounded classes for N = 3 and N = 4 in Mathlib's ZFSet with no hypothesis | done | 2026-12-02 | - | measured | Met 2026-12-02 by bounded-chain 0.1.1. BC1 itself holds no soundness or model theorem; a model theorem over the bounded classes, for the first subject at bound 3 and under the conditions it states, is milestone BF1. The model statement of PC2 and PC3 still assumes an instance of con-leche's unbounded classes, or a hypothesis that gives one. Twelve of the 54 fields are bounded; a check run by Lean (a program, not a theorem) compares every field with con-leche's. The instances are in Mathlib's ZFSet, one Lean universe per stage of the chain (at u = 0, ZFSet.{3} and ZFSet.{4}); none of this is a result about plain ZF. That the bounded classes are strictly weaker than con-leche's is not proved here: it rests on the written argument recorded under PC3, which is not machine-checked. bounded-chain/README.md. |
| BF1 | The first subject has a model in ZFSet.{3} at bounded level valuations, given its acceptance by the compiled proved core | A Lean development with no sorry and no axiom declaration, its printed axioms within Lean's standard three, proves: if the proved core of milestone PC2 accepts every declaration of the first subject, then the subject's stored constants have a model in Mathlib's ZFSet.{3}, built on the bounded classes of milestone BC1 at bound 3 with no further hypothesis, in which each constant's model clause is asked at the level valuations of a listed set that gives every constant at least one valuation and gives each constant with no level parameter con-leche's unrestricted clause; and, for any instance of the bounded classes at a bound N, a model of any run the proved core accepts at the valuations of a list on which a level census at N passes (which alone can be vacuous), with every stored constant admitted at least once when a coverage check also passes | done | 2026-12-03 | - | measured | Met 2026-12-03 by bounded-fragment 0.1.0, with its link package 0.1.0. The hypothesis is acceptance by the proved core (proved-core/, a re-implementation of the older program's checks, not checker 0.3.2); it is established by running the compiled proved core, outside Lean. That the Lean term the theorem names is the reading of the subject's export file is also checked outside Lean, by regeneration, byte comparison after rewriting the generated header comment, and a round trip. The 382 stored constants with no level parameter get con-leche's model clause unrestricted; the 17 with level parameters are modelled only at 32 listed entries, each a constant with its level values (List, for example, only at universe 0). A model, not a derivation; nothing about an unbounded chain of universes or about plain ZF; it rests on Lean, Mathlib's ZFSet at universe level 3 and the three standard axioms. The proof edits a copy of con-leche's proof fragment made from the unchanged copy at commit 4d39834; con-leche's authors do not maintain that copy and have not endorsed this use. A Lean program, not a theorem, compared the declarations of the 32 copied modules with con-leche's: 568 identical under its comparison rules (the copied names mapped), 266 equal after its allowed binder and argument erasures, and 4 separately allowed restatements, each pinned by a hash. Since release 0.11.0 the theorem's hypothesis is acceptance by the proved core as version 0.7.0 changed it, and since release 0.16.0 by the rebuilt one, each of which accepts more than the version this milestone was met with, and BlockMatches in its conclusion has a new general meaning; for this subject it is proved to mean what it meant (firstSubject_blocks_exact). bounded-fragment/README.md. Milestone BF4 proves the theorem about the first subject without the acceptance hypothesis. Added in release 0.15.0: by itself this does not exclude a false equation such as 0 = 1, since at the listed level values alone two different elements of a type may count as one (docs/progress.md, "What the older theorems leave open"). Milestone EF2 proves more of this file. |
| PC4 | The re-implementation covers more of Lean: K-like reduction, recursors without Lean's binder annotations, function-valued recursive fields, number literals | A Lean development with no sorry and no axiom declaration, its printed axioms within Lean's standard three, extends milestone PC2's re-implementation to K-like reduction, recursors from which Lean has removed its binder annotations, function-valued recursive ("reflexive") fields and number literals, so that every definition, theorem and inductive block it accepts is still proved to satisfy con-leche's DefOk, ThmOk or IndOk against the declarations before it, at every level oracle (for a block: the records are proved to agree with the block generated from them on the fields proved-core/README.md names, the recursor after Lean's binder annotations are removed from the generated one); it accepts every declaration of the first subject (399), of the first subject with String kept (726) and of the ✱9 file (361: ✱9 without ✱9·31, String swapped for Nat); and on every file of the comparison sets that it accepts, neither con-leche nor nanoda rejects the file, except on files listed by name with the cause | done | 2026-12-22 | 2026-12-21 | measured | By proved-core 0.7.0. It is separate code from the older program in checker/ (0.6.0), of which this project has no soundness proof. New limits, all outside the proofs: the meaning of number literals rests on the reader, which accepts a file with a literal only if its Nat and its listed Nat operations have the recorded text of Lean 4.34.1's own; each projection is rewritten to a recursor application, and that the rewrite means the projection is not proved. (Since release 0.18.0: for `verify`, milestone EF5 proves the literal values and, at covered levels in the specified declaration parts, the field value or that the term is a proof.) The ✱9 file is accepted at a work budget of 200,000,000 steps a declaration, the budget it was run at, not a measured minimum; at the default 20,000,000 version 0.6.0 declined three of its theorems because the budget ran out (not run again with 0.7.0; the rebuilt core of release 0.16.0 accepts the file at the default). The valid files that it was known to refuse are listed in checker/README.md; the rebuilt core accepts one kind of them, rejects none, and declines the others (proved-core/README.md, "Valid files that get no yes"). The meaning of BlockMatches, a term in theorems published earlier, changed, and one place where Lean removes an annotation and this comparison does not is described there: proved-core/README.md. Results of the comparison: of 1,012 files the proved core accepts 264; 17 of these are listed by name with the cause in proved-core/README.md; of the other 247, con-leche and nanoda both accept 234, nanoda refuses the form of 10 and con-leche declines 3. These results are of version 0.7.0. The rebuilt core of release 0.16.0, version 0.9.3, accepts these 264 files and 14 more, and since version 0.18.0 it is 15 more (docs/progress.md, "New in release 0.16.0"). |
| BF2 | The first subject with String kept, and ✱9 without ✱9·31, each have a model in ZFSet.{3} at listed level values, given acceptance by the compiled proved core | A Lean development with no sorry and no axiom declaration, its printed axioms within Lean's standard three, proves for each of two files, the first subject with String kept and the ✱9 file (✱9 without ✱9·31, String swapped for Nat): if the proved core of milestone PC4 accepts every declaration of the file, then its stored constants have a model in Mathlib's ZFSet.{3}, built on the bounded classes of milestone BC1 at bound 3 with no further hypothesis, in which each constant's model clause is asked at the level values of a listed set that gives every constant at least one entry and gives each constant with no level parameter con-leche's unrestricted clause; and the compiled proved core accepts both files | done | 2026-12-22 | 2026-12-21 | measured | By bounded-fragment's link package 0.4.2. Acceptance is the one hypothesis; it is established by running the compiled proved core, outside Lean. String kept: the 561 constants without level parameters are covered outright, the 165 with level parameters only at 244 listed entries. ✱9: 258 outright, 103 only at 197 listed entries. At any other level values nothing is said. A model, not a derivation. The ✱9 file holds 27 of ✱9's 28 propositions, each stated for every reading of the text; ✱9·31 is not in it in any form, because its proof uses a lemma, a truth-table evaluation, that version 0.6.0 of the proved core did not finish within 2,000,000,000 or 20,000,000,000 steps. Nothing about plain ZF. bounded-fragment/README.md. Milestone BF4 proves both theorems without the acceptance hypothesis. Milestone BF5 is about a file that has all 28 propositions (✱9·31 only under the definitions as printed), which the proved core accepts since release 0.16.0. Added in release 0.15.0: by itself this does not exclude a false equation such as 0 = 1, since at the listed level values alone two different elements of a type may count as one (docs/progress.md, "What the older theorems leave open"). Milestone EF2 proves more of both files. |
| BF3 | No proof of False within a stated bound, for three files, given their acceptance by the compiled proved core | A Lean development with no sorry and no axiom declaration, its printed axioms within Lean's standard three, proves for each of three files (the first subject, the first subject with String kept, and the ✱9 file without ✱9·31): if the proved core of milestone PC4 accepts every declaration of the file, then after its declarations no closed term whose sorts are below 3 and whose constants occur only at the file's listed level values has, in con-leche's typing judgment (Infer), a type that con-leche's definitional equality (DefEq) relates to `∀ p : Prop, p`; for the two files that declare a constant False, the same with that constant in place of `∀ p : Prop, p`; and the compiled proved core accepts the three files | done | 2026-12-22 | 2026-12-21 | measured | By bounded-fragment's link package 0.4.2, from the models of BF1 and BF2. The conditions are part of the result: acceptance is established by running the compiled proved core, outside Lean; a term outside the bound is not covered; it is about the typing rules of con-leche's fragment after these files, not about the older program in checker/, and it does not say that Lean is consistent. The first subject declares no False. bounded-fragment/README.md. Milestone BF4 proves these statements without the acceptance hypothesis. Added in release 0.15.0: that nothing within the bound proves False does not by itself say that nothing proves a false equation such as 0 = 1. The first subject's list of level values has Nat.rec only at level 0, where it cannot tell 0 from 1 (docs/progress.md, "What the older theorems leave open"). Milestone EF2 excludes such equations for the three files, of the kind and under the conditions that the full statement in docs/progress.md names. |
| BF4 | The theorems of BF1 to BF3 about three files, proved with no assumption about a program: Lean's kernel checks that the files follow con-leche's rules | A Lean development with no sorry and no axiom declaration, its printed axioms within Lean's standard three, proves for each of three files (the first subject, the first subject with String kept, and ✱9 without ✱9·31), with no hypothesis about any program: that its declarations pass con-leche's checks from the empty environment at every level oracle, and that every inductive block's records agree with the generated block on the fields proved-core/README.md names (the recursor after Lean's binder annotations are removed from the generated one); and proves again each theorem of milestones BF1 to BF3 about these files that assumed the proved core's acceptance, with that assumption removed and nothing else changed; and nanoda accepts the exported proofs of the first two facts for each file | done | 2026-12-22 | 2026-12-21 | measured | By kernel-acceptance 0.2.0 with its link package 0.3.1, on bounded-fragment's link package 0.4.3. An untrusted program writes the derivations and Lean's kernel checks them. It is not proved that the proved core, or the older program in checker/, accepts any of the files; what is proved is what that acceptance was used for. The other limits of BF1 to BF3 stand: constants with level parameters only at listed level values; for no proof of False, only closed terms within the stated bound; String swapped for Nat in the first subject and in the ✱9 file; 195 of the 218 theorems of ✱1 to ✱5; ✱9·31 absent in every form; a model, not a derivation. In the String-kept file six inductive types agree only after outParam is removed; that the file's own recursor type is definitionally equal to the generated one is not proved. In all, the 19 theorems of bounded-fragment/link/ about these files that had the assumption are proved again. nanoda was not run on the 19. Still outside Lean: that each Lean term is the reading of its file, how the files were cut and swapped, and what the reader's terms for projections and number literals mean. Nothing about plain ZF or the consistency of Lean. kernel-acceptance/README.md. Milestone BF5 has theorems of the same kinds about a file with all 28 propositions of ✱9 (✱9·31 only under the definitions as printed). Added in release 0.15.0: by itself this does not exclude a false equation such as 0 = 1, since at the listed level values alone two different elements of a type may count as one (docs/progress.md, "What the older theorems leave open"). Milestone EF2 proves more of the three files, also with no assumption about a program. |
| BF5 | All 28 propositions of ✱9, ✱9·31 under the definitions as printed: the theorems of BF4's kind | Worded after the result was proved. A Lean development with no sorry and no axiom declaration, its printed axioms within Lean's standard three, proves, with no hypothesis about any program, for the file cut from the Principia formalization at its commit 757ca2d with all 28 numbered propositions of ✱9 as its roots (✱9·31 under the definitions as printed, the other 27 for every reading, String swapped for Nat): that its declarations pass con-leche's checks from the empty environment at every level oracle; that every inductive block's records agree with the generated block on the fields proved-core/README.md names (the recursor after Lean's binder annotations are removed from the generated one), and that each annotation removed is stored as the identity; that it stores ✱9·31 at a statement written out in the theorem; and each theorem that milestone BF4 proves about the ✱9 file without ✱9·31, with this file's declarations and its list of level values in place of the other's and nothing else changed; and nanoda accepts the exported proofs of two of these, that the declarations pass con-leche's checks (star9Full_checks) and that the blocks' records agree with the generated blocks (star9Full_blocks), with everything they depend on | done | 2026-12-22 | - | measured | By kernel-acceptance 0.3.0 with its link package 0.4.0, on bounded-fragment's link package 0.4.4. 657 declarations. Each clause but one has a theorem or a log. **That the file is cut from that commit with the 28 propositions as its roots rests outside Lean**, on the program that cut it and on comparing its Lean term with the file; in Lean only ✱9·31's statement is written out again. That the file has the other 27, each stated for every reading, was found by a text search of that term: each name once, as a theorem, with the reading as a variable in its statement. The proved core of that time does not accept this file (version 0.7.0, at 200,000,000 steps a declaration, ran out of its work budget on two of the 657), nor does the older program in checker/, at the same budget. The rebuilt core of release 0.16.0 does accept it. At the time there was no such acceptance, so there is no older theorem with that acceptance as its hypothesis. ✱9·31 under the formalization's two other definitions of "or" is not in the file. The 204 constants with level parameters are covered only at 332 listed entries, each a constant with its level values, sorts below 3; no proof of False is about closed terms within that bound. Three of the 45 inductive types (HAdd, Membership, HAppend) agree only after outParam is removed; that the file's own recursor type is definitionally equal to the generated one is not proved. nanoda was not run on the seven theorems, the one about outParam among them. Still outside Lean, besides the cut: the swap of String, and what the reader's terms for 142 projections and for number literals mean. A model, not a derivation; nothing about plain ZF or the consistency of Lean. The ✱9 file without ✱9·31 and its theorems are unchanged. kernel-acceptance/README.md. Added in release 0.15.0: by itself this does not exclude a false equation such as 0 = 1, since at the listed level values alone two different elements of a type may count as one (docs/progress.md, "What the older theorems leave open"). Milestone EF2 proves more of this file. |
| EF1 | One theorem for every file the proved core's check says yes to, below a universe bound | Worded, and made more exact, after the result was proved. A Lean development with no sorry and no axiom declaration, its printed axioms within Lean's standard three, has one computable function that answers for a file's declarations yes at a bound, 3 or 4, or no; and proves, for every list of declarations and every work budget, with that yes as the only hypothesis, points 1 to 4 of the full statement in docs/progress.md, section "One theorem for every file", as release 0.15.0 has it. By its definition in Lean, the command `proved-core verify` answers with that function; and in the runs described in proved-core/README.md the compiled command says yes to the three files that the proved core accepts, and to no file labelled false | done | 2026-12-22 | 2026-12-22 | measured | Met by proved-core 0.7.6 and bounded-fragment's link package 0.6.2 (`verify_yes`; the structure `Good` holds the statement). If `proved-core verify` says yes to a file, its proofs follow con-leche's rules for Lean, its declarations have a model in Mathlib's set theory at a limited range of level values, and none of its theorems states `∀ p : Prop, p`, an inductive type of the file that has no constructor, or one of certain false equations, such as `Nat.zero = Nat.succ Nat.zero` with Lean's own `Nat` and `Eq`. Lean proves this of the checking function; that the compiled program computes it, and that the file is read right, is trusted. This short form leaves out which level values and which equations are meant, what is said of proofs that are not in the file, and what the model rests on. This, and what the pass condition says of the command, is about a yes by con-leche's rules; for the second kind see EF9. **The full statement is in docs/progress.md, "One theorem for every file".** A no says nothing about a file: with proved-core 0.7.6 the full ✱9 file got a no, and since release 0.16.0, with the rebuilt core, it gets a yes. The theorem's statement did not change; milestone EF3 applies it to a large file. Since release 0.18.0 the command answers for the bytes of a file (milestone EF5), and this theorem is a part of that one. Since release 0.17.0 the command calls a second function when a file has an axiom or a quotient constant; that is milestone EF4, and this one is about files with neither. Since release 0.22.0 it calls a third when a file has opaque constants; that is milestone EF11. A model, not a derivation; not about the older program in checker/, not about plain ZF, not that Lean is consistent, and not that Lean's own kernel would accept the file (docs/what-a-yes-rests-on.md has the ways we know of). It uses this project's edited copy of con-leche's proofs, which its authors do not maintain and have not endorsed. bounded-fragment/README.md. |
| EF2 | The statement of EF1 for four named files, with no program involved, and no proof of 0 = 1 below the bound in the full ✱9 file | Worded after the result was proved. A Lean development with no sorry and no axiom declaration, its printed axioms within Lean's standard three, proves with no hypothesis, for each of four files (the first subject, the first subject with String kept, ✱9 without ✱9·31, and the file with all 28 propositions of ✱9), all that milestone EF1's theorem concludes from a yes, at the bound 3 and with the model in ZFSet.{3}; and that after the declarations of the file with all 28 propositions no closed term within the bound has a type that con-leche's definitional equality relates to 0 = 1, written with the file's own Eq and Nat | done | 2026-12-22 | 2026-12-22 | measured | By kernel-acceptance's link package 0.5.1 (`firstSubject_good`, `stringKept_good`, `star9_good`, `star9Full_good`, `star9Full_no_proof_of_zero_eq_one`), from the facts of milestones BF4 and BF5 and further evaluations by Lean's kernel. No program's answer is used, so it held of the full ✱9 file before the proved core accepted that file, which it does since release 0.16.0. **For the first subject it says less than it seems:** that file has no type without constructors and no Eq, so of the false statements only `∀ p : Prop, p` and equations in the form `∀ P : A → Prop, P a → P b` concern it. The limits of the full statement hold here too (docs/progress.md, "One theorem for every file"). nanoda was not run on these theorems. Still outside Lean: that each Lean term is the reading of its file, how the files were cut from the Principia formalization, the swap of String for Nat in three of them, and what the reader's terms for projections and number literals mean. ✱9·31 is there only under the definitions as printed. A model, not a derivation; nothing about plain ZF. kernel-acceptance/README.md. |
| EF3 | The proved core says yes to a file with 2,231 of the 2,282 theorems whose names begin with PM. in the Principia formalization's release 3.0.0 | Worded after the result was measured. The compiled command `proved-core verify` says yes to one file, cut from the export of the Principia formalization's release 3.0.0 (commit 11fd166), with 2,231 of the 2,282 theorems whose names begin with `PM.`, among them every numbered proposition of volume I that the release proves by its own count; every record of the file is the same as the record of that name in the full export, by a program that also reports a planted change; con-leche and nanoda accept the file; the theorems left out are named, each with the reason; the work budget, the time and the memory are recorded; and the theorem of milestone EF1, its statement unchanged, is proved of the checking function that the command runs, with no sorry, no axiom declaration and Lean's standard three axioms | done | 2026-12-23 | - | measured | By proved-core 0.9.3. `proved-core verify` says yes, at the bound 4 (universe levels below 4), to a file with 2,231 of the 2,282 theorems whose names begin with `PM.` in release 3.0.0 of the Principia formalization, so the theorem for every file applies to it. The 2,231 count theorem records, with helper theorems, lemmas that Lean generates, self-checks and restated copies; all 744 numbered propositions of volume I that this release proves, by its own count, are among them. The file holds these theorems and everything they use, each record as in the release's full export. The other 51 theorems are left out: 14 because they need, or use a theorem that needs, a rule that the proved core lacks, and 37 because they use axioms of Lean's. The run used ten times the usual work budget; at the usual one, `verify` says yes to a smaller file, cut in the same way, with 2,224 of these theorems. A yes gives a model, not a derivation in Principia's system. The compiled program and its reader are trusted. Later releases of the formalization are larger, and this measurement does not cover them. Since release 0.18.0 the reader is no longer trusted for a yes of `verify` (milestone EF5). **What is in the file, the theorems left out by name, the runs and what this does not say are in docs/progress.md, "2,231 theorems of the Principia formalization in one file".** The file is not published; the programs that cut and compare it, and the steps to make it from the public release, are in principia-file/ as release 0.16.0 of this record has it (commit 24c51e0). Nothing here is about the older program in checker/ or about plain ZF, or says that Lean is consistent. |
| EF4 | The theorem for every file, for files with Lean's three standard axioms and its quotient constants too; and a yes to one file with 6,532 of the 6,599 theorems of the Principia formalization's release 11.0.0 | Worded after the theorem was proved; the numbers of the file were entered when it was measured. (a) A Lean development with no sorry and no axiom declaration, its printed axioms within Lean's standard three, has one computable function that answers for a list of records, each a declaration, an axiom or Lean's four quotient constants, yes at a bound, 3 or 4, with the names of the axioms and quotient constants, or no; and proves, for every such list and every work budget, with that yes as the only hypothesis, points 1 to 4 of the full statement in docs/progress.md, section "Files with Lean's own axioms", as release 0.17.0 has it; and that for a list of declarations alone this is the statement of milestone EF1. By its definition in Lean, the command `proved-core verify` calls that function for a file with an axiom or a quotient constant, once the file is read, translated and its header taken, and says yes to such a file only when that function does. (b) The compiled command answers 92 small files (with Lean's own axioms and quotient constants, with altered ones, with wrong proofs, with reserved names, and two with neither kind of constant) as written beside each file, and says yes in none of 6,137 trials of single changes (counting repeated inputs) to four files that get a yes, each change at one place of an axiom, a quotient constant, or the types and rules of Iff, Eq and Nonempty. (c) It says yes to one file, cut from the export of the Principia formalization's release 11.0.0 (commit 8d0f35b), with every theorem record of the formalization's own modules but those left out, which are counted, with the reason; every numbered proposition of volume I that the release proves by its own count is in the file; every record of the file is the same as the record of that name in the export, by a program that also reports planted changes; con-leche and nanoda accept the file; and the work budget and the memory are recorded | done | 2026-12-24 | 2026-12-23 | measured | By proved-core 0.11.2, bounded-fragment 0.3.2 and its link package 0.9.1 (`verifyWith_yes`; the structure `GoodWith` holds the statement). `proved-core verify` says yes, at the bound 4 (universe levels below 4), to one file with 6,532 of the 6,599 theorems of release 11.0.0 of the Principia formalization. Counted are the theorem records that the formalization's own modules have in the release's export (the file that Lean's exporter writes), with lemmas that Lean generates and the formalization's checks of itself; all 1,725 numbered propositions of volume I that this release proves, by its own count, are among them. The run used ten times the usual work budget (a limit on steps for each declaration). The file uses Lean's three standard axioms and its quotient constants, and the yes names them. What such a yes means is a theorem in Lean, for every file: each proof follows con-leche's rules for Lean, to which this project adds that the named axioms and constants may be used; the file's constants have one model in Mathlib's set theory, at a limited range of level values; and no theorem of the file states, as it is written, one of three kinds of false statement, such as `Nat.zero = Nat.succ Nat.zero` with Lean's own `Nat` and `Eq`. Other kinds of false statement are not excluded in general. That the compiled program computes the theorem's function, and that the file is read right, is trusted. A yes does not say that Lean's own kernel would accept the file. A model is not a derivation in Principia's system. And since the proof is made in Lean with the same axioms, it does not show that Lean or its axioms are consistent. This, and what the pass condition says of the command, is about a yes by con-leche's rules; for the second kind see EF9. **The full statement, what is left out, the runs and what this does not say are in docs/progress.md, "Files with Lean's own axioms".** The file is not published; the programs that cut and compare it, and the steps to make it from the public release, are in principia-file/ as release 0.17.0 of this repository has it. For a file with neither an axiom nor a quotient constant the theorem is EF1's. Since release 0.22.0 the command calls another function for a file with opaque constants; that is milestone EF11. Since release 0.18.0 that the file is read right is no longer trusted (milestone EF5). Nothing here is about the older program in checker/ or about plain ZF. The proof uses this project's edited copy of con-leche's proofs, which its authors do not maintain and have not endorsed. |
| EF5 | A yes of proved-core verify is about the bytes of the file, and the program's reader is no longer trusted | Worded after the theorem was proved. (a) A Lean development with no sorry and no axiom declaration, its printed axioms within Lean's standard three, describes the export format of lean4export 3.1.0 as a header and a list of records, how these are written as bytes, and what declarations they say; has one computable function from a list of bytes to a yes at a bound, 3 or 4, or a no; and proves, for every list of bytes and every work budget, with that yes as the only hypothesis, points 1 to 5 of the full statement in docs/progress.md, section "A yes is about the bytes of the file", as release 0.18.0 has it. By its definition in Lean, the command `proved-core verify` gives the bytes of the file to that function, and ends with the exit code 0 only for its yes. (b) The compiled command says yes to none of 59 copies of an export that say the same, or nothing, and are written otherwise, and yes to 15 copies that are right; and with the parser or the rewrite of projections changed so that it misreads, the function that the command calls, compiled again, gives no yes to the files that are misread. (c) Of 43 files that try what Lean's kernel does by a constant's name or beyond con-leche's rules, the command and Lean's kernel each answer as written beside the file, and the page docs/what-a-yes-rests-on.md names every kind that gets a yes and that Lean refuses, of those we know | done | 2026-12-24 | 2026-12-23 | measured | By proved-core 0.14.3, bounded-fragment 0.4.0 and its link package 0.12.1 (`verifyBytes_means`). If `proved-core verify` says yes to a file, the file's bytes are exactly one export, that is, what Lean's exporter lean4export writes for one header and one list of records, and for no other; its proofs, with projections, numbers and strings written out, follow con-leche's rules for Lean, to which this project adds that Lean's own axioms and quotient constants may be used; its declarations have a model in Mathlib's set theory, at a limited range of level values; no theorem of the file states one of three kinds of false statement; and seventeen constants that Lean's kernel computes or compares by name are Lean's own, if the file declares them. Lean proves this of the function that the program runs on the bytes. That the compiled program computes this function is trusted; the program's reader is not, any more. A yes does not say that Lean's kernel would accept every statement and every proof in the file, nor that the file is complete. **The full statement, what is still trusted and what a yes does not say are in docs/progress.md, "A yes is about the bytes of the file"; what could still go wrong is in docs/what-a-yes-rests-on.md.** The theorems of milestones EF1 and EF4 are parts of it and keep their statements. Since release 0.21.0 the command has a second kind of yes, with structure eta (milestone EF9); this one is about the first, whose answer begins `ACCEPTED: all`. It holds of the command `verify`; for `check` the reader is still trusted. Nothing here is about the older program in checker/ or about plain ZF, or says that Lean is consistent. The proof uses this project's edited copy of con-leche's proofs, which its authors do not maintain and have not endorsed. Since release 0.22.0 a file can have opaque constants; of such a file this is told with milestone EF11. |
| EF6 | With ten times the usual work budget, a yes to one file with 7,190 of the 7,235 theorems of the Principia formalization's release 12.0.0, about the bytes of that file | The numbers were entered when the file was measured. The compiled command `proved-core verify`, in the version of milestone EF5, says yes to one file, cut from the export of the Principia formalization's release 12.0.0 (commit e17d634), with every theorem record of the formalization's own modules but those left out, which are counted, with the reason; every numbered proposition of volume I that the release proves by its own count is in the file; every declaration record of the file is the same, field for field, as the one of that name in the export, once the numbers by which records refer to each other are looked up, by a program that also reports planted changes; con-leche and nanoda accept the file; and the work budget and the memory are recorded | done | 2026-12-24 | 2026-12-24 | measured | By proved-core 0.14.3. With ten times the usual work budget `proved-core verify` says yes, at the bound 4, to one file with 7,190 of the 7,235 theorems of the Principia formalization's release 12.0.0, all 1,844 numbered propositions of volume I that this release proves, by its own count, among them. That is measured, by a run of the compiled program. At the usual budget it declines this file. The theorems are the theorem records in the release's export, with lemmas that Lean generates and the formalization's checks of itself. Since release 0.20.0 there is a file of release 13.0.0 too, with 7,848 of its 7,908 theorems and all 2,026 propositions, by proved-core 0.14.4 at the same budget (docs/progress.md, "Release 13.0.0 of the Principia formalization"). What the yes means is milestone EF5. Of the other 45 theorems of release 12.0.0, 43 rest on parts of Lean that the program does not read, and two are declined. **What is counted, what is left out and the runs are in docs/progress.md, "Release 12.0.0 of the Principia formalization".** The file is not published; the programs that cut and compare it, and the steps to make it from the public release, are in principia-file/ as release 0.19.0 of this repository has it. A yes gives a model, not a derivation in Principia's system. |
| EF7 | Chapters ✱2 and ✱54 of the Principia formalization accepted inside Lean's own kernel: what the kernel accepts is the proof that their declarations pass con-leche's rules | Worded after the theorems were proved. A Lean development with no sorry and no axiom declaration, its printed axioms within Lean's standard three, proves with no hypothesis, for each of two lists of declarations, points 1 to 4 of the full statement in docs/progress.md, section "One theorem for every file", at the bound 3 for ✱2 and 4 for ✱54; the lists are what the reader of proved-core/ writes for two files cut from the export of the Principia formalization's release 11.0.0 (commit 8d0f35b), written again from the files and found the same; the 67 propositions of ✱2 and the 32 of ✱54 that the formalization has are, by name, theorems in the lists; nanoda accepts the four theorems about the lists (two say points 1 to 4, two that the names are there), with everything they use; and the declaration records that Lean's kernel refuses as the reader wrote them are named | done | 2026-12-24 | 2026-12-24 | measured | By kernel-acceptance 0.4.0 and its link package 0.6.0 (`pstar2_good_zf`, `pstar54_good_zf`). Lean's own kernel has checked a proof that the declarations of two files pass con-leche's rules for Lean. So these declarations have a model in Mathlib's set theory, at a limited range of level values (values of their universe levels), and no theorem among them states one of three kinds of false statement. No program's verdict is assumed. The files are chapters ✱2 and ✱54 of the Principia formalization's release 11.0.0, each with everything it uses, 401 and 1,236 declaration records. The chapters contribute 67 and 32 numbered propositions, ✱54·43 among them, matched by name only: no theorem says that the statements are the formalization's. nanoda, a second kernel for Lean, accepts the four theorems about these declarations, and all they use. What Lean's kernel accepts is the proof. The theorems are about Lean definitions that our reader, a program, made from the files. The kernel accepts the files' declaration records; of the reader's versions, each given separately on top of those, it refuses 4 for ✱2 and 5 for ✱54, for universe levels written in another way. Trusted are, besides Lean's kernel with its three axioms and universes, and that con-leche's rules are Lean's: Lean's exporter, our script that cut the chapters out, and the reader. The theorem about a file's bytes is not applied. The propositions of ✱54 have the formalization's axiom of reducibility as a hypothesis. A model is not a derivation in Principia's system. **The statement in full, and what it does not say, are in docs/progress.md, "Two chapters, with a proof that Lean's own kernel checked".** Nothing here is about the older program in checker/, about plain ZF or about the rest of the formalization, or says that Lean is consistent. The proof uses this project's edited copy of con-leche's proofs, which its authors do not maintain and have not endorsed. kernel-acceptance/README.md. |
| EF8 | The fourteen operations that Lean's kernel computes by name: the definitions in a file give the values of Lean's functions, for a file with a yes that passes a second test | Worded after the theorem was proved. (a) A Lean development with no sorry and no axiom declaration, its printed axioms within Lean's standard three, has a computable test on the declarations of a file, and proves for every list of bytes and every work budget, with two hypotheses, that `verifyBytes` says yes and that this test does, points 1 to 3 of the full statement in docs/progress.md, section "The arithmetic of Lean's kernel", as release 0.20.0 has it. (b) For each of the fourteen operations, in the libraries of Lean 4.34.1 and of 4.36.0, the test passes on the operation with nothing but what it is made of, and does not when the operation has another value; and it passes on every file with a yes among those it was run on, which are counted | done | 2026-12-24 | 2026-12-24 | measured | By `verifyBytes_operations` in proved-core/, beside version 0.14.4. Lean's kernel computes fourteen operations on numbers, `Nat.add` for one, by their names and with its own arithmetic. Suppose the function `verifyBytes` says yes to a file, and a second function, `operationsCompute`, is true of its result. Then each of the fourteen that the file declares gives, by con-leche's rules and at all numbers, the value of Lean's function of that name. This is a theorem in Lean, for every file. That compiled programs compute the two functions is trusted. The theorem speaks of the definitions in the file, not of the kernel's own arithmetic, which is written in C++ and stays trusted; and not all that the kernel does with numbers is covered. That is for a yes by con-leche's rules; for one with structure eta the same is proved. Since release 0.21.0 `proved-core verify` runs both functions, and a line of its answer says what came of the second. **The statement in full, its conditions and what it does not cover are in docs/progress.md, "The arithmetic of Lean's kernel".** Whether a yes alone gives the result is open. Nothing here is about the older program in checker/, or says that Lean's kernel would accept a file. Since release 0.22.0 the theorem has another text in Lean, weaker by itself; for a file without opaque constants the older one is proved too (`verifyBytes_operations_noneOpaque`). |
| EF9 | A second kind of yes, for files that need structure eta, a rule of Lean's kernel that con-leche's fragment does not have | Worded after the theorem was proved. (a) A Lean development with no sorry and no axiom declaration, its printed axioms within Lean's standard three, adds one rule, structure eta, to a copy of con-leche's rules that is otherwise word for word con-leche's; proves that the rules with it contain con-leche's and are sound, for terms within a bound on their universe levels, in the sense in which con-leche's soundness theorem says it of con-leche's; and proves for every list of bytes and every work budget, with the yes of the second kind as the only hypothesis, the full statement in docs/progress.md, section "A second kind of yes: structure eta", as release 0.21.0 has it. (b) The theorems `verify_yes`, `verifyWith_yes` and `verifyBytes_means` of milestones EF1, EF4 and EF5 keep their statements. (c) The first line of the answer tells the two kinds apart, which is proved of the report; of 33 small files made for it, each has the answer written beside it; and what the rule brings on theorems of Lean's own library is counted | done | 2026-12-25 | 2026-12-24 | measured | By proved-core 0.16.0 and the link package 0.14.0 of bounded-fragment (`verifyBytes_means_eta`). Lean's kernel has a rule that con-leche's proof fragment has not, structure eta: a value of a structure is its constructor at its fields. `proved-core verify` now has a second kind of yes, for a file that con-leche's rules alone do not settle and that passes with this rule beside them. The first line of the answer tells the two kinds apart: this one begins `ACCEPTED: yes, with structure eta:`. Its meaning is a theorem in Lean, for every file, about the function that the program runs; that the compiled program computes it is trusted. The theorem says of the bytes of the file what the theorem about the other kind says, but that the proofs and the definitions follow con-leche's rules together with structure eta. Inductive types are still checked by con-leche's rules alone. The rule as used here is this project's addition, narrower than Lean's, with a proof that it is sound; con-leche's authors have not endorsed it. A yes by con-leche's rules means what it meant before, and a file that has one keeps it. **The statement in full, the rule, its limits and what it brings are in docs/progress.md, "A second kind of yes: structure eta".** Nothing here is about the older program in checker/ or about plain ZF, or says that Lean is consistent. The proof uses this project's edited copy of con-leche's proofs, which its authors do not maintain and have not endorsed. |
| EF10 | No other accepted reading of a file covers more level values than the one that was checked, for a file with a yes that passes a test | Worded after the theorem was proved. (a) A Lean development with no sorry and no axiom declaration, its printed axioms within Lean's standard three, has a computable test on the result of the check of a file, and proves for every list of bytes and every work budget, with two hypotheses, a yes of one of the two kinds and that this test passes, the full statement in docs/progress.md, section "What a yes covers, and how projections are written out", as release 0.29.0 has it. (b) The command `proved-core verify` makes the test after a yes and reports it in a line of its own; the test passes on this project's five subjects, and of two files the test of a single projection refuses each of 49 altered projections | done | 2026-12-25 | 2026-12-24 | measured | By `verifyBytes_bound` in the link package 0.14.0 of bounded-fragment, with the test of proved-core 0.16.0. An export file does not say how its projections are to be written out as terms, and the level values that a yes covers are counted on the terms that the program writes. After a yes of either kind `proved-core verify` now tests these terms. If they pass, a line of the answer begins `with the widest cover:`, and a theorem in Lean says: no other accepted reading of the same bytes covers more level values. *Accepted* asks more of a reading than that it passes con-leche's rules together with structure eta; the section named above says what. Through release 0.28.0 the condition pointed to the wording of release 0.21.0, which left that out in one sentence. That the compiled program computes the test, and reports it rightly, is trusted. The line does not say that the bound is the least possible, and an answer without it is still a yes. **The statement in full is in docs/progress.md, "What a yes covers, and how projections are written out".** It is a milestone of its own because it holds of both kinds of yes and rests on a test of its own. |
| EF11 | Files with opaque constants: every later declaration passes the rules without the value of one | Worded after the theorem was proved. (a) A Lean development with no sorry and no axiom declaration, its printed axioms within Lean's standard three, proves for every list of bytes and every work budget, for each of the two kinds of yes and with that yes as the only hypothesis, the full statement in docs/progress.md, section "Opaque constants", as release 0.22.0 has it. (b) The theorems `verify_yes`, `verifyWith_yes`, `verifyBytes_means` and `verifyBytes_means_eta` of milestones EF1, EF4, EF5 and EF9 keep their texts. (c) The compiled command and Lean's kernel each answer as written beside the file in 61 tests of opaque constants, comparisons with `def` among them; and a yes to a file with opaque constants has a line with their number and the names of the first twenty, which is proved of the report | done | 2026-12-25 | 2026-12-25 | measured | By `verifyBytes_hides` and `verifyBytes_hides_eta` in the link package 0.15.0 of bounded-fragment, with proved-core 0.18.0. Lean's `opaque` declares a constant whose value is checked and then hidden from what follows. `proved-core verify` takes such constants now. The theorem about the bytes of a file reads each as a definition: in the model it has the value that the file gives it, at the level values that the model covers. A second theorem, always told with the first, says that every later declaration passes the rules without that value: there the constant is a name with a type. And if the value of one of them is replaced by any other that is accepted in its place, every declaration passes the rules again; of the universe levels this says nothing. Both are theorems in Lean, for every file with a yes, of either kind, about the function that the program runs; that the compiled program computes it is trusted. A file gets no yes if it declares as opaque a constant that Lean's kernel computes with, compares by name or writes numbers and strings with, or one that these are made of in Lean's library. As before, a yes does not say that Lean's own kernel would accept the file: we know of one with an opaque constant that it refuses. **The statement in full, and what it does not say, are in docs/progress.md, "Opaque constants".** Of a file with opaque constants the theorem of milestone EF5, or for a yes with structure eta that of EF9, is told together with this one, always. |
| EF12 | All numbered propositions that a release of the Principia formalization proves, with a proof, checked by Lean's own kernel, that they pass con-leche's rules | Worded after the theorem was proved. (a) A Lean development with no sorry and no axiom declaration, its printed axioms within Lean's standard three, proves, with no hypothesis about a program and none about a set theory, points 1 to 4 of the full statement in docs/progress.md, section "One theorem for every file", of the declarations of one file with the 3,090 numbered propositions of volume I that release 16.0.0 of the formalization proves, by its own count, and everything they use; and that their 3,091 names are different and each the name of a theorem of the file. (b) The list of declarations is compared with the formalization's export by a program. (c) A second kernel accepts the theorems, with everything they use. (d) The premises of the propositions are counted, and the counts stand beside the result | done | 2026-12-25 | 2026-12-25 | measured | By `propositions_good_zf` and `propositions_are_theorems` in the link package 0.7.0 of kernel-acceptance. Lean's own kernel has checked a proof that the declarations of one file pass con-leche's rules for Lean. The file has all 3,090 numbered propositions of volume I that release 16.0.0 of the Principia formalization proves, by its own count, with everything they use: 6,646 declaration records, no axiom among them. (145 of the 3,235 propositions that volume I asserts are not among the 3,090; 115 of them are those of ✱63 to ✱65.) So these declarations have a model in Mathlib's set theory, at a limited range of level values (values of their universe levels), and no theorem among them states one of three kinds of false statement. The model is of these declarations, not of the book's formulas. No program's verdict is assumed. nanoda, a second kernel for Lean, accepts the two theorems, and all they use. Each proposition says in Lean that a formula can be derived in a system that the formalization defines, most of them under premises: of the 3,091 names under which they are proved 2,736 have the axiom of reducibility as one, 652 that some symbol is given by a predicative function, 46 a condition of extensionality, 19 a condition of another kind; 351 have none. The formalization says which of these conditions the book does not print. That its system or a statement is the book's is not said here: the propositions are matched by name only. What Lean's kernel accepts is the proof. Five of the declaration records, as our reader wrote them, it refuses, for universe levels written in another way. The theorem is about the list of declarations in Lean that this reader, a program, made from the file, not about the bytes of the file. Trusted are Lean's kernel, with its three axioms and universes; that con-leche's rules are Lean's; Lean's exporter; our script that cut the propositions out; and the reader. **The statement in full, the premises, and what it does not say, are in docs/progress.md, "All numbered propositions of one release, with a proof that Lean's own kernel checked".** |
| U2 | All 188 numbered propositions of ✱2 to ✱5 of the Principia formalization's release 16.0.0 have a model over the laws of milestone U (ZF-style axioms stated in Lean) | Worded after the theorem was proved. (a) A Lean development with no sorry and no axiom declaration, its printed axioms within Lean's standard three, proves, in any structure with the 28 laws of milestone U and with no further law, the full statement in docs/progress.md, section "The 188 propositions of ✱2 to ✱5, over the same laws", as release 0.23.0 has it. It is about one file with all 188 numbered propositions of ✱2 to ✱5 that release 16.0.0 of the formalization proves, by its own count, and everything they use, with nothing of the text changed. (b) The same for the members of V_(ω³) in Mathlib's ZFSet, where the laws are proved. (c) The file is what the published cutting program makes of the published export of the release's propositions. (d) docs/zf-laws.md says what the new condition on a file asks of the argument on paper | done | 2026-12-27 | 2026-12-26 | measured, except that every law is a theorem of ZF: that is an argument on paper | By zf-wider 0.4.1 with its packages subject/ and link/. Lean has checked that the 188 numbered propositions of ✱2 to ✱5, as release 16.0.0 of the Principia formalization proves them, with everything they use, have one model over 28 laws about sets. These are the laws of milestone U: they speak of stages of the cumulative hierarchy, and none of them asks for a large universe. Nothing of the formalization's text was changed, and Lean's strings are kept. In the model, at every level value, each constant is a member of the set of its declared type, and the proof of each theorem is a member of the set of its statement. So no constant of the file proves `∀ p : Prop, p`. No program's verdict is assumed. For the members of the set V_(ω³) in Mathlib Lean proves the 28 laws too, and there no hypothesis is left. The label is "ZF-style axioms stated in Lean". This is not a proof in plain ZF: that ZF proves the laws is an argument on paper, and the proof from the laws is a Lean proof. The theorem is about a list of declarations in Lean that our reader, a program, made from the file, not about the bytes of the file. What has a model are the Lean statements that these formulas can be derived in the calculus that the formalization defines; that the formulas are true is not said. Nor is it said that a statement is the book's: the propositions are matched by name only. **The statement in full, and what it does not say:** docs/progress.md. Milestone Z stays not started. zf-wider/README.md. |
| FT1 | For N at least 1, a file that passes con-leche's rules for Lean, changed so that no type higher than N can be formed, has a model in a finite tower of sets over the natural numbers, at the level numbers for which its recursors were checked | Worded after the theorem was proved. (a) A Lean development with no sorry and no axiom declaration, its printed axioms within Lean's standard three, defines the rules and the tower and proves, for every N other than 0 and every list of declarations, point 1 of the statement in docs/progress.md, section "Levels of Lean's types: a copy of 195 theorems of ✱1 to ✱5 within five". (b) It has files with inductive types for which the hypothesis is proved, and a file that the rules refuse. (c) A second kernel accepts the theorems | done | 2027-01-01 | 2026-12-28 | measured | By finite-tower 0.4.0. The levels are those of Lean's types, not the orders of Principia's ramified theory, and nothing in it is about Principia. The rules are con-leche's with changes, and neither set of rules contains the other. **The statement in full, and what it does not say:** docs/progress.md. |
| FT2 | The first subject, 195 theorems of ✱1 to ✱5 with everything they use, passes the rules of FT1 within 5 levels of Lean's types, as a copy with other numbers in its sorts | Worded after the theorem was proved. A Lean development with no sorry and no axiom declaration, its printed axioms within Lean's standard three, proves points 2 and 3 of the same statement, with no hypothesis about a program: for the first subject with strings kept, that a list of declarations is a copy of it with other numbers in its sorts, and that the rules of FT1 accept that copy within 5 levels; for 192 of the 195 theorems, strings read as numbers, that the rules accept the list itself within 2. A second kernel accepts the theorems | done | 2027-01-01 | 2026-12-28 | measured | By finite-tower-acceptance 0.3.1. The model is of the copy; of the file itself two exclusions are proved. It is about lists of declarations that our reader made from the files. It does not say that fewer levels would not do, and says nothing of Principia's logic or its orders. **The statement in full, and what it does not say:** docs/progress.md. |
| P2 | Lane P: the 364 declarations of one small Lean file on ✱1 to ✱5 have a nontrivial interpretation in a fixed-type fragment of Principia's logic, with reducibility assumed and infinity as a premise | Worded for this board after the proofs were found; the statements were fixed before. (a) Six Metamath verifiers accept a database that begins with pm-ramified.mm of the Principia formalization and proves, for each of the 364 declarations, the statement that says what is asked of it, and that the interpretation is not trivial; each refuses a copy with one of these statements changed. (b) The rules added that assert something are named, and none is an axiom of infinity or of choice; infinity is a premise. (c) A program makes the statements of the 169 functions and the 192 theorems from the file and finds them proved | done | 2027-01-01 | 2026-12-31 | measured | In a fixed-type fragment of Principia's logic, with the axiom of reducibility assumed for every formula and the axiom of infinity as a premise, the declarations of one small Lean file have a nontrivial interpretation by numbers and relations on numbers. No rule of it tests the order of a formula. The interpretation is of that one file, not of Lean. A step towards P, which stays not started. **The statement in full, what is assumed, and what it does not say:** docs/progress.md. |

<sub>Generated from `data/milestones.json` by `scripts/render.py`.</sub>
<!-- generated:progress-milestones:end -->

## Checking work for the Principia formalization

This record is the one milestone board for the checking work of the Principia Mathematica
formalization in Lean. Its tasks are listed below as that formalization's roadmap records
them, grouped by the two milestones they reach there, with the other 14 listed under Other
checking work.

<!-- generated:progress-checking:start -->
The checking work of the Principia Mathematica formalization in Lean, tracked on this record: every task of its roadmap's group Checking underneath, and the two milestones that group reaches. The state shown is the one that roadmap records at the commit named here; nothing is upgraded. In the tables, *Covered here by* names this record's milestones that plan the same work, and *Related here* names milestones on a nearby question that are not that task.

Source: [data/roadmap.json](https://github.com/willmcginnis/principia-mathematica-lean/blob/e17bcd9/data/roadmap.json) of [principia-mathematica-lean](https://github.com/willmcginnis/principia-mathematica-lean) at commit `e17bcd9`, group [Checking underneath](https://github.com/willmcginnis/principia-mathematica-lean/blob/e17bcd9/docs/ROADMAP.md#2-checking-underneath). The milestone ids in the last columns are this record's own ([docs/progress.md](progress.md#milestones)).

### Lean's kernel fragment verified

That roadmap's milestone `ms-kernel`. As it states it, the milestone holds when:

> The kernel features this project exercises are listed; a checker with a machine-checked correctness theorem for that fragment (an existing one, or our own restricted checker) re-checks the PM derivations and, if it accepts the three standard axioms, the whole build; and what that theorem covers, and what it does not, is stated.

The tasks that reach it there:

| Task | What | Subgroup there | State there at `e17bcd9` | Covered here by | Related here | Notes |
|---|---|---|---|---|---|---|
| `lk-census` | kernel census | Lean's own kernel | done | - | N1, N2 | - |
| `lk-restricted` | existing verified checker | Lean's own kernel | done | C1 | E2 | C1 records the con-leche part of the same 2026-10-15 result. This record's own run, part of E2, accepted the export of release 3.0.0 on 2026-12-21. |
| `lk-proof` | audit of con-leche's theorem | Lean's own kernel | not started | - | E1, E2 | - |

### The derivations' fragment of Lean grounded in ZF

That roadmap's milestone `ms-fragment-zf`. As it states it, the milestone holds when:

> Our restricted checker for the fragment the derivations use re-checks them; its soundness is proved against plain ZF in Lean and in set.mm, and against PM's ramified theory with and without reducibility (or the attempt without it shows where it fails); so the fragment is consistent relative to ZF. Full Lean4Lean is not required.

That roadmap plans the ramified lane in two forks, with and without reducibility. This record plans three: with reducibility, without it, and without it plus extensionality (lane P, docs/approach.md). This record reads the plain ZF part per named file, not for every file a checker of the fragment accepts. By a written argument of this project, not machine-checked, no proof in plain ZF can give a classical model (one that makes excluded middle true) to every file con-leche's fragment accepts, if ZF is consistent: the fragment lets the accessibility predicate (Acc) eliminate into data, and Mario Carneiro proves the consistency of ZF in Lean's type theory from excluded middle by that elimination (https://arxiv.org/abs/2609.23143). Applying that result here would require rewriting projections and literals in his exported file, which this project has not tried. The argument does not rule out proving that no accepted file proves False.

The tasks that reach it there:

| Task | What | Subgroup there | State there at `e17bcd9` | Covered here by | Related here | Notes |
|---|---|---|---|---|---|---|
| `lk-consistency` | fragment consistent in ZF | Lean's own kernel | not started | - | U, U2, Z | - |
| `lk-checker` | our restricted checker | Lean's own kernel | not started | - | K.1, K.2, K.3, K.4, K.5, K.6, PC1, PC2, PC3, BF1, PC4, BF2, BF3, BF4, BF5, EF1, EF2, EF3, EF4, EF5, EF6, EF7, EF8, EF9, EF10, EF11, EF12 | This record's checker is the proved core, in proved-core/, alpha code. An older program came before it, checker/ 0.6.0; this project has no soundness proof of that one. PC1 re-implemented checker 0.2.0's definition and theorem checks (proved-core 0.2.0; agreement with that core measured on the first subject and on 11 altered and control files). PC2 re-implemented checker 0.3.2's checks, inductive blocks and ι included (proved-core 0.3.3). PC4 extends that to more of Lean (proved-core 0.7.0; its note gives the results of the comparison; proved-core/README.md, What was measured, describes the comparison sets, with the results of the rebuilt core of release 0.16.0). All three are proved against con-leche's fragment; agreement was measured, not proved; and the model statement rests on an assumption that is not shown to hold: an instance of con-leche's IndLib, which PC3 (proved-core 0.4.0) replaces by an instance of con-leche's set-theory class or of a chain of universes, without removing it. For three files only, BF1 and BF2 give a model with no assumed instance, given the file's acceptance by the proved core, at listed level values; and BF3 says, under the same condition, that no closed term within a stated bound proves False after the file. BF4 proves both for these three files without that condition; it does not prove that either program accepts them. BF5 proves both for a fourth file, all 28 propositions of ✱9 (✱9·31 only under the definitions as printed), which the proved core accepts since release 0.16.0 and the older program did not accept at the budgets tried. By themselves BF1 to BF5 leave a false equation such as 0 = 1 open (docs/progress.md, "What the older theorems leave open"). EF1 is about every file with neither an axiom nor a quotient constant that the proved core's command `verify` says yes to by con-leche's rules (docs/progress.md, "One theorem for every file"). It is about that command's checking function in Lean, not about the program compiled from it, nor about the older program in checker/. EF2 proves the same of the four files with no program involved. EF3: with ten times the usual work budget, that command says yes to a file with 2,231 of the 2,282 theorems whose names begin with PM. in the formalization's release 3.0.0; what is left out, and what is trusted, is said there. EF4 extends the theorem to files with Lean's three standard axioms and its quotient constants, and the command, with the same budget, says yes to a file with 6,532 of the 6,599 theorems of release 11.0.0. EF5: a yes of the command is about the bytes of the file, and its reader is no longer trusted for that yes. EF6: with ten times the usual work budget, a yes to a file with 7,190 of the 7,235 theorems of release 12.0.0. EF9: a second kind of yes, for files that need structure eta, a rule that con-leche's fragment has not; the yeses named before are by con-leche's rules. EF7: for the declarations of two chapters, ✱2 and ✱54 of release 11.0.0, EF1's points 1 to 4 are proved without assuming a program's verdict. |
| `lk-zf-lean` | soundness in ZF, in Lean | Lean's own kernel | not started | - | Z, U, U2 | - |
| `lk-zf-setmm` | soundness in ZF, in set.mm | Lean's own kernel | not started | - | Z | Before release 0.15.0 this row named S1 and S2 as related. They compare Principia's statements with set.mm's and are not about soundness; the laws of a set interface proved in set.mm are part of milestone Z's later goal. |
| `lk-ram-red` | soundness in PM, with reducibility | Lean's own kernel | not started | - | P1, P, P2 | - |
| `lk-ram-nored` | soundness in PM, without reducibility | Lean's own kernel | not started | - | P1, P | - |

### Other checking work

The tasks of Checking underneath that reach neither milestone above.

| Task | What | Subgroup there | State there at `e17bcd9` | Covered here by | Related here | Notes |
|---|---|---|---|---|---|---|
| `k-ci` | kernels in CI | Independent Lean kernels | not started | - | - | - |
| `mm-verify` | our Metamath verifier | Metamath and Rocq | not started | - | - | - |
| `mm-1` | pm.mm ✱1–✱5 | Metamath and Rocq | not started | - | M1, S2 | The database this task names is made by that formalization's project and is public in its repository at commit 7c9b1fa (metamath/pm.mm, metamath/pm-unfolded.mm, scripts/pm_mm/, docs/PM_MM.md), read 2026-11-29 (California time). Its roadmap still records this task as not started, at e17bcd9 and at 7c9b1fa, so the state column is not changed here. This record's own part: an independent check of the public pm.mm at 7c9b1fa, run 2026-11-29 in California time (2026-11-30 in UTC), in which six verifiers accepted it, each of seven altered copies was rejected by all six, and an unfolded database whose only assumptions, beside the two rules that build formulas, are PM's ✱1·1 to ✱1·6 was accepted by all six; that project's own pm-unfolded.mm has the same statements and was accepted by all six too (metamath-harness/README.md). An earlier run on the file at commit 4aae893, the same outside its comments, gave the same verdicts. |
| `mm-2` | pm.mm ✱9–✱14 | Metamath and Rocq | not started | - | M1 | The state column is not changed here. That formalization's project publishes two more databases, metamath/pm-ramified.mm and metamath/pm-ramified-compr.mm, from ✱1 to ✱13·101 (docs/PM_RAMIFIED.md, read at its commit 1679157). This record's own part, run 2026-12-22 on the files at that commit: six verifiers accepted the proofs of both (mmj2's grammar pass refuses the second file's notation) and rejected every copy with a fault in a proof, a statement or a condition; a copy with a false rule added was accepted, since a verifier takes the assumptions as given. That shows that the proofs follow from each file's assumptions, not that those are Principia's (metamath-harness/README.md). |
| `mm-3` | pm.mm from ✱20 | Metamath and Rocq | not started | - | M1 | - |
| `rocq` | Rocq re-check | Metamath and Rocq | not started | - | - | That roadmap records this task as not started, and the state column is not changed here. A nearby measurement by this record, which is not that task: on 2026-12-02 Rocq, through the importer rocq-lean-import at its commit 68b61aa, accepted this record's first subject (the export of 399 declarations) with no entry failing. Of the 19 wrong copies of the subject run, all made by this project's tool, it rejected 14, two of them by a crash, among them all six picked in advance for a wrong proof or a wrong type (one of the six, a false proof of False, was refused by the importer's parser as made, and by Rocq's type checker once the field the parser wanted was added), and it accepted the other five, made the same way as ones con-leche and nanoda rejected in earlier runs (the copies were not compared byte for byte): four alter only an inductive type's recursor record, which the importer does not read (Rocq generates its own), and one adds a duplicate name, which the importer renames. So here it serves as a third opinion on proofs and types only, not on inductive-type records. The run used Rocq's definitional UIP; the run's log is not published. |
| `sm-1` | set.mm replay ✱1–✱5 | set.mm and ZFC | not started | - | S2 | The state column is not changed here. S1 and S2 compare statements with set.mm's own theorems, axioms and rule of inference; they do not check Principia's proofs. Replaying pm.mm's proofs in set.mm is this task, and it was not tried here. |
| `sm-2` | ZFC model of PM's types | set.mm and ZFC | not started | - | - | - |
| `sm-3` | transfer through the model | set.mm and ZFC | not started | - | - | - |
| `lk-l4l` | Lean4Lean run | Lean's own kernel | not started | - | - | - |
| `lk-l4l-count` | instrumented checker | Lean's own kernel | not started | - | N2 | N2 (measured 2026-10-15 with an instrumented nanoda) asked a nearby question; it is not claimed to be this task. |
| `lk-translate` | per-proof Lean → set.mm | Lean's own kernel | not started | - | S1, S2 | - |
| `lz-1` | Lean proves Con(ZFC) | Lean and ZFC: relative consistency | not started | - | - | - |
| `lz-2` | ZFC + inaccessibles proves Con(Lean) | Lean and ZFC: relative consistency | not started | - | - | - |

<sub>Generated from `data/checking-taken-in.json` by `scripts/render.py`.</sub>
<!-- generated:progress-checking:end -->
