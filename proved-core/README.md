# The proved core (alpha)

[&larr; back to the README](../README.md)

**ALPHA: work in progress, published as it stands.** This is version 0.19.0 of a Lean
development: a program that checks files in Lean's export format, proved against
con-leche's fragment: precisely, against a pinned, unchanged copy of con-leche's
`whitepaper/Fragment` at its commit `4d39834`, kept in
[`vendor/`](vendor/con-leche-fragment-4d39834/README.md). Upstream gives that fragment no
stability guarantee; con-leche's authors do not maintain the copy and have not
endorsed this project's use of it. What the logical run accepts
has a derivation, relative to the preceding environment, by the rules of con-leche's proof fragment, to which this project adds, for `verify`, Lean's three standard axioms and quotient constants (since version 0.11.0) and, for definitions and theorems in the second kind of yes since version 0.15.0, [structure eta](#two-kinds-of-yes); a rejection or a decline carries no derivation. **It is this project's checker. It is not the older program, the one in
[`checker/`](../checker/README.md), nor a proof about that one**: this
project has no soundness proof of the older program, checker 0.6.0. The proved core began as a re-implementation of that program's checks. For
release 0.16.0 it was rebuilt, and it accepts more files ([below](#what-changed-from-version-076-to-version-093)). How the two answer on the same files was
measured, not proved. Nothing here is a verified checker, and nothing it prints should be
relied on as a proof check.

**Since version 0.7.1 there is a command `verify`, and a theorem about every file with neither an axiom nor a quotient constant (here called a *plain file*) that it says yes to**
([below](#the-command-verify)). Unlike the model statement in condition 1, that theorem assumes no universe structure.
Since version 0.11.0 it also takes files with any of Lean's three standard axioms or with its quotient constants ([below](#axioms-and-quotient-constants)), and a second theorem says what its yes means then.
**A yes is about the bytes of the file, and the reader is not trusted for it** ([below](#the-bytes-of-a-file)). **There are two kinds of yes**, by con-leche's rules and with structure eta, told apart by the first line of the answer ([below](#two-kinds-of-yes)). What this page says of a yes without naming the kind is of the first.
Since version 0.18.0 `verify` takes opaque constants, and hides their values from what follows them ([below](#opaque-constants)).
At the usual work budget it says yes, with structure eta, to a file with 13,395 of the 13,453 theorems of the Principia formalization's release 16.0.0, and yes by con-leche's rules to one with 12,826 of them ([progress page](../docs/progress.md#release-1600-of-the-principia-formalization)). Of the 71,839 theorems in two parts of Lean's own library it says yes, with structure eta, to a file with 70,318, and by con-leche's rules alone to one with 38,895; in both two of Lean's notes are written out first ([progress page](../docs/progress.md#leans-own-library)). [What changed in this version](#what-changed-from-version-0180-to-version-0190).

**The conditions, which matter as much as the result:**

1. **The model statement for `check` is conditional, and its assumption is not removed.** It holds
   for every `V` with an instance of con-leche's `IndLib`. Version 0.4.0 replaces that
   assumption by an instance of con-leche's `UnivLib`, a chain of universes (`UnivLib` and
   `IndLib` each give the other), or by a hypothesis that suffices for it (an instance of
   its set-theory class `ConLeche.SetTheory` on the same `V`; or, for Mathlib's `ZFSet`, ω
   strongly inaccessible cardinals). Whether those are strictly stronger is not shown. Neither con-leche's fragment at the pinned commit nor
   this project shows any of them to hold, and a written argument, not machine-checked,
   says that Lean 4 cannot prove any of them, assuming Lean 4 is consistent and a bounded
   consistency comparison holds for it
   ([both below](#why-the-assumption-is-not-removed)). None of this is a result about plain
   ZF. And a model existing does not by itself give a derivation of the formula an
   accepted `PM.Thm φ` is about: that step is not proved here.
   For three named files (195 of the
   218 theorems of ✱1 to ✱5 on this project's list, with `String` swapped for `Nat` and with `String` kept, and 27 of ✱9's 28
   propositions, ✱9·31 absent in every form, with the swap)
   a model with no such assumption is proved in
   [`bounded-fragment/`](../bounded-fragment/README.md), given that this core's checking function
   accepts the declarations (established by running the compiled program, outside Lean), and with constants that have
   level parameters covered only at listed level values. By itself that model does not exclude a false equation such as `0 = 1` in the file
   ([why](../docs/progress.md#what-the-older-theorems-leave-open)); the theorem about `verify` does.
   [`kernel-acceptance/`](../kernel-acceptance/README.md) proves the same without assuming that
   acceptance; the limit on level values stays. It does not prove that this core accepts the files. It
   also has such theorems for a fourth file, all 28 propositions of ✱9 (✱9·31 only under the definitions as printed). The version of this core
   published here accepts that file too ([below](#what-was-measured)); those theorems do not use that.
2. **What is trusted depends on the command.** For `verify` the reader is not trusted any more: a yes is about the bytes of the file ([below](#the-bytes-of-a-file)). For `check` the reader and its rewrite of projections are trusted: the
   theorems about a run are about the declarations that the reader produces, not about the file. The reader
   also decides there what a number literal ([below](#number-literals)) and a string literal mean ([below](#string-literals-and-projections)). Lean's compiled code and runtime are trusted for both, and for `check` also the
   report (the step from an accepted item to a printed ACCEPTED line, and the exit code). What is proved about the exit code of
   `verify` is [below](#the-command-verify). Lean's own kernel may refuse a file that this program accepts ([below](#the-bytes-of-a-file)).
3. **How its answers compare with those of checker 0.6.0, con-leche and nanoda is measured, not proved**, and only on the comparison
   sets described under *What was measured*.
4. **There is no completeness result**: the core may reject or decline what Lean accepts. Mutual and nested inductive blocks, and every axiom but Lean's three, are declined (by `check`, also these, the quotient constants and opaque constants). Other
   cases we know of are listed [below](#valid-files-that-get-no-yes); the list may not be complete.
5. **It can be slow, and a file made to be awkward may still take long or be declined; that is never a yes** ([what a run costs](#what-a-run-costs)).

## The command `verify`

`proved-core verify FILE` compares the file with what the exporter would write ([below](#the-bytes-of-a-file)), checks its declarations with the same core as `check`, and looks at the universe levels. Starting from every constant at level values 0,
it follows every constant that a statement, value, proof or recursor rule uses, at the level values it is used at. If the proved core accepts every
declaration and `verify` finds every sort met to be below 3, the bound is 3; if not, but below 4, it is 4; otherwise the answer is no. The answer is yes, at that bound, if the comparison of the file and the test of [the names that Lean's kernel knows](#the-bytes-of-a-file) pass too. It is a no when the core runs
out of its work budget. The search through the levels has a budget too, 20,000,000 steps for the file (`defaultLevelBudget`): when it runs out, the answer is that the bound is not decided, which is a no.

What a yes means is proved in Lean, for every file. In short, for a plain file:

> If `proved-core verify` says yes to a file, its proofs follow con-leche's rules for Lean, its declarations have a
> model in Mathlib's set theory at a limited range of level values, and none of its theorems states `∀ p : Prop, p`, an
> inductive type of the file that has no constructor, or one of certain false equations, such as
> `Nat.zero = Nat.succ Nat.zero` with Lean's own `Nat` and `Eq`. Lean proves this of the checking function; that the
> compiled program computes it, and that the file is read right, is trusted. This short form leaves out which level values and which equations are meant, what is said of
> proofs that are not in the file, and what the model rests on.

The full statement, and what a yes does not say, is on the
[progress page](../docs/progress.md#one-theorem-for-every-file); the theorem (`verify_yes`, for files without opaque constants) and its clauses are in
[`bounded-fragment/`](../bounded-fragment/README.md#every-file). It is about declarations; where the text above says that the file is read right is trusted, it is of the releases before 0.18.0. Now this theorem is one part of a statement about the bytes of the file ([next section](#the-bytes-of-a-file)).

Twenty-four more theorems, in `ProvedCoreTests/EveryFileCommand.lean`, tie the command to the functions that the theorems are about. The command's definition gives the bytes of the file to `verifyBytes`. Its exit code is 0 only for a yes of that function, of one of the two kinds, whatever was read, and otherwise 1, 2 or 3. A file gets one kind of yes at most, and the first line says which. And of a yes
the lines that begin `bound:`, `axioms:`, `quotient constants:` and `theorem:` are proved to be the right ones, as they are before each line is escaped and printed; and that the line `opaque constants:` is there if the file has some, with names from its records. All of this is about the Lean definitions; that the compiled program computes them is trusted, and so are the escaping, the printing and the reading of the arguments.

After a yes the program makes two tests more, on which the yes does not depend, and gives each a line. The line that begins `with the widest cover:` says that no other accepted reading of the file covers more level values ([below](#how-projections-are-written-out)). The other says that the file declares none of the fourteen operations that Lean's kernel computes by name, or names those it declares and says of all together whether they are shown to give the right values ([below](#the-operations-that-leans-kernel-computes)).

The answer names the bound, the number of theorems, the last declaration read, the file's types without constructors and the types with the
shape of Lean's `Eq` (found by shape, not by name). `--list` prints every theorem's name. The export format has no end mark, so a file cut off at the
end of a line reads as a complete shorter one: compare these with what was exported. `verify` refuses an empty file and one without a header, and declines
one whose header does not state format version 3.1.0 in its place. A file with an axiom that is not one of Lean's three is declined.

A no says nothing about the file.

For a file with opaque constants `verify` asks `checkFileH`; otherwise `checkFile` for a plain file, one with neither an axiom nor a quotient constant, and `checkFileA` for any other. The compiled program looks for the levels faster than these are written, and Lean proves the answers equal: for `checkFile` by `checkFile_eq`, for the other two by `firstBound_eq`.

## The bytes of a file

Since version 0.12.0 (published first as 0.14.3) `verify` answers for the bytes of the file: `verifyBytes`, in `VerifyBytes.lean`. A yes means that four things were found.

1. **The bytes are what lean4export writes** for a header and a list of records, and each record stands after those it speaks of. `ExportFile.lean` describes how a file is written. The program writes the records it found back and compares every byte.
2. **The records say the declarations that were checked.** `ExportFile.lean` describes that too. Each declaration is made from its record together with a proof that the record says it.
3. **The check says yes to these declarations**: by con-leche's rules (`checkFile`; or `checkFileA` for a file with an axiom or a quotient constant; or, with axioms or without, `checkFileH` for a file with an opaque constant), or in a second look with structure eta (`checkEta`).
4. **The constants that Lean's kernel knows by name are Lean's own** (`KernelNames.lean`). Lean's kernel computes `Nat.succ` and fourteen operations by their names, whatever the file declares under them, and compares `Bool.true` by the name alone. So each of these and `Nat.zero`, if the file declares it, has to be the same as in the library of
   Lean 4.34.1 or of 4.36.0, with all it is made of (of a theorem among these, its statement); and for a number or a string in the file, so do the constants that it is made of. No constant may be called `_nested`, or have a name that begins with `_nested.`.
   What is proved of the values that these operations give, for a file that passes a further test: [below](#the-operations-that-leans-kernel-computes).

There are two kinds of yes, and the first line of the answer says which. What a yes by con-leche's rules implies is `verifyBytes_means`, proved in [`bounded-fragment/`](../bounded-fragment/README.md#the-bytes-of-a-file). After some declines `verify` checks the declarations again, with structure eta added for definitions and theorems ([when](#two-kinds-of-yes)). What a yes of that second kind implies is another theorem, `verifyBytes_means_eta`. The full statement in words, and what is still trusted, is on the [progress page](../docs/progress.md#a-yes-is-about-the-bytes-of-the-file).
What becomes of a wrong choice of the code that finds the records and writes the projections, choice by choice, is on [a page of its own](../docs/what-a-yes-rests-on.md#what-unproved-code-chooses).

- **A file has to be written as lean4export writes it**, format 3.1.0. One that is not gets no yes. When the final comparison fails, `verify` reports the first differing line or a record out of order. [`as_exporter.py`](../tools/verify-bytes/README.md) can rewrite many such files. `check` does not ask for this.
- **The two texts of Lean's library** (`LeansLibrary_4_34_1.lean`, `LeansLibrary_4_36_0.lean`) are export files, written out in Lean. They are part of the statement: that they are from Lean's library is trusted. `make_basis.py`, in the same directory as `as_exporter.py`, makes them again from two exports.
- **A yes does not say that Lean's own kernel would accept the file**, each statement and each proof. Two terms that Lean tells apart can be one here, since projections are written out before the proofs are checked, or since two universe levels are equal at all values; and Lean's kernel refuses numbers past some size.
  The ways we know of are in [a table](../docs/what-a-yes-rests-on.md#what-leans-kernel-does-by-itself), and [`verify-tests/`](../verify-tests/README.md#files-that-leanchecker-refuses) has examples.
- **Nor that the file is complete.** The format has no end mark.

## Two kinds of yes

Since version 0.15.0 `verify` looks at some files a second time, with a rule that con-leche's fragment does not have: **structure eta**, a value of a structure is its constructor at its fields.

- **When.** Con-leche's rules did not settle the file; no declaration was rejected; and what was declined, up to the first declined definition, came to a place where the rule would have been asked. (After a declined definition any later declaration may pass.) A file that has a yes by con-leche's rules is not looked at again.
- **What is told apart.** The answer begins `ACCEPTED: yes, with structure eta: all`, where the other kind begins `ACCEPTED: all`. A line that begins `with structure eta: declined without the rule within this budget` names, in quotes, the definitions and theorems that were declined by con-leche's rules within the work budget and accepted with the rule. **The exit code is 0 for both kinds.**
- **What it means** is `verifyBytes_means_eta`. The full statement in words, the rule, where it is narrower than Lean's, and what it brings are on the [progress page](../docs/progress.md#a-second-kind-of-yes-structure-eta). Inductive types are checked by con-leche's rules alone in both looks.
- **`check` has no second look.**

In the code the rules stand once, with a switch (`Switch/Rules.lean`): with the switch off they are con-leche's, which is proved, and the theorems about a yes of the first kind are about these.

## Opaque constants

Since version 0.18.0 `verify` takes a file with opaque constants. `opaque c : T := v` is checked as a definition is, and then stored as an axiom is, without its value (`HiddenFile.lean`). That what is accepted so is accepted with the value there too is proved (`Hidden.lean`), so the theorems about a yes hold.

- **What it means** is told in two theorems, always together. In `verifyBytes_means` each opaque constant is a definition: in the model it has the value that the file gives it. `verifyBytes_hides` says that every later declaration passes the rules without that value. For a yes with structure eta they are `verifyBytes_means_eta` and `verifyBytes_hides_eta`. The statement in words, its limits, and which older theorems changed are on the [progress page](../docs/progress.md#opaque-constants).
- **The answer** has the line `opaque constants:`, with their number and the names of the first twenty.
- **What gets a no**, beside what a definition would get one for: an opaque constant marked unsafe; and a file that declares opaque one of the constants of the two parts of Lean's library that a yes compares with (`OpaqueNames.lean`).
- **Lean's kernel can refuse a file with a yes** in which `semiOutParam`, `optParam` or `autoParam` is opaque ([row 14](../docs/what-a-yes-rests-on.md#what-leans-kernel-does-by-itself)). We have made one such file.
- **`check` declines every file with an opaque constant.**

## How projections are written out

A file does not say how a projection `s.k` is to be written as a term of con-leche's fragment. The bound of a yes and the level values that it covers are counted on the terms that the reader writes. After a yes `widestCover` asks of each projection whether it is written with a type that the test finds itself for the structure's term, and with levels for the fields that are at most the structure's, all 0 unless its recursor goes into every sort. If so, the theorem `verifyBytes_bound` says that no other accepted reading of the same bytes covers more. The statement, what *accepted* asks of a reading, and what the statement does not say, are on the [progress page](../docs/progress.md#what-a-yes-covers-and-how-projections-are-written-out).
If the test does not pass, or runs out of its budget, the line says that it could not show this, and names a declaration; the yes stands.

## The operations that Lean's kernel computes

Lean's kernel computes fourteen operations on numbers by their names, with its own arithmetic. `KernelOps.lean` is about the definitions that a file has under these names. Its theorem `verifyBytes_operations` has two hypotheses: that `verifyBytes` says yes to the file, and that a second test, `operationsCompute`, says yes to its declarations. Then each of the fourteen that the file declares gives, by con-leche's rules and at all numbers, the value of Lean's function of that name.
The full statement, why there is a second test, and what is not covered are on the [progress page](../docs/progress.md#the-arithmetic-of-leans-kernel). Since version 0.16.0 `verify` runs the second test after a yes, of either kind. (`numbers-pieces-tests` runs it too, [*Building and running*](#building-and-running).) That the compiled programs compute the two functions is trusted. In version 0.18.0 the text of `verifyBytes_operations` changed, and by itself it is weaker; `verifyBytes_operations_noneOpaque` has the older text, for a file without opaque constants ([what changed](../docs/progress.md#the-arithmetic-of-leans-kernel)).

## Axioms and quotient constants

Since version 0.11.0 `verify` takes a file with these, each when it is Lean's own:

| In the file | What it has to be | Before it in the file, and Lean's own |
|---|---|---|
| `propext` | `∀ {a b : Prop}, (a ↔ b) → a = b` | `Iff` and `Eq` |
| `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`: four records, one after the other, in this order or with the last two exchanged | Lean's names, level parameters and types | `Eq` |
| `Quot.sound` | `∀ {α : Sort u} {r : α → α → Prop} {a b : α}, r a b → Quot.mk r a = Quot.mk r b` | the four |
| `Classical.choice` | `{α : Sort u} → Nonempty α → α` | `Nonempty` |

An inductive type is Lean's own when its type, its constructors and its recursor are, compared with texts written out in
[`bounded-fragment/`](../bounded-fragment/README.md#files-with-leans-own-axioms). Its level parameters may have any names; those of the constants in the table must be called `u` and `v`.

The yes names the axioms and the quotient constants. What it means is proved for every file without [opaque constants](../docs/progress.md#opaque-constants) (`verifyWith_yes`), and for those with them by `verifyBytes_means`: the full statement is on the [progress page](../docs/progress.md#files-with-leans-own-axioms).

- **How `Quot.lift` computes.** The core stores it as a definition over a recursor of ours whose rule fires on `Quot.mk`. So `Quot.lift f h (Quot.mk r a)` reduces to `f a` by the rules the core had.
- **Two names are kept.** This recursor, and a constant that has the statement of `Quot.sound` for its type, are stored beside Lean's four. A file with an axiom or a quotient constant that declares or uses one of the two names is declined.
- **What gets a no.** An axiom of another name, such as `sorryAx`, or one marked unsafe, is declined before the core starts, and so are quotient records that are not the four in one of the two orders. An axiom with another statement, or over another constant, is declined. One
  declared twice, or before what it speaks of, is rejected.
- **`check` declines every file with an axiom or a quotient constant**, as before.

## What changed from version 0.18.0 to version 0.19.0

The search for derivations, and nothing that a yes means. Each step still comes with its derivation by the same rules, and the theorems about a yes have the texts they had. Three things had kept many proofs of [Lean's own library](../docs/progress.md#leans-own-library) out of the work budget:

- **One term, typed again in every context.** An answer was kept for the context it was asked in, down to the outermost variable of the term. An unused variable inside that part of the context could make the same term a new question. Now the core can ask it, and keep the answer, in the part of the context that it depends on (`Thin.lean`). That the answer holds in the whole context too is a theorem (`RenameRules.lean`).
- **Proofs unfolded before they were compared as proofs.** Two proofs of one proposition are equal by proof irrelevance, whatever they are. The core asked that last, and in some places not at all. Now it can ask it early, after a look whether the terms seem to be proofs (`Guess.lean`; no derivation rests on that look). It also remembers some comparisons that failed.
- **Numbers taken apart one by one.** What is left of a number when another is taken off can now be found by how the two are written, by theorems (`Numbers/Drop.lean`, `NumDrop.lean`). And the core computes with `Nat.div`, `Nat.mod`, `Nat.gcd` and the bit operations now, in a file whose definitions are the ones that the theorems are about, where it had unfolded them; the theorems for that were there since version 0.14.4.

With this more theorems of large files get a yes at the same budget. Some declarations take more steps than before, and we know of files that lost their yes ([below](#known-limits)). What we measured: [progress page](../docs/progress.md#leans-own-library).

### Known limits

**We know of two valid files that version 0.18.0 accepts at the usual budget and this one declines**, and of a third that needs a larger budget than before. There may be more. All three were asked of `proved-core check`, which has no second look with structure eta. con-leche and nanoda accept them. We made them by hand, after reading the code for such cases, and we do not know that Lean ever writes a file of these shapes:

- a comparison with a term that looks like what reduction leaves of a power and is none, over a chain of 9,000 definitions: too deep, at every budget we tried, up to 1,000,000,000 steps. With a chain of 100 it has its yes;
- 101 pairs of sums in one statement, each with a side that is a tree of a million additions: out of the usual budget, a yes at twice that. With 20 pairs it has its yes;
- 64 uses of one argument whose type is some 3,100 applications deep: a yes at the usual budget, but none at 300,000 steps, where version 0.18.0 has one at 20,000.

**Four more valid files that neither version accepts** at the usual budget: a power whose exponent is written with 900 `Nat.succ`; `x ^ 0 * x = x ^ 1` for a number `x` made of 400 sums that share their parts; three `Nat.succ` taken off `2 ^ 1000 - 97`; and 64 pairs of proofs of a proposition with a universe level that is a tree of 20 million nodes. nanoda accepts the first three; the fourth was not given to it.

## What changed from version 0.7.6 to version 0.9.3

Version 0.7.6 was the last one published before 0.9.3. The core was rebuilt so that it can check large files. The statements of the theorems about a run did not change; what "accepted" means in them is
acceptance by this core.

- **It remembers.** While it checks a declaration, it keeps types, reductions and pairs of terms found equal, and can use them again. Each is kept with its derivation by con-leche's rules, and cannot be
  kept without one (`Memo.lean`). Some small terms are not kept.
- **It computes with whole numbers.** Theorems about numbers of every size say that `Nat.ble`, `Nat.beq`, `Nat.add`, `Nat.mul`, `Nat.sub`, `Nat.pred` and `Nat.pow` give, by con-leche's own rules, what ordinary
  arithmetic gives (`Numbers/`). They assume some facts about the file's `Nat` and the operation, and the core checks these facts before it uses them (`NumEnv.check`). Where one fails, the ordinary rules decide.
- **It uses η for functions** (`DefEq.eta`), a rule that con-leche's fragment has and the older core did not use.
- **The reader takes string literals, and more projections** ([below](#string-literals-and-projections)).
- **Three kinds of valid file are no longer rejected.** A file with a projection out of a recursive structure can be accepted now. A block with an annotation in a binder of a field's own type is
  declined instead of rejected, and so is one whose constructor takes a function from a type that may be too large ([below](#valid-files-that-get-no-yes)).

## What changed from version 0.4.1 to version 0.7.0

*This section describes version 0.7.0. It holds of the later versions too, but for what the section above changes.*

Version 0.4.1 was the last one published before 0.7.0. Four parts of Lean were added:

- **K-like reduction.** A recursor with the K flag (that of `Eq`, for example) reduces when
  its argument's type is the constructor's, by the fragment's rule `Red.iotaK`.
- **Binder annotations in recursors.** Lean removes `outParam`, `semiOutParam`, `optParam`
  and `autoParam` from binder types when it writes a recursor. The generated recursor is now
  compared after the same removal, and each annotation removed must be stored as the
  identity function.
- **Function-valued recursive fields** (reflexive fields), such as a field of type
  `Nat → T` in the type `T`. The fragment's condition `IndOk` already covered them.
- **Number literals**, read as terms ([below](#number-literals)).

K-like reduction and reflexive fields need no theorem of their own: they are steps of the core
that return derivations by con-leche's rules, so the existing theorems cover files that
use them.

**`BlockMatches` changed its meaning.** The published theorems `run_accepts`, `run_model` and
`run_blocks_faithful` name this predicate. Their text did not change; what they say did:

- *Before*: the file's records for an inductive block equal the block the fragment
  generates, on the fields `BlockMatches` names.
- *Now*: the same, except that the recursor's type and the right-hand sides of its rules are
  compared after Lean's binder annotations are removed from the generated ones, at the places
  where Lean's kernel removes them. In a file accepted in full there is one exception: the
  binders inside the induction hypothesis of a function-valued recursive field, where Lean
  removes them and this core does not. (Taken alone, the comparison also differs from Lean
  where an annotation carries no level argument or several: Lean ignores their number, this core
  asks for exactly one. In a file accepted in full that cannot happen.)
- For a block from which nothing is removed the two are the same (`BlockMatches_iff_exact`,
  proved; the old definition is kept as `BlockMatchesExact`).
- What is stored, and what a model is a model of, is the generated block. That each removed
  annotation is stored as the identity is a separate theorem (`run_blocks_annotations`).
  That the file's own recursor type equals the stored one, up to unfolding the identity, is
  argued, not proved.

**A new reason to decline.** Lean's kernel removes the four annotations by name, and in more
places than a comparison of the block's text can see. A file that declares one of the four
names as anything but the plain identity function is therefore never accepted. Before this
rule, official Lean 4.36.0 refused test files that version 0.6.3 of this core (not published),
checker 0.5.3, con-leche at `4d39834` and nanoda at `0da9f98` accepted. Lean's maintainers do
not treat this as a defect of the kernel, which assumes the official prelude
([lean4 issue 15704](https://github.com/leanprover/lean4/issues/15704)). We found no false statement accepted
this way: the model theorem covers what this core stores.

### Number literals

*The guard described here is that of `check`. `verify` asks something else since version 0.14.0, with a proof: that `Nat`, and every operation that Lean's kernel computes and the file declares, are Lean's own ([above](#the-bytes-of-a-file)). And that the term written for a number has its value in the model is proved for a file with a yes (`FileLiterals`).*

A literal up to 256 is read as `Nat.succ` applied that many times to `Nat.zero`; a larger one
as `Nat.add (Nat.mul 257 q) r`.

- *Proved*: this term denotes the number, when the four names mean zero, successor, addition
  and multiplication (`natDenote_natLitTerm`).
- *Not proved*: that the file's constants of those names mean that. Without a guard, a crafted
  file with `Nat.add := fun x y => x` made `(1000 : Nat) = 0` provable by the core.
- *The guard*: a file with any number literal is accepted only if its `Nat`, and each of 16
  listed `Nat` operations that it declares, have, once read, the same text as Lean 4.34.1's own
  definitions, with everything they use. The texts are compared once the projection rewrite
  has succeeded (a file on which it fails is never accepted), and a file that differs is
  declined whole. The text
  leaves out binder names and kinds and has literals and projections already rewritten, so
  two different files can have the same text.
- *What it costs*: seven of the 16 (`Nat.gcd`, `Nat.land`, `Nat.lor`, `Nat.xor`,
  `Nat.shiftLeft`, `Nat.shiftRight`, `Nat.log2`) have no recorded text, so a file with a
  literal that declares one is never accepted. The text can also change with the Lean version. The order of the
  file's declarations does not matter since version 0.9.1. Separately, a literal above 256 is declined
  unless `Nat.add` and `Nat.mul` are declared before the declaration it is in. A decline is never a wrong answer, but the
  supported part is narrow.
- *What it does not check*: the recorded texts were made from two of this project's own
  exports: the `String`-kept file, and the slice of all 28 propositions of ✱9 (`String`
  swapped for `Nat`) that the ✱9 file is cut from. So on those files the guard compares Lean's
  text with itself. There it rests on where the
  exports came from. That Lean 4.34.1's definitions compute what their names say is a fact
  about Lean's library, not proved here.
- A file with no literal is not checked against these texts. If it defines a `Nat` operation
  in another way, `check` judges it by the file's definition, while official Lean and
  nanoda compute by name, so verdicts can differ. `own-nat-add.ndjson` in [`verify-tests/`](../verify-tests/README.md) is such a file; `verify` declines it.

The guard is part of the reader: executable code, outside the proofs.

### String literals and projections

*As for numbers, the guard for strings is that of `check`. For `verify`, [milestone EF5](../docs/progress.md#a-yes-is-about-the-bytes-of-the-file) proves the literal values and, at covered levels in the specified declaration parts, the field value or that the term is a proof. (`FileLiterals`, `FileProjections`)*

- **A string literal** is read as what Lean's kernel unfolds it to: `String.ofList` of the list of its characters, each `Char.ofNat` of its code, the code written as a number literal is.
  - *Proved*: this term stands for the string, when those names mean what they say (`strDenote_shared`).
  - *Not proved*: that the file's constants of those names mean that. *The guard*: a file with a string literal is accepted only if its `String.ofList`, `Char.ofNat` and `List`, with everything they use, have the recorded text of
    Lean 4.34.1's (`StrPin.lean`; of a theorem its name, level parameters and statement only: its proof is not compared, but the core checks it), and only if the five constants that a literal is read with (`strLitNames`) are declared before the first declaration that uses one. The guard for numbers applies too. Such a file is declined otherwise.
  - A long literal makes a deep term, and the core has a bound on depth ([below](#what-a-run-costs)).
- **A projection** `s.i` is rewritten as an application of the structure's recursor, since con-leche's fragment has no projections (`Rewrite.lean`). The core checks the term that comes out. *For `check`, that this term means the projection is not proved.*

con-leche and nanoda read a file with readers of their own. That they accept it too says something about the file, and nothing about how the reader of `check` reads it.

## What is proved

For any declaration list, every definition, theorem and
inductive block this core marks accepted satisfies con-leche's `DefOk`, `ThmOk` or `IndOk`
against the declarations before it, at every level oracle
(any correct way to decide when two universe levels are equal or ordered). An accepted block is stored as
the block the fragment generates from the specification read off the file's records, and
the records are proved to agree with the generated constants on the fields `BlockMatches`
names (below), not on every field, and for the recursor only after Lean's binder
annotations are removed from the generated one. When the file has declarations only, as every file that `check` accepts, and each is accepted, the whole list
passes con-leche's `Checks`, and so has a model in any `V` with `IndLib V`; see condition 1.

`DefOk`, `ThmOk`, `IndOk`, `Checks`, `IndLib`, the ι rules and the theorem that gives the
model (`Fragment.model_exists`) are con-leche's, in its `whitepaper/Fragment/`, imported
unchanged at commit `4d39834`; what they say is in
[con-leche's own documents](https://github.com/leanprover/con-leche/tree/4d3983423b57b7aa127118e1677517e5b40b959e/whitepaper),
not restated here.

The Lean names:

| Lean name | In words |
|---|---|
| `ProvedCore.accepted_thm_ok`, `ProvedCore.accepted_defn_ok` | a theorem (or definition) the run accepted satisfies the fragment's `ThmOk` (or `DefOk`), with its value stored for a definition, in the environment the declarations before it leave, at every level oracle |
| `ProvedCore.accepted_block_ok` | an inductive block the run accepted has a specification read off its records (`specOfE` succeeds), the records agree with the generated constants on the fields `BlockMatches` names, and the specification satisfies the fragment's `IndOk` in the environment the declarations before it leave, at every level oracle |
| `ProvedCore.BlockMatches` | what "agree" means: one type record and one recursor record; the type record's name, level parameters, type and constructor list; each constructor record's level parameters and type; the recursor record's name, level parameters, type, K flag and rules, its type and its rules' right-hand sides compared after Lean's binder annotations are removed from the generated ones. The type record's `numIndices` is not compared, and the export's `isRec` flag is dropped by the reader |
| `ProvedCore.run_checksH` | the declarations the run stands for pass this development's own relation `ChecksH`: the fragment's check for every definition, theorem and block, and for each assumption (a declined declaration) a fresh name and a type in scope. It holds of every run, one that declines everything included; the three rows above are what tie one accepted item to its judgement |
| `ProvedCore.run_blocks_faithful` | if every declaration the run handled was accepted, every inductive block of the input has a specification read off its records and agrees with the generated block on `BlockMatches`'s fields, so none is dropped |
| `ProvedCore.BlockMatches_iff_exact` | for a block from which no annotation is removed, `BlockMatches` holds exactly when `BlockMatchesExact` does, the definition published through version 0.4.1 |
| `ProvedCore.run_blocks_annotations` | if every declaration the run handled was accepted, every annotation removed in the comparison of a block is stored, by the declarations before that block, as the identity on its type argument |
| `ProvedCore.natDenote_natLitTerm` | the term a number literal is read as denotes that number, when `Nat.zero`, `Nat.succ`, `Nat.add` and `Nat.mul` mean zero, successor, addition and multiplication |
| `ProvedCore.run_accepts`, `ProvedCore.run_checks` | if every declaration the run handled was accepted (no decline, no reject), the whole input, each block read as the fragment's `Decl.ind` of its specification, passes the fragment's own `Checks` from the empty environment |
| `ProvedCore.run_model` | ... and its constants have a model in any `V` with `[IndLib V]`, through the fragment's `model_exists`, at a level oracle defined in this development by classical logic (`classicalOracle`). No instance of `IndLib` is supplied |
| `ProvedCore.IndModel.indLibOfUnivLib`, `indLibOfUnivLib_toUnivLib` | an instance of the fragment's `IndLib V` built from any instance of its `UnivLib V`, using only the `UnivLib` interface; its underlying `UnivLib` is the given one, by `rfl` |
| `ProvedCore.IndModel.univLibOfSetTheory` | an instance of the fragment's `UnivLib V` built from any instance of con-leche's `ConLeche.SetTheory V`, with the universes con-leche's tower `tg` and the membership con-leche's |
| `ProvedCore.IndModel.run_model_of_univLib`, `run_model_of_setTheory` | `run_model` with `[IndLib V]` replaced by `[UnivLib V]`, or by `[ConLeche.SetTheory V]`; the conclusion is `run_model`'s. Conditional: no instance of either is supplied |
| `ProvedCore.IndModel.univ_not_mem_self`, `univ_injective` | in any instance of the fragment's `SetLib`, no universe is a member of itself and the universes are pairwise distinct |
| `ProvedCore.IndModel.run_model_of_omegaInaccessibles` (package `bridge-mathlib/`) | `run_model_of_setTheory` at Mathlib's `ZFSet`, with the set-theory instance that con-leche's bridge package builds from the hypothesis `ConLecheBridge.OmegaInaccessibles` (a strictly increasing sequence of inaccessible cardinals indexed by the natural numbers). Conditional on that hypothesis |
| `ProvedCore.run_model_solution` | with assumptions: given `[IndLib V]`, a list of declarations that passes the fragment's `Checks` and justifies every assumption (the fragment's `Justified`), the stored constants have a model in `V`, through the fragment's `solution_model_exists`. This project has built no such list for any file |
| `ProvedCore.derRed_iotaSlot`, `ProvedCore.derRed_iotaStrict` | from the premises the caller has checked, a recursor applied to its arguments, with the major premise reducing to a constructor application, reduces by the fragment's rule to the stored rule's right-hand side instantiated at the recursor's universe levels and applied to the parameters, motives, minor premises and the constructor's fields |
| `ProvedCore.Tm.toExpr_inj` | the core's own terms map one-to-one to con-leche's; every derivation is about con-leche's |
| `ProvedCore.Weaken.infer_append` and its siblings | a derivation by the fragment's rules keeps holding when the context gets more outer variables |
| `ProvedCore.Numbers.ble_red`, `beq_red`, `add_num`, `mul_num`, `sub_num`, `pred_num`, `pow_num` | in an environment that has the facts which `NumEnv.check` tests (for a definition: its level parameters and its body): for all terms that stand for the numbers m and n, the operation gives, by the fragment's rules, the result of ordinary arithmetic |
| `ProvedCore.Numbers.natDiv_num`, `natMod_num`, `natGcd_num`, `natShiftLeft_num`, `natShiftRight_num`, `natLand_num`, `natLor_num`, `natXor_num` | the same for eight more operations, in an environment that has the facts which the tests in `Numbers/Pieces/Check.lean` look for. Since version 0.19.0 the core computes with these too |
| `ProvedCore.verifyBytes_operations` | of a file to which `verifyBytes` says yes and whose declarations pass the test `operationsCompute`: each of the fourteen operations that it declares gives the value of Lean's function of that name ([above](#the-operations-that-leans-kernel-computes)) |
| `ProvedCore.strDenote_shared` | the term a string literal is read as stands for that string, when `String.ofList`, `Char.ofNat`, `List.cons`, `List.nil` and the names of number literals mean what they say |
| `ProvedCore.ExportFile.File.bytes_injective` | no two export files are written as the same bytes |
| `ProvedCore.verifyBytes_found` | what a yes of `verifyBytes` found: the four things [above](#the-bytes-of-a-file) |
| `ProvedCore.checkFile_eq` | the faster form of `checkFile` that the program runs equals `checkFile`, which the theorem for every file is about |
| `ProvedCore.checkFileA_bound_decls`, `firstBound_eq` | for declarations alone `checkFileA` has the answer of `checkFile`; and the search for the bound that the program runs in it, and in `checkFileH`, equals the one in their definitions |
| `ProvedCore.Level.le_sound`, `eq_sound`, and `ProvedCore.LevelFacts.leD_sound` and its siblings | the older program's level procedure, copied into `ProvedCore/LevelDefs.lean`, answers `true` only when the comparison holds at every valuation; a positive answer of the capped forms checker 0.3.2 uses implies the uncapped procedure's `true`; a pair above the cap returns `none` ("unknown"); list equality returns `some false` for a known mismatch; the Boolean forms map `none` to `false`; none of these carries anything |

**What is trusted, outside every theorem.** For `verify`: the list on the [progress page](../docs/progress.md#a-yes-is-about-the-bytes-of-the-file). For `check`: the reader (the code of the vendored copy of the older program
that turns the file into declarations, and this package's layer around it: `Reader.lean`, `ReaderScan.lean` and `Rewrite.lean`, which read the literals, hold the guards above and
rewrite the projections, so that what the core checks is the rewritten declaration); the projection judge (plain code that can only
reject or decline); and the report and the escape of names. For both: Lean's compiled code and
runtime, since the theorems are about the logical `run`, not the executable. The last includes three things that are there for speed: values that Lean stores with a term when it is made (`computed_field`);
two ways to look at an object's address (`withPtrEq`, `withPtrAddr`), each used only where Lean has a proof that the address cannot change the answer; and that the compiler puts one function of ours in the
place of another, which it does only by a theorem that the two are equal (`csimp`: `checkFile_eq`, `firstBound_eq`, `distinct_eq`, `File.bytes_eq`, `go_eq`, `goA_eq` and `goH_eq`).

**What is not covered**: mutual blocks (the fragment has no rule for them), nested blocks, axioms other than Lean's three (and by `check` these, the quotient constants and opaque constants too),
the fragment's other ι rules (in the fragment, not
used here), structure η in `check` and in the check of an inductive type, the reader and the report of `check`, and completeness. Not every record
field is compared (see `BlockMatches` above): an altered copy of the subject whose type
record declares 0 indices and `isRec` false is accepted by this core and by the older program.

## Why the assumption is not removed

Version 0.4.0 replaces the model statement's assumption; it does not remove it. A written
argument says it cannot be removed as con-leche's interface states it. **That argument is
prose: it was reviewed, and no machine checked it.** In outline:

- The fragment's `UnivLib` asks for an infinite chain of universes, each a member of the
  next and each, from `univ 1` on, closed under pairing, union, power set and images. From one instance,
  Lean could prove, for every k at once, that ZFC with k inaccessible cardinals is
  consistent.
- **Premise 1:** Lean 4 is consistent. **Premise 2:** for each bound c on universe levels
  there is a finite k such that T, ZFC with k inaccessible cardinals, proves the
  consistency of Lean restricted to levels 0 to c, and Peano arithmetic proves that if T
  is consistent then so is Lean restricted to levels 0 to c. Mario
  Carneiro's *The Type Theory of Lean* (2019) establishes this for the Lean 3-era theory it
  treats. Lean 4's kernel has features that work does not cover, so for Lean 4 this is
  assumed here, not cited.
- Under both premises, by Gödel's second incompleteness theorem, no Lean proof without
  `sorry` or a new axiom shows `UnivLib V`, `IndLib V` or `ConLeche.SetTheory V` inhabited
  for any `V`, or proves `ConLecheBridge.OmegaInaccessibles`.

Its limits:

- It concerns the infinite chain only. It gives no obstruction to a chain of fixed finite
  length, and at the level valuations listed by its level census the first subject's sorts are
  at levels 0 to 2 (the bounded model below uses the stages `univ 0` to `univ 3`). con-leche's README says of
  such chains: "For every concrete `k` we can prove their existence in lean without
  further assumptions, just not for all `k`." Bounded versions of the fragment's three
  classes, with instances for the bounds 3 and 4, are in
  [`bounded-chain/`](../bounded-chain/README.md). Over them,
  [`bounded-fragment/`](../bounded-fragment/README.md) proves models of the first subject and
  of two more files in `ZFSet.{3}`, given their acceptance by this proved core, at listed level valuations
  ([`kernel-acceptance/`](../kernel-acceptance/README.md) proves them without assuming that acceptance; the limit
  on level values stays). By themselves those models do not exclude a false equation such as `0 = 1` in a file ([why](../docs/progress.md#what-the-older-theorems-leave-open));
  this directory's own model statement is unchanged and still assumes an instance of
  con-leche's unbounded classes.
- ω inaccessible cardinals are sufficient for the Mathlib form. That they are necessary is
  not shown.
- Whether Lean can refute these hypotheses is argued only for one statement (that some
  `V` in the lowest universe carries a `UnivLib` instance), under further large-cardinal
  assumptions and Lean's soundness in Carneiro's model (established for the Lean 3-era
  theory, assumed for Lean 4), and not for `ConLeche.SetTheory` or `OmegaInaccessibles`.

Two pieces of the argument are machine-checked: `univ_not_mem_self` and `univ_injective`.

**Which laws each field reaches.** `ProvedCoreTests/IndModelAudit.lean` walks the term of
each of the 54 fields of the composed instance `@indLibOfUnivLib V (univLibOfSetTheory V)`
(28 of `SetLib`, 18 of `UnivLib`, 8 of `IndLib`) and prints which laws of
`ConLeche.SetTheory` and which Lean axioms it reaches. Reaching is an upper bound: it does
not show that a field needs a law. In the run: 6 fields reach no law; 41 reach
the universe chain; 41 reach regularity, 34 of them only through con-leche's empty set; 4
reach infinity, through the chain; 41 reach `Classical.choice`, whose necessity was not
tested. The 8 `IndLib` fields are written against the `UnivLib` interface alone.

## What a run costs

**A file made to be awkward may still take long or be declined; that is never a yes.** Each new reading of this program has found one more file that takes longer than it should.

**The work budget** is 20,000,000 steps (`defaultBudget`), unless `--budget` says otherwise. Each declaration gets it twice: once for a first scan, which looks for the recursors of declined types, and once for
the check itself. When it runs out, the declaration is not accepted. The theorems hold for every budget. Some of the work is not charged to it, and there is no limit on the time for a file.

**Caps.** Going past one of these can make the answer a decline, whatever the budget:

| What | The cap | Its name in the code |
|---|---|---|
| the depth of a term | 3,000 | `termDepth`; in the reader's translation `depthBound` |
| the depth of recursion in checking and reduction | 8,000 | `fuel` |
| the digits of a number in the file, used or not, or the digits that a string starts with (strings inside the header's value aside) | 10,000 | `scanDigits` |
| the characters of a string literal that a declaration uses | 10,000 | `strLitMax` |
| in `verify`, the digits of a number, and the characters of a string, in the file | 10,000 | `numberMax`, `stringMax` |
| the bytes of a name that is used | 4,000 | `nameMax` |
| the bytes of all names together | four times the bytes of the file, plus 1,000,000 | `namesMax` |
| the steps of the reader's translation of the whole file, in which projections are rewritten | half of `--budget`: 10,000,000 at the usual one (before 0.14.3 always that many) | `rewriteBudgetFor` |
| of these, the steps for one projection, since version 0.17.0 | 10,000,000, whatever `--budget` says | `projectionMost` |
| the constructors of an inductive type | 1,000 | `ctorCap` |
| the fields of a constructor | 1,000 | `fieldCap` |
| the nodes in the parameters, indices and fields of an inductive type, counted as trees | 200,000 | `specNodeCap` |
| the different parameters in second arguments of `imax`, in one comparison of two levels | 16 | `splitCap` |

A literal that a declaration uses becomes a deep term, so it can meet the bound on depth first. In our tests a number of 1,100 digits and a string of 2,400 characters were accepted; a number of 4,000 digits and a string of 9,900 characters were declined.

*Measured* (`crafted-files`; one run of version 0.19.0, of the project's own copy, on a very busy machine; processor time of `check`). Of 675 files that this project makes to be hard or false, these are the nine that `check` took
longest over. No other took more than 9.95 s. The files are not published. (Release 0.23.0 of this repository had such a table for version 0.18.0, from a quieter machine: do not compare the times.)

| The file holds | Answer | Time |
|---|---|---|
| 190 constructors with 1,000 fields each, all sharing one type | declined | 53.3 s |
| four projections under each of 600 binders, each with a large type that no other shares | declined | 47.9 s |
| 2,500 constructors that share one large type | declined | 34.2 s |
| two proofs of a proposition with a very large universe level, met 64 times | accepted | 23.3 s |
| a sort at the maximum of 1,000 level parameters | accepted | 22.3 s |
| a theorem whose statement has 1,000,000 arrows | declined | 21.2 s |
| 64 different pairs of such proofs | declined | 19.8 s |
| the same, with a level a quarter as large | accepted | 14.3 s |
| a definition whose value is a type with 1,000,000 arrows | declined | 12.0 s |

**Four files on which `verify` was slow, and is not any more.** From version 0.12.0, whose `verify` answers for the bytes of the file, to version 0.14.3, four of these files took `verify` far longer than `check`. In version 0.14.4 they do not:

| The file holds | `verify` in version 0.14.3 | `verify` in version 0.14.4 |
|---|---|---|
| a universe level that is a tower of 40 maxima, each of one level with itself | stopped after 400 s | declined after 0.4 s |
| a constructor whose parameter has a type of 2^23 constants, stored in shared parts, with 10,000 levels each | rejected after 259 s | rejected after 2.6 s |
| 190 constructors with 1,000 fields each, all sharing one type | declined after 185 s, with 1,923 MB | declined after 28 s, with 148 MB |
| a `Nat.add` made of 18,000 definitions, each of the one before it | declined after 5.7 s | declined after 0.6 s |

These are processor times of one run of each file with each version, in one container, on a machine that had other work; the stopped run had the 400 s by the clock. On all 501 files that there were then the two versions print the same, for `check` and for `verify`, but for the first file of the table, where the older one did not end. That was the project's own copy.

There were two causes:

- **The names.** Version 0.14.3 compared the constants that Lean's kernel knows by name with Lean's own also in a file that the check had refused. Now this is done last, and only when everything else says yes. It still has no budget, so a file that the check accepts could still take long there; we have made none.
- **The copies.** For each declaration the program copied the lists of what came before it, and its table of constants. The lists are not copied any more, nor, since version 0.14.4 for a file without axioms and quotient constants and since version 0.15.0 for every file, the table. (In the second look, after a definition that needs structure eta, it still is.) On large files, such as those with the theorems of a whole release of the Principia formalization, we measured no gain in time.

**At a higher `--budget` the projections of a file may cost more, too.** Before version 0.17.0 five of our files, of 4 to 38 KB, used up that limit; two of them still do. On these the reader of version 0.17.0 spent 0.3 and 3.2 s at the usual budget, with 22 and 336 MB of memory, and 2.7 and 45 s at ten times it, with 22 MB and 3.6 GB.

For its yes with structure eta to the file with 70,318 theorems of [Lean's own library](../docs/progress.md#leans-own-library) `verify` used 5,493 MiB of memory and 2,362 s of processor time at the usual budget; for the same kind of yes to the one with 71,506, at ten times it, 6,421 MiB and 3,020 s. That is one run each, on machines that had other work, and in both files two notes of Lean's are written out first. How much version 0.18.0 used on the files of the Principia formalization is on the [progress page](../docs/progress.md#release-1600-of-the-principia-formalization).

**A large file may need more stack.** On a file of 249 MB from the Principia formalization `verify` used up the stack that Lean gives a program, and ended without an answer: `Stack overflow detected`, exit code 134. `ulimit -s unlimited` did not help. Set `LEAN_STACK_SIZE_KB`, for this one command:

```sh
LEAN_STACK_SIZE_KB=2000000 .lake/build/bin/proved-core verify --list FILE
```

On later files of the formalization 1,500,000 was enough for 273 MB, and 2,000,000 for 347 MB, where 1,500,000 was not. Our runs on Lean's own library (518 and more MB) had 8,000,000; less was not tried. For each file of `PM.WithoutRed` with a yes, up to 682 MB, 4,000,000 was enough. Do not set it in your shell or for `lake build`: with 8,000,000 in force, Lake could start no program on one of our machines.

**The reader remembers, since version 0.17.0.** To write out a projection the reader has to find the type of the term it is taken of. It used to work out the parts of that term again at each place, and in a projection of a projection of a projection these multiply. Now it keeps what it has worked out, and empties that memory between two projections when it has grown. For what it changed:

- We gave versions 0.16.0 and 0.17.0 the same files: 99 of this project, 514 crafted ones, two of the Principia formalization's release 13.0.0, and two cut from Lean's library. Wherever both read a file, the declarations are the same.
- It costs less of the limit on projections. The larger Principia file needed 75,226,143 steps of it and needs 7,660,962 now, so the reader takes it at the usual budget.
- **A file can lose a yes by it.** One projection may now cost 10,000,000 steps at most, whatever `--budget` says. So above the usual budget a file with a projection that costs more is declined, where version 0.16.0 had no limit for one projection alone. We know of no projection in Lean's library or in the Principia formalization that costs so much.

**Known, and not mended.** A declaration that holds two stored copies of one large universe level is slow: terms with the one and terms with the other are compared through both copies each time, and nothing is charged for it. A file of 1.2 MB made for it took `verify` of version 0.18.0 38 seconds of processor time, and that of version 0.16.0 62.

## Valid files that get no yes

**We know of no valid file that this program rejects** (exit code 1), where Lean accepts the file and con-leche too: none in the files described below. That is a statement about those files, not a theorem. A file that uses a constant
which it does not declare is rejected, also where con-leche has that constant built in.

These kinds of valid file are declined (exit code 2). The list may not be complete. It is made from the messages in the code, and from the reasons that the program gave for the 300 files that it declines among
those of the comparison [below](#what-was-measured) which con-leche's own list expects to be accepted, or which con-leche or nanoda accepted when run:

- what needs **structure η**, by `check`; and by `verify`, where our rule for it is [narrower than Lean's](../docs/progress.md#a-second-kind-of-yes-structure-eta): in the check of an inductive type, for a structure that is a proposition at some level values only and has a field that is data, or for one with more than 256 fields. By this rule Lean's kernel takes two values of a structure for the same when their fields are the same, so any two values of `Unit`, which has no fields, are the same. con-leche's fragment does not
  have the rule. In the Principia formalization's release 3.0.0 four theorems were declined for want of it, for `Unit`; in release 11.0.0 these four have other proofs and pass, and we put 13 other declines down to it ([progress page](../docs/progress.md#files-with-leans-own-axioms)); in release 12.0.0 one theorem was declined for it, and in release 13.0.0 we put three more declarations down to it; these four are accepted since version 0.15.0. A recursor applied to a value of such a type that is not written with the constructor can need it too;
- a comparison of two terms that comes down to whether they are proofs, where that depends on a universe parameter (as in the Lean Kernel Arena's test `106_unitEta2`, by `check`; `verify` gives that one a yes with structure eta);
- mutual and nested inductive types;
- by `check`, every opaque constant; by `verify`, one marked unsafe, and one of the constants of Lean's library that a yes compares with, declared opaque;
- an axiom other than `propext`, `Quot.sound` and `Classical.choice`; and one of these, or the quotient constants, in another form than Lean's exporter writes: with level parameters not called `u` and `v`, the four quotient records apart or in another order than
  the two that are taken, or beside a constant with one of the core's two names. (`check` declines every file with an axiom or a quotient constant.)
- a block with a field that is a function into the block's type and has an annotation such as `outParam` in a binder of its own, `(outParam Nat → W) → W`: Lean writes the recursor without the annotation, and con-leche's fragment generates it with;
- a block that is itself called `outParam`, `semiOutParam`, `optParam` or `autoParam`, a declaration of one of these names that is not the identity in Lean's own shape (with one level parameter), and a file that uses one so declared;
- a block whose constructor takes a function into the block's type from a type that may be too large for it, though the field is not (`P.{u} : Sort u`, `mk : (Two → P) → P`): the fragment asks this of every binder;
- an inductive type that has the right form only after computation. Its own type may be a function type only once a definition or a `let` in it is unfolded (`T : let X := Nat; X → Type`); a constructor's parameter
  may have the type former's domain only up to computation; or a field may have the type itself under a definition or a `let`, or as an argument of a definition. Lean computes there, and this core does not;
- by the code, an inductive type with a field that depends on an earlier recursive field. We have no test file for this one;
- by `verify`, a file that is not written byte for byte as lean4export 3.1.0 writes it; one that declares a constant that Lean's kernel knows by name, or has a number or a string, and in which the constants concerned differ from the library of Lean 4.34.1 and from that of 4.36.0; and one with a constant that is called `_nested`, or whose name begins with `_nested.`;
- by `check`, a file with a literal whose `Nat`, `Nat` operations or string functions do not have the recorded text of Lean 4.34.1's, or that declares one of the seven operations without a recorded text;
- by `check`, a file in which a declaration uses a number literal above 256 before `Nat.add` and `Nat.mul` are declared, or a string literal before the constants it is read with are;
- a file with a projection that the rewrite cannot build. The known case is a type that eliminates only into `Prop`, such as a structure in `Sort u`, with a field that is not shown to be a proposition;
- a file in which two different names are printed alike;
- what runs out of the work budget or exceeds one of the caps [above](#what-a-run-costs). A file that ran out of the work budget may pass with a larger `--budget`.

`verify` also says no to a file that reaches a sort at or above 4, and to one whose header does not state format version 3.1.0.

## What was measured

The figures are entered by hand from the logs of this project's runs, in
throwaway Linux containers; the logs are not published. They are of version 0.19.0, but for what is said to be of another version.

- *On the project's own copy of the code* (the published one differs from it in comments only): the build run, 64 checks; the tests of `verify`, 21 checks; the tests of the yes about bytes, 31 checks; all of these passed. And the comparison with checker 0.6.0, con-leche and nanoda, whose result is below. An item that names its checks in brackets is of the build run.
- *Of version 0.18.0, on the published copy*: the steps of [`principia-file/`](../principia-file/README.md).
- *Of version 0.9.2, on the project's own copy*: the changed exports.
- *Of version 0.7.3, on the project's own copy*: the run of the Mathlib package. What it uses of this package's Lean has the same statements in 0.19.0. It was built again with 0.18.0, as its command says (*Building and running*).

The items:

- **The command `verify`**:
  - it says yes at the bound 3 to the four subjects in the table below and to a small test file, at the usual budget, except the ✱9 file without ✱9·31, which was run at 200,000,000 steps. The yes for the `String`-kept file and for the two ✱9 files names `Eq` as the one equality of
    the file; the other two have none;
  - at the usual budget it says yes at the bound 4, with structure eta, to a file with 13,395 theorems of the Principia formalization's release 16.0.0 and to one with 70,318 theorems of Lean's own library, and by con-leche's rules to one with 12,826 and one with 38,895 of these ([how to make those of version 0.18.0](../principia-file/README.md) for the formalization; in the files of the library two notes of Lean's were written out first, by programs that are not published: [progress page](../docs/progress.md#leans-own-library));
  - of 92 small files, right and wrong, all but two with an axiom or a quotient constant, `verify`, con-leche and nanoda give the answers written beside them. con-leche and nanoda refuse 105 times in all, each time with the message that was expected for that file. In 6,137 trials of single changes to four of these, counting repeated inputs, each at one place of an axiom, a quotient
    constant, or the types and rules of `Iff`, `Eq` and `Nonempty`, none got a yes ([`verify-tests/`](../verify-tests/README.md) has the files);
  - of 339 small files, among them the Lean Kernel Arena's tests that con-leche carries and this project's crafted ones, 166 get a yes, 3 of them at the bound 4 and 5 with structure eta. Four of these 5 are tests of the arena that had no yes before (`073_typeSingletonRecReduction`, `105_unitEta1`, `106_unitEta2`, `109_structEta`). (Files that are not written as the exporter writes were rewritten first.) **None of the 130
    labelled false gets one.** One more file has "false" in its name but states nothing false, and gets a yes. con-leche (`4d39834`) and nanoda (`7aa17cf`) accept
    165 of the 166. Both refuse the other one, a file of ours that has the definition `major` of the [progress page](../docs/progress.md#a-second-kind-of-yes-structure-eta) in it, which Lean's kernel accepts, and since then a newer con-leche too, the one that comes with Lean 4.38.0-rc2;
  - of the 22 altered copies of the first subject, the 19 wrong ones get a no and the 3 harmless ones a yes; `2 + 2 = 5`, added to the `String`-kept file as a theorem, gets a no,
    and `2 + 2 = 4` a yes;
  - two files that prove two constructors of a proposition equal, rightly, get a yes; con-leche and nanoda accept them too, and all three refuse the same proof for a type that is
    not a proposition;
  - in 61 tests of opaque constants, comparisons with `def` among them, `verify`, Lean's kernel, con-leche and nanoda give the answers written beside the files. No file with a wrong proof has a yes from any of the four; to one file with a yes from the other three Lean's kernel says no ([which](../docs/progress.md#opaque-constants));
  - two files whose projections cost more than the reader's limit are declined for that at the usual budget, and get a yes at ten times it. Three others, which were declined for it before version 0.17.0, get a yes at the usual budget;
  - 41 hand-made files of [`verify-tests/`](../verify-tests/README.md) on shapes and levels each give the answer written beside it, and so do the [two there](../verify-tests/README.md#two-files-with-a-yes-with-structure-eta) that need structure eta;
  - the tests of the yes about bytes are described on the [progress page](../docs/progress.md#a-yes-is-about-the-bytes-of-the-file), under *Tests*.
- **The vendored copy** (`vendored-fragment`, `fragment-from-vendor`): before the build, the
  74 files of con-leche's fragment were checked against `SHA256SUMS`, and that file against
  the digest the script pins; after it, Lake's manifest named con-leche as a local path
  package at `vendor/con-leche-fragment-4d39834`.
- **Build** (`build`, `no-warnings`, `no-sorry`, `no-axiom-declarations`,
  `no-unsafe-escapes`): 126 source files of this package scanned with nothing
  found but 61 lines, listed one by one, that hold words of the export format or records of Lean's library, most of them in strings, and no warning in the build but one notice from Lake, given for the vendored copy of the older program and for
  `bounded-fragment/`, that a package has no manifest file, which the check leaves out. The scan for `sorry`, axiom declarations and `native_decide` is a text test and has
  limits; the axiom print below is what shows the axioms a theorem uses.
- **Axioms** (`axioms`): Lean printed the axioms of 813 declarations, among them all names of a
  separately kept list of 805; every list is within `propext`,
  `Classical.choice` and `Quot.sound`. So are those of the 37 theorems of the two modules that only `bounded-fragment/link` uses (`axioms-link-modules`).
- **Laws reached** (`indmodel-audit`): the audit described above, over all 54 fields, gave the
  figures stated there, and its built-in control passed.
- **The Mathlib package** (a separate run of `bridge-mathlib/`, with version 0.7.3): 14 checks, all passed;
  720 Mathlib modules were built from source.
- **Unit tests** (`unit-tests`, `widen-tests`, `numbers-tests`, `numbers-must-fail`): all passed. Seven wrong statements about numbers are refused by Lean, as they should be.
- **The fourteen operations** (`numbers-pieces-tests`, a separate run, with version 0.18.0): each operation with nothing but what it is made of, from the library of Lean 4.34.1 and of 4.36.0, passes the second test, 28 of 28, and does not when it is given another value, 28 of 28. Of 41 files 33 have a yes, 2 of these with structure eta; all 33 pass, and 19 of them declare one of the fourteen. The file with 7,848 theorems of the Principia formalization's release 13.0.0, asked in a run of its own at ten times the usual work budget, passes too, and declares eight.
- **Files made to be hard or false** (`crafted-files`, `crafted-budgets`): 675 files. Each was run with `check`, and with `verify` as the exporter would write it, under a limit on time and memory, and 387 of them with nanoda: all 1,737 answers are the ones written beside the files, and no run was stopped at its limit.
  325 of the files are not written as the exporter writes; asked of `verify` as they are, none gets a yes.
  Version 0.14.4 was compared with version 0.11.2 on the 501 files that there were then. No file got a yes that had none before. 27 had lost theirs: 16 declare a name that Lean's kernel knows otherwise than Lean's library does, 10 have a header with more in it than the exporter writes, and one has a string of more than 10,000 characters.
  Twelve files were run at many budgets: the answer was always the full one or a decline for the budget.
- **Changed exports**: 2,240 copies of five exports, each with one line changed at random, were run with version 0.9.2, and with con-leche and nanoda. None got a yes that con-leche refuses, and none was rejected that both of them accept. nanoda refused 44 files that this program and con-leche
  accept. In nine of them the change makes one term stand twice in the file, and nanoda says so. In the other 35 it changes a flag, a count or a binder's kind that no typing rule uses; our log does not say why nanoda refuses these.
- **The subjects**, every declaration accepted:

  | Subject | Declarations accepted | Theorems | Work budget, in steps a declaration |
  |---|---|---|---|
  | the first subject (195 of the 218 theorems of ✱1 to ✱5, `String` swapped for `Nat`) | 399 of 399 | 195 | 20,000,000, the usual one |
  | the first subject with `String` kept | 726 of 726 | 242 | 20,000,000 |
  | the ✱9 file (✱9 without ✱9·31: 27 of its 28 propositions, with ✱9·31 absent in every form; `String` swapped for `Nat`) | 361 of 361 | 68 | 200,000,000 |
  | the full ✱9 file (all 28 propositions, ✱9·31 only under the definitions as printed; `String` swapped for `Nat`) | 657 of 657 | 152 | 20,000,000 |

  Version 0.7.0 declined the last file at 200,000,000 steps, on a lemma that the proof of ✱9·31 uses. That the lemma follows from con-leche's rules is also proved in
  [`kernel-acceptance/`](../kernel-acceptance/README.md#the-full-9-file-and-why-it-could-be-done), with no program involved.
- **Against checker 0.3.2** (`compare-subject`, `subject-budgets`, `compare-mutants`,
  `compare-corpus`), whose code is vendored here: on the first subject and on its 22 altered copies the output and exit code are identical. At seven smaller budgets this core gives the full answer or declines for the budget. Of 329 rows of
  con-leche's fixtures 310 give the same output and exit code, and one more does once this core's escape in names is undone. The other 18 differ for a known cause: 7 are newly accepted, as con-leche expects; the 8 named below are rejected
  where 0.3.2 declines; one false file is declined where 0.3.2 rejects it; and 2 are declined by both, for different reasons or in other words.
- **Against checker 0.6.0, con-leche and nanoda**, on this project's subjects, altered copies
  of them, all 755 fixtures of con-leche, and crafted files:
  - 1,012 files: the first subject, the `String`-kept one, 22 altered copies of each, the 755
    fixtures and 211 crafted, cut or altered files. On 964 this core and checker 0.6.0 have the same exit code. On the other 48 this core accepts 15 that the older program declines (12) or rejects (3), declines 19 that the older one rejects, and
    rejects 14 that the older one declines;
  - this core accepts 279 of the 1,012, among them the 264 that the older program accepts. Of these, 17 are exceptions, listed next. Of the other
    262, con-leche (`4d39834`, `--verified`) and nanoda (`7aa17cf`) both accept 249, nanoda
    refuses the form of 10, and con-leche declines 3;
  - on the 17 exceptions, the same as those of version 0.7.0, a reference checker or official Lean's program `leanchecker` rejects a file this core accepts:
    - 10 fixtures con-leche rejects and, by its own notes, official Lean accepts, for names
      con-leche reserves or definitions it fixes: `corner_andpin_swapped_bad`,
      `corner_andpin_type_bad`, `corner_andpin_def_bad`, `natop_foreign_thm`,
      `natop_foreign_former`, `natop_dep_thm`, `bool_ctor_name_former`, `reduce_name_def`,
      `reduce_name_thm`, `sorry_name_def`;
    - `empty_redefined`, which con-leche rejects because it reserves the name `Empty`; nanoda and official Lean 4.36.0
      accept it;
    - 3 files nanoda rejects over a number or flag in a type record that no typing rule uses:
      `flags-type-ignored` of each ✱1 to ✱5 file, and `ind_numparams_indices`;
    - 3 files that `leanchecker` rejects, described in the
      [older program's README](../checker/README.md#where-it-differs-from-official-lean):
      `basis_eq_rec_motive_name` (con-leche accepts it, nanoda refuses its form), `level_fuel_const` (con-leche
      declines it, nanoda accepts it), and our file `l1-max-imax`, the definition with two equal levels (con-leche
      and nanoda both accept it). `verify` says yes to all three, at the bound 3. Lean's kernel refuses only the last: it does not read the level names over which `leanchecker` rejects the first two. (The other ways we know of in which Lean's answer can differ are in [a table](../docs/what-a-yes-rests-on.md#what-leans-kernel-does-by-itself).)

    Official Lean's verdicts on the fixtures are of an earlier run, of 4.36.0 on the 170 of them that the older program accepts
    ([`checker/corpus/`](../checker/corpus/README.md#every-file-we-accept-against-official-lean)). It was not run on the eight fixtures that only this core accepts, or on every one of this project's own files;
  - this core rejects none of the 1,012 that con-leche and nanoda both accept, as far as they were run. It declines 34 that both accept.

Of the 14 files that this core rejects and checker 0.6.0 declines, eight are fixtures that name a constant which the file does not declare: `tower_thm`, `tower_struct`, `tower_proj`, `tower_prelude`,
`tower_usedlater`, `tower_beqpair`, `tower_recfield` and `block_no_type`. The first seven take it from the prelude that con-leche has built in, and con-leche's own list expects them accepted. The other six of the 14 are
crafted files, each with a false statement or an ill-typed term put in on purpose; con-leche and nanoda reject them too.

Reviews made for this project (not published) read the code and tried files made to break it. The review of version 0.14.2 found no wrong yes; 0.14.3 changes one limit, and a review of 0.14.4 found no changed answer. The reviews of 0.15.0 to 0.19.0 found no wrong yes and no yes of the wrong kind. Files made for them that took the program very long were mended, but for the one kind [named above](#what-a-run-costs), and files that lost a yes in 0.19.0, but for the [three above](#known-limits). They are not
proofs, and what is proved is what Lean checked, stated above.

## The files

| Files | What they hold |
|---|---|
| `ProvedCoreMain.lean`, `ProvedCore/CheckFile.lean`, `Report.lean` | the command line, and the report with its escape of names |
| `ProvedCore/EveryFile.lean`, `LevelSearch.lean` | the function that `verify` asks for a plain file without opaque constants (`checkFile`), the faster one that is compiled, and the proof that they are equal |
| `ProvedCore/AxiomFile.lean`, `AuxFree.lean`, `AxiomReader.lean` | the function that `verify` asks for a file with axioms or quotient constants and no opaque constants (`checkFileA`); the test that no declaration names one of the core's two constants; and, outside the proofs, the reader and the report for such a file |
| `ProvedCore/Hidden.lean`, `HiddenFile.lean`, `OpaqueNames.lean` | what is accepted where some values are hidden is accepted where they are there; the function that `verify` asks for a file with opaque constants (`checkFileH`); which constants a file declares opaque, and the test that none is one of Lean's library that a yes compares with |
| `ProvedCore/ExportFile.lean` | what an export file is, how it is written, and what its records say: a definition, to be read |
| `ProvedCore/ExportFileInj.lean`, `SayNames.lean`, `SayTerms.lean`, `SayDecls.lean`, `BlockCounts.lean`, `SayStructure.lean`, `VerifyBytes.lean` | that no two files have the same bytes; the declarations made from the records, with proofs; `verifyBytes`, the function that `verify` runs |
| `ProvedCore/KernelNames.lean`, `LeansLibrary_4_34_1.lean`, `LeansLibrary_4_36_0.lean` | what a yes asks of the constants that Lean's kernel knows by name, and the parts of Lean's library that they are compared with (generated) |
| `ProvedCore/Reader.lean`, `ReaderScan.lean`, `Rewrite.lean`, `ProjWork.lean`, `NatPin.lean`, `StrPin.lean`, `Proj.lean` | outside the proofs: this package's layer around the vendored reader, the rewrite of projections with its memory, the recorded texts of Lean 4.34.1's `Nat` and string definitions (generated), and the projection judge |
| `ProvedCore/NatLit.lean`, `StrLit.lean` | the terms number and string literals are read as, and the proof of the number or string each stands for |
| `ProvedCore/Check.lean`, `EndToEnd.lean` | the checks of a declaration, the run and its theorems |
| `ProvedCore/IndModel/`, `bridge-mathlib/` | `IndLib` from `UnivLib`, `UnivLib` from con-leche's `ConLeche.SetTheory`, and `run_model` restated under each; and, in a separate Lake package, for Mathlib's `ZFSet` under ω inaccessible cardinals. The proved core itself does not depend on Mathlib |
| `ProvedCore/Numbers/` | the theorems about arithmetic and characters. `Stored.lean` there holds the definitions of Lean's library that they are about, generated. `Drop.lean` is about what is left of a number when some is taken off, and `More.lean` puts the eight operations of `Numbers/Pieces/`, `Nat.div` to `Nat.xor`, in the core's table. `Numbers/Pieces/` has a directory for each of these with its statement and its proof (`Bitwise/` is what the last three share), a `Stored.lean` of its own, and the tests with their proofs |
| `ProvedCore/KernelOps.lean` | the fourteen operations together, the test `operationsCompute`, and the theorem about a file |
| `ProvedCore/Switch/`, `Off.lean` | the rules that the core works with: con-leche's, with structure eta behind a switch; that they are con-leche's with the switch off, and at most those of `bounded-fragment/BoundedFragment/Eta/` with it on (generated); the questions that the check of an inductive type asks, always with it off |
| `ProvedCore/StructTerms.lean`, `StructEta.lean`, `EtaFile.lean` | the projections of a structure as the core's terms; when the rule applies, and its three places; the second look at a file, and what is found of it |
| `ProvedCore/SparingDefs.lean`, `SparingTest.lean`, `WidestCover.lean` | the condition on how the projections of a file are written out; a test that gives its proof; and the test asked of an answer |
| `ProvedCore/Rename.lean`, `RenameStruct.lean`, `RenameRules.lean`, `Thin.lean` | for the environments that the core stores, a judgement keeps holding when its variables stand under other names in another context; and the part of a context that a question needs |
| `ProvedCore/Guess.lean` | does a term look like a proof? No derivation rests on it |
| `ProvedCore/NumDrop.lean` | sums, products, powers and differences reduced by how their numbers are written |
| the other files of `ProvedCore/` | the core: its terms, levels, tables and environment, inference, reduction and equality, and the check of inductive types. |
| `ProvedCoreTests/` | the tests, the axiom print with the list of names it must cover, and `IndModelAudit.lean`. In `Numbers/`, two test inputs are parts of Lean 4.34.1's library ([NOTICE.txt](ProvedCoreTests/Numbers/NOTICE.txt)); `StrPin.lean` was made from the second |
| `vendor/small-checker-65a990d/` | the older program at version 0.3.2: the reader, and an unproved core this one is compared against ([vendor/README.md](vendor/README.md)) |
| `vendor/con-leche-fragment-4d39834/` | con-leche's files, unchanged: the modules of its proof fragment and of `ConLeche.SetTheory` that this package and the vendored copy of the older program import, at con-leche's commit `4d39834`, with its `LICENSE` ([its README](vendor/con-leche-fragment-4d39834/README.md)) |

`ProvedCore/` began as an adaptation of the older program's files. Comments that give line numbers of
`checker/Checker/` files refer to the older program at this project's work-repository
commit `65a990d` (version 0.3.2); the copy published here differs from it in comment lines,
so those numbers can be off by a few lines.

## Building and running

The Lean toolchain is the one named in [`lean-toolchain`](lean-toolchain) (install it with
[elan](https://github.com/leanprover/elan)). Then, in this directory:

```sh
lake build                                # builds con-leche's fragment from the copy in vendor/; nothing of con-leche is fetched
lake exe proved-core-tests                # the unit tests: exit 0 when every group passes
lake exe proved-core-widen-tests          # the tests of annotations, literals, K-like reduction and reflexive fields
lake exe proved-core-numbers-tests ProvedCoreTests/Numbers/char-and-numbers.ndjson # the tests of arithmetic and characters
xz -dc ProvedCoreTests/Numbers/string-and-char.ndjson.xz > .lake/string-and-char.ndjson
lake exe proved-core-numbers-tests .lake/string-and-char.ndjson # the same on a larger part of Lean's library
lake env lean ProvedCoreTests/Numbers/MustFail.lean # must fail, with seven errors
lake exe proved-core-widest-cover-tests ../verify-tests/rs-right.ndjson # the test for the widest cover passes on this file, and the test of a single projection refuses each altered one
lake exe numbers-pieces-tests minimal     # the second test for the fourteen operations, each with nothing but what it is made of
xz -dc ../tools/verify-bytes/library-4.36.0.ndjson.xz > .lake/library-4.36.0.ndjson
lake exe numbers-pieces-tests .lake/library-4.36.0.ndjson 4.36.0 # the same on that part of Lean's library, and small numbers worked out
lake exe numbers-pieces-tests files .lake/library-4.36.0.ndjson # verifyBytes on a file and, after a yes, the second test
lake env lean ProvedCoreTests/Axioms.lean # prints the axioms of the main declarations
lake env lean ProvedCoreTests/IndModelAudit.lean # prints which laws each field reaches
lake env lean ProvedCoreTests/EveryFileCommand.lean # twenty-four theorems about the command verify, and their axioms
lake exe proved-core check [--list] [--budget N] FILE
lake exe proved-core verify [--list] [--budget N] FILE
lake exe proved-core --version
```

`numbers-pieces-tests files` takes any number of files, and before them `--budget N` for another work budget than the usual one. It runs the second test only on the files with a yes. It says FAIL if one of these does not pass, and also if none of them declares one of the fourteen operations, or if a file whose name begins with `library-` has no yes.

The Mathlib package is built on its own, in `bridge-mathlib/`: `lake build`, then
`lake env lean Checks.lean`. It fetches Mathlib and con-leche's bridge package at the
commits its `lakefile.lean` pins, and typed so, Lake downloads Mathlib's prebuilt cache; with
`MATHLIB_NO_CACHE_ON_UPDATE=1` set, Mathlib is built from source (720 modules in the run above).

These commands were run as typed on a fresh copy of the published files, `check` and `verify` on the
subjects among them, and each came out as its comment says. `lake build` also builds the package [`../bounded-fragment/`](../bounded-fragment/README.md) in part, which
`verify` takes its check of universe levels from. Tests of `verify` that need no file of ours are in [`../verify-tests/`](../verify-tests/README.md), and the steps to make the files with the theorems of the Principia formalization from public sources, for version 0.18.0, in
[`../principia-file/`](../principia-file/README.md).

`FILE` is a lean4export 3.1 stream; for `verify` byte for byte as lean4export writes it. The exit codes are the older program's (0 accepted, 1
rejected, 2 declined, 3 malformed input, 4 usage). Of the smaller subject files the first subject, with and without `String`, is
[here](../finite-tower-acceptance/files/NOTICE.txt); the others, and the scripts that ran the checks named above, are not published.

## Licence

This code is licensed under MIT OR Apache-2.0, at your option, as is all material written
for this project (the repository README's *Licence* section), except these files, which are under
Apache-2.0 only: `ProvedCore/InductSpec.lean`, which holds three functions adapted from
con-leche's `ConLeche/Kernel/Inductives/IotaRead.lean`; `ProvedCore/Induct.lean`, which repeats clauses of con-leche's
`IndSpec.Scoped` and `IndSpec.Ok`; `ProvedCore/IndModel/TupleTag.lean`, whose pair, and several of whose statements, are
con-leche's (the header of each says which); `ProvedCore/Weaken.lean`, `ProvedCore/RenameRules.lean`, `ProvedCore/Switch/Rules.lean`, `ProvedCore/Switch/Decl.lean` and `ProvedCore/Switch/Contains.lean`, made from the text of con-leche's rules; `ProvedCore/SparingDefs.lean`, which restates some of them, modified; `ProvedCore/Numbers/Steps.lean`, one lemma of which
is con-leche's, modified; `ProvedCore/NatPin.lean`, `ProvedCore/StrPin.lean`, `ProvedCore/Numbers/Stored.lean`, `ProvedCore/Numbers/Pieces/Stored.lean`, `ProvedCore/LeansLibrary_4_34_1.lean` and `ProvedCore/LeansLibrary_4_36_0.lean`, which hold the text of definitions of Lean's own library; and in
`ProvedCoreTests/Numbers/` the three files that hold parts of that library (`NOTICE.txt` there). It imports con-leche's proof
fragment (`whitepaper/Fragment`, library `WhitepaperFragment`) unchanged. The files under
`vendor/con-leche-fragment-4d39834/`, except its `README.md` and `SHA256SUMS`, are
con-leche's own, copied from <https://github.com/leanprover/con-leche> at commit
`4d3983423b57b7aa127118e1677517e5b40b959e` without change; they are licensed under
Apache-2.0 only (con-leche's `LICENSE` is beside them), not under the MIT option.
`ProvedCore/IndModel/FromConLeche.lean` imports con-leche's `ConLeche.SetTheory`, from
that copy.
`bridge-mathlib/` does not use the vendored copy: it imports con-leche's bridge package
(`bridge/lean4lean-model`, at the same commit, with the fragment that commit holds) and
[Mathlib](https://github.com/leanprover-community/mathlib4) (Apache-2.0), both fetched by
Lake when that package is built. This project is not affiliated with or
endorsed by con-leche's authors or the Lean FRO.
