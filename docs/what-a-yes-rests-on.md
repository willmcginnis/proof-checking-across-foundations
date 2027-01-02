# What a yes of `proved-core verify` rests on

[&larr; back to the README](../README.md)

What a yes means is on the [progress page](progress.md#a-yes-is-about-the-bytes-of-the-file), in words. This page is for a reader who asks what could still go wrong. It has three tables: every choice that unproved code makes on the way to a yes; what
Lean's own kernel does that this check does not; and the names that Lean's kernel knows. It is about `proved-core` 0.19.0 and the kernel of Lean 4.36.0.

Since release 0.21.0 there are two kinds of yes, by con-leche's rules and [with structure eta](progress.md#a-second-kind-of-yes-structure-eta). The tables are about both. Where the kind matters, the row says so.

Of two chapters of the Principia formalization, and of all numbered propositions that its release 16.0.0 proves, Lean's own kernel has checked a proof that the declarations pass con-leche's rules. That is about lists of declarations, not about the bytes of a file, so it says less than a yes; and what it rests on is another list: [here](progress.md#all-numbered-propositions-of-one-release-with-a-proof-that-leans-own-kernel-checked).

The tables are readings of source code, ours and Lean's, with runs beside them. They are not proofs. One reading was wrong before this page was published: it had passed over how the kernel compares `Bool.true` (row 11 of the second table).

"Lean's own", of a constant, means here: as in the library of Lean 4.34.1 or of 4.36.0, with all it is made of. Of a theorem among these the statement is compared; its proof is checked like any other, but not compared.

## The theorem

For a yes by con-leche's rules:

```lean
theorem verifyBytes_means (bytes : ByteArray) (budget N : Nat) (h : (verifyBytes bytes budget).bound? = some N) :
    ∃ (f : ExportFile.File) (recs : List Rec),
      f.bytes = bytes ∧ (∀ g : ExportFile.File, g.bytes = bytes → g = f) ∧ f.inOrder = true ∧ f.Says recs ∧
      (∀ n ∈ kernelNames, n ∈ recs.flatMap Rec.declares → LeansOwn recs n) ∧ (∀ n ∈ recs.flatMap Rec.declares, isNested n = false) ∧
      (N = 3 ∨ N = 4) ∧ ∃ hN : N ≤ 4, @GoodWith (givenNames recs) N ZFSet.{4} (classesUpTo4 N hN) recs ∧
        ∃ M : Name → List Nat → ZFSet.{4}, @ModelOf N ZFSet.{4} (classesUpTo4 N hN) recs M ∧
          @ProjectionsAreFields N ZFSet.{4} (classesUpTo4 N hN) recs M ∧ @FileProjections N ZFSet.{4} (classesUpTo4 N hN) f.tables recs M ∧
          @FileLiterals N ZFSet.{4} (classesUpTo4 N hN) f.tables recs M
```

It is in [`BytesMeaning.lean`](../bounded-fragment/link/BoundedFragmentLink/Axioms/BytesMeaning.lean); Lean prints its three standard axioms for it. To judge what it says, read these:

| Where | What is defined there |
|---|---|
| [`ExportFile.lean`](../proved-core/ProvedCore/ExportFile.lean) | what an export file is (`File`), how it is written (`f.bytes`), and what its records say (`f.Says recs`). To be compared with `Export.lean` of [lean4export](https://github.com/leanprover/lean4export) at commit `cd26dd8` |
| [`KernelNames.lean`](../proved-core/ProvedCore/KernelNames.lean) | the seventeen names (`kernelNames`), and what it is for a constant to be Lean's own (`LeansOwn`) |
| [`GoodWith.lean`](../bounded-fragment/link/BoundedFragmentLink/Axioms/GoodWith.lean) | what was said before of the declarations: proofs, model, false statements |
| [`OneModel.lean`](../bounded-fragment/link/BoundedFragmentLink/Axioms/OneModel.lean), [`ProjectionsInFile.lean`](../bounded-fragment/link/BoundedFragmentLink/Axioms/ProjectionsInFile.lean), [`LiteralsInFile.lean`](../bounded-fragment/link/BoundedFragmentLink/Axioms/LiteralsInFile.lean) | the one model `M`, and in it the values of what is written for projections, numbers and strings |

How a projection is written out is part of the definition. `s.k` is `I.rec params motive (fun … => f_k) s`, where `I` is the structure and the function has exactly as many binders as the premise of `I`'s recursor, counted in the recursor's own record. The motive, the universe levels
and the types of the binders are left open there. The value does not depend on them.

**For a yes with structure eta** the theorem is `verifyBytes_means_eta`, in [`Eta/BytesMeaning.lean`](../bounded-fragment/link/BoundedFragmentLink/Eta/BytesMeaning.lean). Its text is the one above with `boundEta?` for `bound?`, and with `GoodWith`, `ModelOf` and `ProjectionsAreFields` in the form that [`Eta/File.lean`](../bounded-fragment/link/BoundedFragmentLink/Eta/File.lean) gives them. To judge it, read that file as well, and the one rule that is added to con-leche's, in [`Eta/Rules.lean`](../bounded-fragment/BoundedFragment/Eta/Rules.lean).

**For a file with opaque constants** each of these two is told with another theorem, `verifyBytes_hides` or `verifyBytes_hides_eta`, in [`OpaqueBytes.lean`](../bounded-fragment/link/BoundedFragmentLink/OpaqueBytes.lean): in the first an opaque constant is a definition, and the second says that every later declaration passes the rules without its value ([in words](progress.md#opaque-constants)). To judge it, read that file, `Tables.IsOpaque` and `LibraryShown` in [`OpaqueNames.lean`](../proved-core/ProvedCore/OpaqueNames.lean), and `hiddenEnv` and `FileOkH` in [`Hidden.lean`](../proved-core/ProvedCore/Hidden.lean).

## What unproved code chooses

Between the bytes and the check stands code that no proof is about. It finds the records, writes the projections, declines files and prints the answer. For each of its choices: what follows if it is made wrongly.
Where the last column says "run", the source was changed to make the choice wrongly, the reader and the check were built again with the proofs in them (no theorem mentions the changed code), and a test program put files to the function that `verify` calls. Where it says "files", nothing was changed: files that try the choice were put to the program as it is, and none that is wrong there got a yes.

| | The choice | If it is made wrongly | |
|---|---|---|---|
| 1 | which header and which records the bytes are | no yes: the records are written back and compared with every byte, and only one list of records is written as these bytes | run |
| 2 | that a record stands after those it speaks of; that a key stands once | no yes: the order is computed for the records found; a key twice is not what the exporter writes | run |
| 3 | what a record declares; that unsafe and partial constants and blocks of several types are refused; which constants are opaque | no yes: each declaration is made with a proof that the record says it, and the definition of "says" has no clause for the refused ones. An opaque constant is a definition there, and which constants are opaque comes with a proof too, from the records | run, but for the opaque constants |
| 4 | the texts of names, and that no two names have one text | no yes: both are made with a proof | run |
| 5 | for a projection `s.k`: which variable the function gives back, and how many binders it has | no yes: the shape is compared with the definition | run |
| 6 | for `s.k`: the motive, the levels, the parameters, the binders' types | the definition leaves them open, and the value does not depend on them. But the bound, and the level values at which the model covers a declaration, are counted on the terms written out. A needlessly high level there can give a higher bound or fewer level values. What the yes says at that bound stays true. **That the yes covers no less for it is trusted, unless the answer has the line `with the widest cover:`.** When the test behind that line passes, it is proved that no other accepted reading of the bytes covers more ([the statement, and what *accepted* asks](progress.md#what-a-yes-covers-and-how-projections-are-written-out)) | run |
| 7 | whether Lean's rule lets `s.k` be taken at all | the theorem does not say it. The value is still that of the field, or `s.k` is a proof; but Lean refuses such a file. The program refuses the cases we know | run |
| 8 | the budgets and depths of the reading | only a no can come of it | run |
| 9 | that the constants Lean's kernel knows by name are Lean's own | nothing: this is tested with a proof. Only which constants to compare is searched for | files |
| 10 | the two texts that hold parts of Lean's library | they are part of the statement. **That they are from Lean's library is trusted**; [`make_basis.py`](../tools/verify-bytes/README.md) makes them again from two exports | |
| 11 | refusing long names and strings, numbers of more than 10,000 digits, and an escape that is no character | only a no can come of it | run |
| 12 | which axioms are covered; that the four quotient records stand together; the two names that the program keeps for itself | no yes, or a yes that says the same: each is asked by the check or by the definition | run |
| 13 | the version in the header | no yes: the writer writes 3.1.0 and nothing else | files |
| 14 | which check is asked, that for a plain file, that for one with axioms, or that for one with opaque constants, which hides their values; whether there is a second look, with structure eta, and at what; where that rule is tried; the bound, each step of a derivation, the level values | no yes: each comes with its proof | |
| 15 | the comparison of the bytes, and the fast writer it uses | it is the equation itself, decided; the fast writer is proved equal | |
| 16 | of the answer, as it is before it is printed: the exit code, and the lines that begin `bound:`, `axioms:`, `quotient constants:` and `theorem:` | proved of the whole report ([`EveryFileCommand.lean`](../proved-core/ProvedCoreTests/EveryFileCommand.lean)): the exit code is 0 only for a yes, of one of the two kinds; then the first line says which, and these lines are the right ones. And that a yes to a file with opaque constants has the line `opaque constants:`, with names from the file's records | |
| 17 | the other lines: what came of the two tests after a yes, counts, the last declaration, the names of what was declined without structure eta, the words | **trusted** | |
| 18 | of a no: the exit code 1, 2 or 3 and the reason | the theorem says nothing of a no | |
| 19 | reading the file from the disk, reading the command's arguments, writing the characters of a line that a terminal would act on as escapes, printing it, and that the compiled program computes these functions, the two tests after a yes (`widestCover`, `operationsCompute`) among them | **trusted** | |

## What Lean's kernel does by itself

The other half of the question: what does the kernel do, by a constant's name or beyond con-leche's rules, that this check does not? The table goes through the source of the kernel of Lean 4.36.0 (`src/kernel/*.cpp`). It asks of each thing whether a file can get a yes here
and a no from Lean. Where the kernel accepts more than this check, no yes is concerned, and the row says so. [`kernel_files.py`](../tools/verify-bytes/README.md) writes 43 files for this table, and `opaque_files.py` there 61 tests of opaque constants, comparisons with `def` among them; [`verify-tests/run.sh`](../verify-tests/README.md) puts them to `verify` and to Lean's kernel.

| | What Lean's kernel does | What this check does | Can Lean refuse what gets a yes? |
|---|---|---|---|
| 1 | computes `Nat.succ` and fourteen operations, `Nat.add` for one, by their names and its own arithmetic | asks that each, if the file declares it, is Lean's own. If a second test passes too, which `verify` runs after a yes, it is proved that the file's definitions of the fourteen give, by con-leche's rules and at all numbers, the value of Lean's function of that name ([the statement](progress.md#the-arithmetic-of-leans-kernel)). That the kernel's own arithmetic gives this value is trusted | no |
| 2 | gives a number the type `Nat`, and takes it for `Nat.succ` of the number before | the same, over Lean's own `Nat`; proved (`FileLiterals`) | no |
| 3 | gives a string the type `String`, and takes it for `String.ofList` of its characters | the same, over Lean's own constants; proved; at most 10,000 characters | no |
| 4 | refuses numbers past a size, and a power with an exponent of 2^32 or more | may compare two such terms without computing them | **yes**: a theorem 2^(2^32) = 2^(succ (2^32 - 1)) |
| 5 | has rules of its own for a projection `s.k` | writes it out before the check, as a term with the recursor, which is equal to more than in Lean | **yes**: a proof (`rs-rec-is-proj`) or a statement (`stmt-needs-rec-is-proj`), both in [`verify-tests/`](../verify-tests/README.md#files-that-leanchecker-refuses) |
| 6 | structure η, and that all members of a type like `Unit` are equal | for a yes by con-leche's rules: has no such rule. For a yes with structure eta: a rule of this project for both, proved sound and [narrower than Lean's](progress.md#a-second-kind-of-yes-structure-eta) | by con-leche's rules, no: the kernel accepts more here. With structure eta, we know of no such file |
| 7 | compares universe levels by normal forms | finds two levels equal when they are equal at all values | **yes**: a definition (`levels-max-imax`) or a statement |
| 8 | decides equality by a procedure with an order, caches and limits | follows the rules of the yes, by another search | **yes, in principle**; we know of no such file beside those of rows 4, 5 and 7 |
| 9 | β, δ, ζ, ι, η for functions, proof irrelevance, K | con-leche's rules for the same. That they are Lean's is con-leche's claim, not ours. A theorem is never unfolded here | no, as far as con-leche's rules are Lean's |
| 10 | knows `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind` once a file has the quotient records | the four have to be Lean's own then. Without the records they are ordinary names, here and to the kernel | not the kernel. **`leanchecker` does**: it leaves out `Quot.mk`, `Quot.lift` and `Quot.ind` of any file (`name-quot-lift`) |
| 11 | takes two constants called `Bool.true` for equal without comparing their universe levels ([known upstream](https://github.com/leanprover/lean4/issues/17202), and closed there as not planned) | asks that `Bool.true`, if declared, is Lean's own, which has no levels | no |
| 12 | `eagerReduce`, by name, computes earlier | nothing | no: an order of computing |
| 13 | `Lean.reduceBool`, `Lean.reduceNat`: nothing any more. (The kernel of Lean 4.34.1 still finds their value at a constant by running that constant's compiled code) | nothing: to it they are ordinary constants | no |
| 14 | removes `outParam`, `semiOutParam`, `optParam` and `autoParam` by name from binders' types in the recursors it makes | declines a file in which one of these is not the identity. `outParam` may not be opaque; the other three may, and then a type is declined where the comparison of its recursor removes them too. In one place it does not: the binder of the hypothesis of a function-valued recursive field | **yes**, since release 0.22.0: with `semiOutParam` opaque, `mk (f : semiOutParam D → W) : W` (`semiOutParam-on-a-hypothesis-opaque`). nanoda and con-leche accept this file |
| 15 | keeps the prefix `_nested` for itself | declines a file that declares such a name | no |
| 16 | the conditions on inductive types; it makes the recursor itself | con-leche's conditions; the file's recursor is compared with the one these make. Nested types and several types at once are declined | no, but for levels, row 7, and for annotations, row 14 |
| 17 | never reads the file's recursor, nor the lists `all` | compares the recursor up to the names of level parameters; does not look at `all` | not the kernel. **`leanchecker` does**: it compares both (`rs-rec-level-name`, `all-recursor`) |
| 18 | makes `isRec`, `isReflexive` and `numIndices` itself | drops the two flags. The projection reader requires zero indices. The library comparison checks the type record's count too | no |
| 19 | a statement is a proposition; names once; no loose variable; no unsafe or partial constant | the same | no |

So the ways we know of are rows 4, 5, 7, 8, 10, 14 and 17. In each, Lean refuses a statement, a proof, a definition or a file. A statement that Lean refuses has no meaning to Lean. A statement that Lean accepts means the same to it, as far as this table goes, and we know of no file with a
yes in which such a statement is false for Lean. That a theorem with a yes is true in the model, at the level values that the model covers, is proved. That Lean's kernel could not accept a proof of the contrary is not proved.

## The names in the kernel's source

Lean's kernel is made for Lean's own library: a collaborator of the Lean project answers in [lean4 issue 17202](https://github.com/leanprover/lean4/issues/17202) that "the official kernel expects prelude definitions to be as they are in the prelude". These are the names in its source, in Lean 4.36.0, that a constant of a file can meet.

| Name | What for | What a yes asks |
|---|---|---|
| `Bool.true` | row 11 | Lean's own, if declared |
| `Nat.zero`, `Nat.succ`, `Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.pow`, `Nat.gcd`, `Nat.mod`, `Nat.div`, `Nat.beq`, `Nat.ble`, `Nat.land`, `Nat.lor`, `Nat.xor`, `Nat.shiftLeft`, `Nat.shiftRight` | row 1 | Lean's own, if declared |
| `Bool.false` | what `Nat.beq` and `Nat.ble` give | Lean's own, with `Nat.beq`, `Nat.ble` or `Bool.true`, which are made of it |
| `Nat` | rows 2 and 3 | Lean's own, if the file has a number or a string |
| `String`, `String.ofList`, `List.cons`, `List.nil`, `Char`, `Char.ofNat` | row 3 | Lean's own, if the file has a string |
| `outParam`, `semiOutParam`, `optParam`, `autoParam` | row 14 | that it is the identity, if declared; and that `outParam` is not opaque |
| `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` | row 10 | with the quotient records, Lean's own; without them nothing |
| `Eq` | row 10 | Lean's own for quotient records, the `propext` axiom or a required dependency |
| `eagerReduce`; `dontcare` and `__expr_for_default_constructor__`, which the kernel puts where nothing refers to them; `_kernel_fresh`, `_ind_fresh`, `_nested_fresh`, names of its own variables | row 12, and inside the kernel | nothing |
| `_nested` and what stands under it | row 15 | that the file declares none |

And a file gets no yes if it declares one of the constants opaque that stand in the two parts of Lean's library with which these are compared.

A later Lean's kernel can know more names. A file whose `Nat.add`, for example, is from a library in which it differs from those of 4.34.1 and 4.36.0 gets no yes.
