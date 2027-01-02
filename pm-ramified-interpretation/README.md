# One small Lean file inside a fixed-type fragment of Principia's logic (alpha)

[&larr; back to the README](../README.md)

**ALPHA: work in progress, published as it stands.** It is milestone P2 of [docs/progress.md](../docs/progress.md#milestones), a step towards milestone P and not that milestone.

**The result.**

> In a fixed-type fragment of Principia's logic, `pm-ramified.mm` of the Principia formalization with three kinds of variable that we add, with the axiom of reducibility (✱12·1, ✱12·11) assumed for every formula and the axiom of infinity (✱120·03) as a premise, the 364 declarations of one small file have a nontrivial interpretation by numbers and relations on numbers. No rule of it tests the order of a formula. Every stated obligation of that interpretation has a checked Metamath proof.

- **`pm-ramified.mm`** is that of the [Principia formalization](https://github.com/willmcginnis/principia-mathematica-lean/tree/75b7083) at release 18.0.0 (commit `75b7083`), whose page
  [PM_RAMIFIED.md](https://github.com/willmcginnis/principia-mathematica-lean/blob/75b7083/docs/PM_RAMIFIED.md) describes it. What we add is in [`setting.mm`](setting.mm). Together they are a fragment of Principia's logic, at fixed types.
  Of the book's orders it keeps one distinction, between predicative functions and all others: a predicative function has a letter, over which one can say "for all", as over individuals. Any other function is a formula with no order stated. It is not the book's hierarchy of orders.
- **The 364 declarations** are 192 of the 195 theorems of the *first subject*, a small Lean file with ✱1 to ✱5 in which strings are read as numbers, and all that they use: three data types (the natural numbers, the formulas, and "is a theorem"), 169 functions that give a formula, and the theorems. A data type with its constructors and its
  recursion counts as one. [`declarations.tsv`](declarations.tsv) lists them, each with its statement here.
- **It is an interpretation of this one file, not of Lean,** and not of what a checker accepts.

**Who has checked it.** The six Metamath verifiers that [`metamath-harness/`](../metamath-harness/README.md) builds accept the proofs, and refuse a copy with one statement turned round; a program of ours compares the statements with the file. AI reviewers read the setting and the statements; no logician and no set theorist has. Corrections, issues and pull requests are welcome.

**Known before.** Crabbé proves that a ramified theory of classes, with extensionality and the axiom of reducibility, proves the same as the simple theory of types, up to translation (*Ramification et prédicativité*, Logique et Analyse 84 (1978), 399–419, Theorem 8, p. 418). That is about his system, not about this fragment. We make no claim that anything here was unknown.

## What is stated

[`reading.txt`](reading.txt) has, in ordinary notation, `codes` and `notall`, what `slice` says of the three data types, and the definitions that the eight statements need beside `Tcl` and those of the functions; `check_reading.py` compares them with the Metamath text, and makes the rest from the file. In short:

| In the file | Here |
|---|---|
| a natural number | meant as the book's inductive number (✱120·101): a predicative function of predicative functions of individuals, read as a class of classes. The signs of ✱20 are not used, and extensionality is not assumed. Two numbers count as equal when they have the same members |
| a formula of the file (`PM.F`) | a number, its code. The pair of m and n is 2<sup>m</sup>(2n + 1); letter n is the pair (0, n), not-p is (1, p), and p-or-q is (p + 2, q). "Is a formula" says: is in every class of numbers that has the letters and is closed under "not" and "or" |
| "is a theorem" (`PM.Thm`) | is in every class of numbers that has the codes of the five kinds of primitive proposition and is closed under inference |
| a function that gives a formula, such as "and" or the one for ✱4·87 | a relation between numbers that has one value for formulas as arguments, and that value is a formula; equal numbers can be put for each other |
| a theorem such as ✱2·05 | for all codes p, q, r, the code of what the theorem states is a theorem |
| a theorem with premises | if the codes of its premises are theorems, so is the code of its conclusion |

Six statements say all of it, each with the axiom of infinity (✱120·03) as its premise:

| Statement | What it says |
|---|---|
| `slice` | the three data types: for the numbers and for the formulas, each way to make one is a function with the right values, induction holds, and so does recursion into numbers, for steps that give equal values for equal numbers; for "is a theorem", the rule and the five axioms hold, and so does induction. And "implies", with the functions and the theorems of ✱2·01 to ✱2·08 |
| `part-0`, `part-2`, `part-3`, `part-4`, `part-5` | the 169 functions and the 192 theorems, each of them: those of ✱2, ✱3, ✱4 and ✱5, and in `part-0` the rest, five of them ✱2·73 to ✱2·77 under a second name |

**"Nontrivial" is two statements more:** `codes`, that each way to make a formula is one-to-one on codes and that no two ways give the same code, and `notall`, that no letter is a theorem, that some formula is not one, and that a formula and its negation are never both theorems.

## What is assumed

- **Thirteen of the fourteen primitive propositions of `pm-ramified.mm`, all from the book:** inference (✱1·1), ✱1·2 to ✱1·6, ✱10·1, ✱10·11 and ✱10·12 for individuals and for predicative functions of one, and the axiom of reducibility ✱12·1 for individuals. The fourteenth, ✱12·11 for individuals, is not used.
- **Twelve rules of `setting.mm`:** the same three of ✱10, and reducibility (✱12·1 twice, ✱12·11 once), for three more kinds of variable: classes of classes of individuals, classes of these, and relations between two of them. The book's primitive propositions "are to apply to variables of any order" (p. 172); which of them to repeat, and for which kinds, was our choice. ✱13·101 is not assumed; identity is the book's ✱13·01.
- **Infinity (✱120·03, for classes of individuals), as a premise inside each of the eight statements,** not as an axiom. All the rules and this premise are true together if the individuals are the natural numbers and each kind of function has every set or relation of its kind; that is an argument on paper, not checked by a program.
- **`cv-mp`, the judgment rules and the definitions.** `cv-mp` goes from a formula to one that is the same once definitions are written out, a letter is put in, or a bound letter is renamed. What is the same in this sense is said by judgment rules, which are not in the book, and by definitions. `setting.mm` adds 49 and 201 to those of `pm-ramified.mm`. None of them asserts a formula. They are trusted.
- **No axiom of choice.** The fragment has none, and none was added. The file is not in the way: none of its 364 declarations is an axiom, so none of its proofs uses choice.

With the axiom of reducibility assumed, **nothing here says anything of Principia's logic without it.**

## What it does not say

1. **That a proposition is true.** ✱4·87 here says that in the small system of ✱1, seen as an object, a certain code is among the theorems. The proposition itself is another matter, and has its own proof.
2. **That this is a model of Lean's rules.** What was asked of each of the 364 is proved. That whatever Lean derives from them keeps its reading is not. For the numbers and the formulas there is recursion into numbers, and induction for propositions, where Lean has recursion into every type; and that it gives only one such function is not among our statements. That our list of what to ask is the right one is an argument, not a proof.
3. **Anything of a file in general,** of ✱9 or later, or of a checker. The 361 functions and theorems have a statement each, and the three data types one together.
4. **That ✱1 to ✱5 are covered whole.** The 23 propositions of our list whose proofs use the formalization's hypothesis rule are not in the first subject, and three of its 195 theorems are left out here: `PM.ofPf`, `PM.Pf.dist` and `PM.Pf.self_ctx`, which speak of lists of formulas. And 192 theorems are not 192 different results: with the definitions of the file written out they state 181 different formulas.
5. **That reducibility or infinity is needed.**
6. **That the fragment is the book's logic.** That is read, and not proved.

## Checking it

It takes Python 3.11 or later, `git`, and what [`metamath-harness/`](../metamath-harness/README.md) needs to build the verifiers. Run it in a throwaway machine or container, in this directory:

```sh
git clone -q https://github.com/willmcginnis/principia-mathematica-lean "$HOME/principia-18"
git -C "$HOME/principia-18" checkout -q 75b708345d4129b09798e006e1a4338f1f81d2fc
../metamath-harness/build_verifiers.sh "$HOME/verifiers"
python3 check_reading.py "$HOME/principia-18/metamath/pm-ramified.mm" "$HOME/interpretation" --metamath "$HOME/verifiers/bin/metamath"   # puts the database together; every line says yes
../metamath-harness/verify_matrix.sh "$HOME/verifiers" "$HOME/interpretation/matrix" "whole:accept:$HOME/interpretation/interpretation.mm" "altered:reject:$HOME/interpretation/altered.mm"   # twelve answers, as expected
python3 test_check_reading.py "$HOME/principia-18/metamath/pm-ramified.mm"   # 27 cases, each as expected
```

**What `check_reading.py` does** is what the verifiers do not. It works on the files named by their checksums, and says yes or no to each of these:

- **Nothing else is assumed.** In `setting.mm` only 213 syntax rules, the twelve rules, 49 judgment rules and 201 definitions, in `proofs.mm` nothing. Each of the twelve and of the 49 is a rule of `pm-ramified.mm` with letters of other kinds, premises and conditions on letters included, or is written out in the program. Each definition is of a sign that is new (three are of `ex`, each for a new kind of variable), by signs that stand before it, with no letter free on its right that is not on its left.
- **The statements are those of the file.** It reads the 364 records ([`star1-5-192.ndjson.xz`](../finite-tower-acceptance/files/NOTICE.txt)), makes from them the statement that each function and each theorem should have, and finds it proved and joined in one of the eight. No record is left out. What `slice` says of the three data types is compared with `reading.txt`.
- **`reading.txt` has the seven abbreviations and the 22 definitions that the program names.** With the abbreviations written out, the definitions, `codes` and `notall` are those of the Metamath text. Each of the eight statements rests on the same 26 rules that assert something.

What stays for a reader is that the rules by which it does this are right, and that `reading.txt` says what this page says of it. What `test_check_reading.py` tries are 24 altered copies, two cases with a file that is missing or another, and the files as they are.

Each step of a proof is written out, so the files are long: [`proofs.mm.xz`](proofs.mm.xz) has 1,754 theorems and is 0.9 MB, 5.6 MB unpacked; with `pm-ramified.mm` and `setting.mm` before it the database is 6.5 MB.

## What was measured

This is from a run of the published files, with the commands above as typed, in a throwaway Linux container on a shared machine (Intel Core i9-13900H). Every check passed.

- **The verifiers.** checkmm, metamath.exe, smetamath, metamath-knife, mmj2 and mmverify.py, at the versions that `metamath-harness/` pins, accept the database, each in less than 11 seconds. All six refuse the altered copy, in which `notall` says that each letter is a theorem.
- **The statements.** All 364 records are accounted for: 169 functions, 192 theorems and three data types. The 361 statements made from the file are the ones proved.
- **The rules.** Each of the eight statements rests on the same 26 rules that assert something. metamath.exe's own list for each is the same as ours, judgment rules and definitions included.
- **The controls.** `check_reading.py` notices each of the 24 changes, in the file, the rules, the definitions, the proofs' text, `reading.txt` and `declarations.tsv`, and stops at each of the two wrong files.

## What is not here

The programs that wrote the proofs. Nobody has to trust them, since the verifiers check what they wrote, but without them the proofs cannot be made again. For the 192 theorems and the 169 functions a program wrote them from the file's own proofs, with no help at single steps; those for the numbers, pairs and codes under them were written one by one, with a tool that turns steps of ordinary reasoning into Metamath.
The run in which all of it was first accepted stood on `pm-ramified.mm` of the formalization's release 7.0.0. Here it stands on that of release 18.0.0, which assumes everything that the older one does and has five definitions and some theorems more. For that, 15 labels of ours got other names; the statements and the proofs are the same.

## Licence

MIT OR Apache-2.0, at your option.
