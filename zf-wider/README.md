# The 188 propositions of ✱2 to ✱5 over the same set laws (alpha)

[&larr; back to the README](../README.md)

**ALPHA: work in progress, published as it stands.** Version 0.4.1 of a Lean development, in three packages: this one,
[`subject/`](subject) and [`link/`](link). It is a layer over [`zf-stages/`](../zf-stages/README.md), which it uses as it stands. It is milestone U2 of
[docs/progress.md](../docs/progress.md#milestones).

**The result, labelled "ZF-style axioms stated in Lean".** The subject is one file: all 188 numbered propositions of ✱2 to ✱5 that release 16.0.0 of the
[Principia formalization](https://github.com/willmcginnis/principia-mathematica-lean/tree/b5cada2) proves, with everything they use. Nothing of the formalization's text was changed, and Lean's strings are kept. Lean proves that this file has a model in every
structure with the 28 laws about sets that `zf-stages/` states, and it proves these laws for one such structure, inside Mathlib's `ZFSet`.

**It is not a result "in plain ZF".** That ZF without choice proves each of the 28 laws is an argument on paper, [docs/zf-laws.md](../docs/zf-laws.md), which no proof checker has checked. And the proof from the laws is a Lean proof: it uses Lean's logic, which is stronger than ZF.

The statement in words, and what it does not say, are on the [progress page](../docs/progress.md#the-188-propositions-of-2-to-5-over-the-same-laws).

## What is proved

In every statement `V` is a structure with the 28 laws (`[ZfStages.IndLib V]`). The file is `star2_5`, a list of 659 declaration records in Lean.

| Theorem (`subject/ZfWiderSubject/Closed.lean`) | What it says |
|---|---|
| `star2_5_types_have_values` | There is one model of the file's constants in `V`, at every level value. In it each constant's declared type denotes a type and the constant is a member of it; a definition is what its value denotes, and a recursor's rules hold. Every definition's value and every theorem's proof is a member of the set of its type too. Every `Sort n` denotes a set that is a member of the next one |
| `star2_5_consistent_constant` | No constant of the file has the type `∀ p : Prop, p` |
| `star2_5_consistent` | No closed term over the file *that may stand as a value by the condition below* has, by con-leche's rules, a type equal to `∀ p : Prop, p` |
| `star2_5_blocks` | Every inductive type is stored as its records in the file describe, on the fields that [`BlockMatches`](../proved-core/README.md) names |
| `propositions_are_theorems` | The 188 names are different, and each is the name of a theorem of the file |

- **No hypothesis is hidden in them.** That the file passes con-leche's rules is `star2_5_checks`, that it meets the condition is `star2_5_condition`; Lean's own kernel checks both, and no verdict of a program is assumed.
- **In `link/`** the first three are stated for `StageSet`, the members of V<sub>ω³</sub> in Mathlib's `ZFSet.{0}` (`star2_5_…_stageSet`). There the 28 laws are proved, so no structure is left to assume.
- **The general theorem** is `ZfStages.Wider.model_exists`: every list of declarations that con-leche's rules accept, and that meets the condition, has a model in `V`.

## The condition

A type that only says what a variable ranges over need not be a member of the set for its sort. One that is passed on as a value has to be, and for a function type that can fail ([why](../zf-stages/README.md#why-this-file-does-not-need-more)). `zf-stages/` therefore asks that a function type
`(x : A) → B` which stands where a value stands has a body `B` that does not mention `x`, and that outside `Prop` no ordinary field of an inductive type mentions an earlier one. 29 of the 659 records here fail that condition. This package lets three more kinds of function types through, each told from the form of the term, if both parts `A` and `B` pass as values themselves:

| Let through | Example | Why it is a member |
|---|---|---|
| the body is a proposition by its form | `(n : Nat) → m ≤ n` | its value is true or false |
| the domain is a proposition by its form | `(h : m < n) → motive n h` | there is at most one `h`, so at most one set to hold |
| the body has one bound for all values of the variable, plain from its form | `(b : α) → Decidable (a = b)` | the law for function spaces that `zf-stages/` has |

And in an inductive type whose sort is not literally `Prop` a field's type may mention an earlier field if it is a proposition by its form: `Fin`, `Char` and `String` have such a field. None of the 659 records fails this condition. The definition is `Shape` in [`ZfWider/Defs.lean`](ZfWider/Defs.lean), with `DeclsShape` in
[`ZfWider/Shape.lean`](ZfWider/Shape.lean).

- **Two lists of constants.** A term counts as a proposition only if the constant at its head is on a list and has all its arguments, or if it is a `∀` that ends in such a term; a second list has the families with one bound, such as `Decidable`. For this file the first has its 17 constants whose type ends in `Prop`, the second its three types whose sort is not literally `Prop` and whose fields all pass a test for proofs, by their form or as a parameter `p : Prop`:
  `Decidable`, `Bool` and `PUnit` (the last two have no fields). That none of either kind is left out is `lists_complete`. The lists need not be trusted: whatever they are, a file for which the test says yes meets the condition (`declsShapeB_sound`).
- **What stays outside.** A function type passed as a value that is of none of these kinds, such as `(x : Nat) → B x` with a variable `B`, also where `B x` is a proposition; in a type whose sort is not literally `Prop`, a recursive field that is a function; nested inductive types. The theorem about closed terms does not speak of a term that passes such a function type on.
- **What meets the condition of `zf-stages/` meets this one** (`declsShape_of_old`).

## What this is not, and the conditions

1. **Not plain ZF**, for the two reasons above.
2. **One file.** Nothing is said about the propositions after ✱5, about everything a checker accepts, or about Lean.
3. **Two gaps inside definitions and proofs**, as in `zf-stages/`: the type written on a `let` is not covered, and of a type passed as an argument it is only said that it has a value.
4. **A model, not a derivation** in Principia's system. Each of the 188 theorems says that a formula can be derived in the calculus that the formalization defines. What has a model are these Lean statements. It is not said that the formulas are true, nor that a statement is the book's. The propositions are matched by name only.
5. **About a list of declarations in Lean, not about the bytes of a file.** That the list says what the export says is the doing of the reader of [`proved-core/`](../proved-core/README.md), which is not proved here; it also writes each projection as the type's recursor (45 places), and numbers and strings as terms. As it wrote them, Lean's kernel refuses four of the records, for a universe level written in another way: `LT.lt`, `LE.le`, `Pow.pow` and `NatPow.pow`. That is known from the records of milestone EF12, of which these are a part. What Lean's kernel accepts is the proof about the list.
6. **About con-leche's rules**, from the unchanged copy in this repository. con-leche's authors do not maintain that copy, nor the edited copy of their proof in `zf-stages/`, and have not endorsed this use.

## What was measured

The figures are from this project's own run of 2026-12-27, in a throwaway Linux container, on its own copy of the code; the published files differ from that copy in comments only. The log and the script are not published. Every check passed.

- **The file** is what `lean_export_slice.py` cuts from the release's file in [`../subjects/principia-16.0.0-b5cada2/`](../subjects/principia-16.0.0-b5cada2/NOTICE.txt), for all of its names of ✱2 to ✱5 (67, 25, 58 and 38). By the count made for milestone EF12, the formalization's own list of the book's propositions has no other in these chapters. None of the 188 statements has a premise, by the program that counted them for EF12: each speaks of any formulas.
- **659 of 659** records have a derivation by con-leche's rules that Lean's kernel accepted.
- **Axioms.** Lean printed no axiom beyond `propext`, `Classical.choice` and `Quot.sound` for the 21 theorems asked, those of the table and of `link/` among them.
- **Replayed.** Lean's `leanchecker` checked 63 modules once more, a process for each: all of `ZfWider/` and of `zf-stages/`'s `ZfStages/`, those on the 188, and those at `StageSet`. What they rest on, con-leche's fragment, the proved core, `kernel-acceptance/` and Mathlib, was not replayed in this run.
- **Controls** (`ZfWiderTests/Controls.lean`, `subject/ZfWiderSubjectTests/Controls.lean`), all evaluated by Lean's kernel: each of the new kinds beside a twin that is refused; three lists that say something false are refused; the file fails the condition of `zf-stages/`, fails this one with `LT.lt` or `Decidable` left out, and fails it with a declaration added that passes a dependent product.
- **Compiled code agrees**: `wider-verdicts`, which asks the condition of each record, counts 29 that fail the older condition and none that fails this one. No theorem uses it.

## Building

The toolchain is the one named in [`lean-toolchain`](lean-toolchain) (Lean 4.36.0; install with [elan](https://github.com/leanprover/elan)). In this directory, which needs `../zf-stages/` and the copy of con-leche's fragment in `../proved-core/`:

```sh
lake build                                     # the condition and the general theorem
lake build ZfWiderTests                        # the controls, and axioms
```

In `subject/`, which also needs `../../zf-stages/subject/`, `../../proved-core/` and `../../kernel-acceptance/`, by path. The first five lines unpack the file and make it again from the release's file, with Python 3.11 or later; the third needs bash:

```sh
(cd export && xz -dkf star2-5.ndjson.xz && sha256sum -c SHA256SUMS)
xz -dc ../../subjects/principia-16.0.0-b5cada2/propositions.ndjson.xz > export/propositions.ndjson
grep -E '^PM\.\w(2|3|4|5)_' ../../subjects/principia-16.0.0-b5cada2/propositions.roots | sort | cmp - <(sort export/star2-5.roots)  # the names: all of ✱2 to ✱5
python3 -I ../../principia-file/lean_export_slice.py slice --export export/propositions.ndjson --roots export/star2-5.roots --out export/cut.ndjson --pin b5cada2
cmp export/cut.ndjson export/star2-5.ndjson    # the same file, byte for byte
lake build                                     # the records checked, the condition evaluated, the theorems
lake build ZfWiderSubjectTests                 # the controls, and axioms
lake build wider-verdicts
.lake/build/bin/wider-verdicts export/star2-5.ndjson  # the condition asked by compiled code, record by record
```

In `link/`, which also needs Mathlib at commit `fc4f59e` (tag `v4.36.0`, fetched by Lake), and the file unpacked as above:

```sh
lake build                                     # the theorems at the members of V_(ω³), and their axioms
```

The comments of the published files were rewritten from the project's work copy; the code is the same.

## Licence

Apache-2.0 only, not under the MIT option, as each file's header says: the 18 files of `ZfWider/`, most of which adapt parts of `zf-stages/` that are themselves adapted from con-leche's proof, and `Meaning.lean` in `subject/ZfWiderSubject/`. con-leche's licence is in [`LICENSE-con-leche`](LICENSE-con-leche). The packed export in `subject/export/` is a part of
the formalization's and holds text of Lean's library: Apache-2.0 only as a whole file ([`NOTICE.txt`](subject/export/NOTICE.txt)). The rest is MIT OR Apache-2.0, at your option, as all material written for this project. This project is not affiliated with or endorsed by con-leche's authors.
