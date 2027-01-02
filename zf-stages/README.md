# The first subject over stages of the cumulative hierarchy (alpha)

[&larr; back to the README](../README.md)

**ALPHA: work in progress, published as it stands.** Version 0.1.0 of a Lean development, in three
packages: this one, [`subject/`](subject) and [`link/`](link). It is about one file only, the first
subject: 195 of the 218 theorems of ✱1 to ✱5 on this project's list, with everything they use,
`String` swapped for `Nat`, 399 declarations. It is milestone U of
[docs/progress.md](../docs/progress.md#milestones). [`zf-wider/`](../zf-wider/README.md), a package of its own over the same laws, does the same for the 188
propositions of ✱2 to ✱5 of a newer release, with a weaker condition than the *shape* below.

**The result, labelled "ZF-style axioms stated in Lean".** The package states a set interface: 28 laws
about stages of the cumulative hierarchy, in place of the universes that con-leche's proof uses. None of the laws
is replacement or choice, and none asks for an inaccessible cardinal. Lean proves that in every structure satisfying the
interface, the first subject has a model at every level value: each of its constants lies in the set its type
denotes. One such structure is built, inside Mathlib's `ZFSet`.

**It is not a result "in plain ZF".** That ZF without choice proves each of the 28 laws is an
argument on paper, [docs/zf-laws.md](../docs/zf-laws.md). No proof checker has checked it. And the proof from
the laws is a Lean proof: it uses Lean's logic, which is stronger than ZF.

## What is proved

In every statement `V` is a structure satisfying the interface (`[ZfStages.IndLib V]`,
[`ZfStages/Stages.lean`](ZfStages/Stages.lean)). None assumes that a program accepts the file: that the
file's declarations pass con-leche's checks is proved, as in
[`kernel-acceptance/`](../kernel-acceptance/README.md).

| Theorem (`subject/ZfStagesSubject/Closed.lean`) | What it says |
|---|---|
| `firstSubject_has_model` | The file's constants have a model in `V`, at every level value; and every inductive type is stored as its records in the file describe, on the fields [`BlockMatches`](../proved-core/README.md) names |
| `firstSubject_types_have_values` | In one such model, for every constant and all level values: its declared type is well formed and denotes a type, and the constant is a member of it. The six inductive types and `List` eliminated into every sort are among them. The same holds of every definition's value and of each of the 195 proofs. Every `Sort n` denotes a set that is a member of the next one |
| `firstSubject_consistent_constant` | No stored constant has the type `∀ p : Prop, p` |
| `firstSubject_consistent` | No closed term *of the value shape* (below) has, by the fragment's rules, a type equal to `∀ p : Prop, p` |

In `link/ZfStagesLink/`:

- `StageSet` is the type of members of V<sub>ω³</sub> in Mathlib's `ZFSet.{0}`, and `StageSet.instIndLib` proves all 28
  laws of it. So the interface is not empty, given Lean and Mathlib.
- The four theorems at `StageSet` (`…_stageSet`, in `FirstSubjectStageSet.lean`) have no structure left to
  assume. The last two do not mention one.
- The controls (`link/ZfStagesLinkTests/StageSetControls.lean`) show that the structure is weaker than what con-leche asks for:
  con-leche's law for products is false in it, so its class `Fragment.SetLib` has no instance with the same
  membership, stages and function spaces (`no_conLeche_SetLib`); and replacement fails in it
  (`no_image_of_omega`).

The general theorem is `ZfStages.model_exists`: every list of declarations that con-leche's rules accept, and that has
the shape below, has a model in `V`.

## Why this file does not need more

con-leche's proof makes every type a member of the set for its sort, so each such set has to be closed under
products over arbitrary families of its members. In ZFC, a stage V<sub>λ</sub> with λ above ω that is closed in this way has
λ inaccessible (our derivation, on paper). But membership is needed only where a type is passed on as a value: as an argument, say, or as what a
function returns. Where a type only says what a variable ranges over, it has to denote a
type, but that type need not be a member of the set for its sort.

So the theorems here ask for a *shape* (`DeclShape`, defined in full in [`ZfStages/Shape.lean`](ZfStages/Shape.lean)). Its main parts:

- a `∀`-type passed as a value has a body that does not mention its variable (a term with this property is
  *of the value shape*);
- in an inductive type whose sort is not literally `Prop`, each ordinary field's type is itself of the value shape and
  mentions no earlier field, and no recursive field is a function;
- no nested inductive types.

Lean's kernel evaluates the check of this shape on the first subject and it passes (`firstSubject_shape`). The
one-line definition `fun (A : Type) (B : A → Type) => (a : A) → B a` fails it, and so do dependent pairs in
`Type`. The proof is an edited copy of con-leche's, by way of [`bounded-fragment/`](../bounded-fragment/README.md);
con-leche's rules themselves are imported from the unchanged copy in this repository.

## What this is not, and the conditions

1. **Not plain ZF**, for the two reasons above.
2. **One file.** Nothing is said about the other files that this repository has theorems about, about everything a checker accepts, or
   about Lean. Files that fail the shape are outside the theorem; it does not show that they have no such model.
3. **Two gaps inside definitions and proofs.** The type written on a `let` is not covered, and of a type passed as an argument it is
   only said that it has a value.
4. **A model, not a derivation** in Principia's system.
5. **About con-leche's rules, not about a program.** It does not say that the proved core or the older program in
   [`checker/`](../checker/README.md) accepts the file. This project has no soundness proof of the older program.
6. **Outside Lean**, as for the other results about this file: that the term
   `bounded-fragment/link/BoundedFragmentLink/FirstSubject/Decls.lean` is what the file says; how the file was cut and `String`
   swapped; and that the terms put in place of its two projections mean the same
   ([kernel-acceptance/README.md](../kernel-acceptance/README.md)).
7. **An edited copy.** con-leche's authors do not maintain this copy of their proof and have not endorsed this
   use.

## What was measured

The figures are entered by hand from the logs of this project's runs, in throwaway Linux containers.
The logs and the script that ran them are not published. The last of the runs made 44 checks, those of
the others among them, and all passed. The same checks were then run on the published copy: 44, all passed.

- **Axioms.** Lean printed no axiom beyond `propext`, `Classical.choice` and `Quot.sound` for the main theorems
  of the three packages, the structure and its controls. A planted `sorry` and a planted axiom were each refused by the script that reads
  these lines.
- **Same definitions as con-leche's.** A Lean program (`ZfStagesTests/DefinitionGate.lean`) compared 46 pairs of
  declarations, ours and con-leche's: those that the general theorem's statement reaches, and those that a list of
  definitions named in the program reaches, what a model is among them. Of the 46, 36 are definitions, compared as terms; 8 are
  operations of the class, compared by type; 2 are the classes, compared field by field (below). They are the same, up to the namespace and the class.
  Binder names and annotations, metadata and proofs were not compared. The statement of `model_exists` is con-leche's with one hypothesis added, the shape. The
  program also sorts the laws against con-leche's: 20 the same, 3 the same with a premise that some values lie
  in one stage, 2 weaker, 3 new (`exists_univ`, `app_mem_univ`, `hull`).
- **What must fail, fails.** Five files in `MustFail/`, each with a twin that differs in one line and compiles: an
  added law of replacement; a second added hypothesis; a changed definition; the general theorem used without
  the shape; con-leche's law for products derived from this interface.
- **Replayed.** Lean's `leanchecker` re-checked the module of the closed theorems and everything it imports outside
  Lean's own library, 119 modules (120 in the run on the published copy, since the packages it builds on
  have one module more), one process per module, and the four modules of `link/`. Mathlib's modules
  were compiled from source and not replayed.
- **378 of 378** records of the file were accepted by Lean's kernel, as in `kernel-acceptance/`.
- **Same code as the work copy**: the published files equal the project's own copy with comments removed.

## Building

A reader can rebuild everything from the term `Decls.lean` on, and the tests below. The file that this term was read from is
[here](../finite-tower-acceptance/files/NOTICE.txt) since release 0.27.0 (`star1-5-195.ndjson`). The replay is done by this project's build
script, which is not published.

The toolchain is the one named in [`lean-toolchain`](lean-toolchain) (Lean 4.36.0; install with
[elan](https://github.com/leanprover/elan)). In this directory, which needs only the copy of con-leche's
fragment in `../proved-core/`:

```sh
lake build                                     # the interface and the general theorem
lake build ZfStagesTests                       # the comparison with con-leche's definitions, and axioms
lake env lean MustFail/GateReplacementLaw.lean           # must fail: a law of replacement added
lake env lean MustFail/GateReplacementLawTwin.lean
lake env lean MustFail/GateStatementDiffers.lean         # must fail: a second hypothesis added
lake env lean MustFail/GateStatementDiffersTwin.lean
lake env lean MustFail/GateDefinitionDiffers.lean        # must fail: a definition changed
lake env lean MustFail/GateDefinitionDiffersTwin.lean
lake env lean MustFail/ModelNeedsShape.lean              # must fail: no shape hypothesis
lake env lean MustFail/ModelNeedsShapeTwin.lean
lake env lean MustFail/FunctionSpaceNeedsOneStage.lean   # must fail: con-leche's law for products
lake env lean MustFail/FunctionSpaceNeedsOneStageTwin.lean
```

In `subject/`, which also needs `../proved-core/`, `../kernel-acceptance/` and one module of
`../bounded-fragment/link/`, by path:

```sh
lake build                                     # the closed theorems, their axioms, the controls of the shape
```

In `link/`, which also needs Mathlib at commit `fc4f59e` (tag `v4.36.0`, fetched by Lake):

```sh
lake build                                     # the structure in ZFSet, with every law proved
lake build ZfStagesLinkSubject                 # the four theorems at that structure
lake build ZfStagesLinkTests                   # the controls
```

These commands were run as typed on a fresh copy of the published files, and each came out as its
comment says. On a machine with other work running and 8 processor threads the first took a minute and a half, `subject/` under one
minute, and `lake build` in `link/` two and a half minutes. In that run no Mathlib module was built from source: Mathlib's
prebuilt cache was used. In the run of all the checks 716 Mathlib modules were built from source.

The comments of the published files were rewritten from the project's work copy; the code is the same
(*What was measured*).

## Licence

Apache-2.0 only, not under the MIT option, as each file's header says: the 29 modules of `ZfStages/` that are edited
copies of con-leche's fragment, and the files that adapt passages of it or restate its statements (`Stages.lean` and `Shape.lean` in
`ZfStages/`, the two files of `ZfStagesTests/`, `EndToEnd.lean` and `TypesHaveValues.lean` in `subject/ZfStagesSubject/`,
`link/ZfStagesLinkTests/StageSetControls.lean`, and the ten files of `MustFail/`). con-leche's licence is in [`LICENSE-con-leche`](LICENSE-con-leche). The rest is
MIT OR Apache-2.0, at your option, as all material written for this project. This project is not affiliated with
or endorsed by con-leche's authors.
