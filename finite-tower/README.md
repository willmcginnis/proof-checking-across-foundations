# What changed rules accept within N levels of types has a model in a finite tower (alpha)

[&larr; back to the README](../README.md)

**ALPHA: work in progress, published as it stands.** Version 0.4.0 of a Lean development. It is milestone FT1 of
[docs/progress.md](../docs/progress.md#milestones). Files of the Principia formalization that it applies to are in
[`finite-tower-acceptance/`](../finite-tower-acceptance/README.md).

con-leche ([leanprover/con-leche](https://github.com/leanprover/con-leche)) is a checker for Lean, written in Lean by others, with a Lean proof that, given a suitable set theory, the declarations of a file accepted in the default mode, `sorryAx` left out, have a model in it.

**The result.**

> **The general theorem.** Take con-leche's rules for Lean, and give every type that is formed a height, a number that is at most N, for an N of 1 or more. A function type has to stand strictly above its domain, unless it is a proposition; the type that the rules infer for a `fun` is not tested for this. In many places where con-leche asks that two types are equal, a sort may also stand for a higher one; the domains of function types still have to be equal. Axioms and nested inductive types are not let in, and of level parameters only the one into which a recursor eliminates ([the changes](#the-rules)). **A file of declarations that passes these rules has a model in a finite tower of sets:** the natural numbers, all sets of them, all sets of those, and so on, N + 1 times. In the model each constant is a member of what its type denotes, a definition is what its value denotes, and a recursor's rules hold, at the level numbers for which the recursors were checked. No theorem of such a file states `∀ p : Prop, p`, and none states, by its bare name, an inductive type that the file declares without constructors, parameters and indices.

**The levels here are those of Lean's types** (`Prop`, `Type`, `Type 1`, …), not the orders of Principia's ramified theory of types. Nothing
in this directory is about Principia or about orders.

**Who has checked it.** Lean's kernel checks every proof, `leanchecker` gave each module of the library to it a second time, and nanoda, a kernel that others wrote
in Rust, accepts the seven theorems [below](#what-is-proved) with everything they use. AI reviewers read the statements and the definitions; no logician and no set theorist has. Corrections, issues and pull requests are welcome.

## The tower

`T 0` is the natural numbers, and `T (k + 1)` is `T k → Prop`, all sets of members of `T k`. For N other than 0 everything lives in `Tower.V N`, which is `T (N + 1)`.
It is built in Lean, and the 27 laws of [`FiniteTower/Laws.lean`](FiniteTower/Laws.lean) are proved of it (`towerIndLib`). The law that matters most among those that differ from con-leche's: the functions from a set of level m into a set of level n are sure to be a set of level n only when m is less than n. With m = n
it fails at each level from 1 to N: some set of that level has functions into the truth values that do not form a set of it (`piSet_not_closed` in [`NotClosed.lean`](FiniteTower/NotClosed.lean)).

## The rules

[`Rules.lean`](FiniteTower/Rules.lean) and [`Checks.lean`](FiniteTower/Checks.lean) are con-leche's rules (its `whitepaper/Fragment`, at commit `4d39834`), changed so that no type higher than N can be formed. What is changed:

- to form a function type, the domain has to lie within N. If the body is a proposition, so is the function type, whatever its domain. Otherwise its height lies strictly above the domain, at or above the body, and within N. The type inferred for a `fun` is not tested for this; the domain of a `fun` has to lie within N;
- in many places where con-leche asks that two types are equal, these rules also take a part: a sort for a higher sort, also behind function types with one and the same domain (`SubTy`);
- there are no level parameters but one, the level into which a recursor eliminates; it is checked at listed numbers, 0 always among them, and a use at any other is refused. A declaration is copied for each number at which it is used. To eliminate a
  type of `Sort s` into a `Sort k` above `Prop`, N has to be at least max(s, k) + 2;
- a field that is a function into the type being defined has a domain strictly below that type's sort, unless the type is a proposition;
- no nested inductive types, no axioms, no `sorry`.

The first lines of the two files have the rest.

`Prop` stays as it is in Lean: a statement about all things of any height within N is a proposition.

## What is proved

In [`FiniteTower/Main.lean`](FiniteTower/Main.lean). `TowerChecks N elims ds` says that the list `ds` of declarations passes these rules within N levels, with recursors used at the numbers that `elims` lists. All seven ask that N is not 0.

| Theorem | What it says |
|---|---|
| `tower_model` | A list with `TowerChecks N elims ds` has a model: one member of `Tower.V N` for each constant, at the admitted numbers, which is a member of what the constant's type denotes. A definition is what its value denotes, and a recursor's rules hold |
| `no_proof_of_empty` | No theorem in such a list states, by its bare name, an inductive type that the list declares without constructors, parameters and indices, such as `False` |
| `not_every_proposition` | No theorem in it states `∀ p : Prop, p` |
| `no_proof_of_empty_of_relabels` | The same as `no_proof_of_empty`, for an ordinary file `ds`, if these rules accept a copy of it with other numbers in its sorts (`Relabels ds ds'`, [`Relabel.lean`](FiniteTower/Relabel.lean)), if no other declaration of `ds` has the empty type's name, and if that type's recursor is named otherwise. Level arguments at the name are allowed here |
| `not_every_proposition_of_relabels` | The same as `not_every_proposition`, for such a file `ds`. It asks nothing of the names |
| `no_definition_of_empty`, `no_definition_of_every_proposition` | `no_proof_of_empty` and `not_every_proposition`, said of definitions: an accepted file has no `def bad : False := …` |

Lean prints three axioms at most for them, `propext`, `Classical.choice` and `Quot.sound` (`FiniteTowerTests/Whole.lean`). They are the axioms of our proof, in Lean. An accepted file has no axiom.

Three small files show that the hypothesis can be met: `ExampleFirst.lean`, definitions and theorems within 3 levels; `ExampleInductive.lean`, an empty type, numbers, a function by recursion and two
theorems within 3; `ExampleWider.lean`, an equality with parameters and an index, and trees with a field that is a function into the type, within 4. `FiniteTowerTests/Refused.lean` shows what is
refused: any list with a theorem `∀ p : Prop, p`; a block that is not positive; a field above its type's sort; a field that is a function from a domain that is not strictly lower.

## What this is not, and the conditions

1. **Nothing about a particular file.** That a file passes these rules within some N has to be proved for that file, and not every Lean file does.
2. **Nothing about a yes of `proved-core verify`.** Its rules are con-leche's, and neither set of rules contains the other. These accept `def X : Type 1 := Prop`, which con-leche's refuse (`high_prop_accepted`, `high_prop_refused_by_con_leche`); and there is a
   file that con-leche's accept and these do not within 3 levels, whatever numbers its sorts are given (`high_refused`). Within 5 they accept it, with another number in its sorts (`high_towerChecks`).
3. **An "ordinary file" is a list of declarations in con-leche's form:** no projections, literals, mutual blocks or quotients. The step from Lean's own file to that form is in no theorem here.
4. **The proof is a Lean proof,** and Lean's logic is far stronger than the tower. The theorem bounds what an accepted file needs, not what this proof needs.
5. **A theorem whose statement is only *defined* to be the empty type** is not named by `no_proof_of_empty`. The model covers it like any other.
6. **The model is proved at the admitted numbers.** con-leche's own notion of a model asks the same at every level value.
   For a file `ds` with an accepted copy the model is of the copy; of `ds` the two exclusions are proved, and no model.
7. `LevelOracle`, in the statements, is con-leche's name for any correct way to decide when two universe levels are equal or ordered. That one exists is proved (`levelOracle_exists`).

**Trusted:** Lean's kernel, with its three axioms; and, for what the theorem is worth to a reader, that the definitions of the rules, of the tower and of a model say what this page says of them.

## What was measured

This is from a run of the published files, with the commands below as typed, in a throwaway Linux container on a shared machine (Intel Core i9-13900H), with 8 threads. Every check passed.

- **Building** took about a minute, with con-leche's fragment; the largest process used 0.5 GB.
- **Axioms.** To each of the 33 questions in `FiniteTowerTests/` Lean answered `propext`, `Classical.choice` and `Quot.sound` and no other axiom. A theorem with `sorry`, added for a test, shows in such a list.
- **Replayed.** Lean's `leanchecker` checked the 48 modules of `FiniteTower/` once more, a process for each. con-leche's fragment below them was not replayed.
- **nanoda** accepts the seven theorems of the table with everything they use, 6,278 declarations. This, the replay and the `sorry` are [`check_again.sh`](../finite-tower-acceptance/check_again.sh), which builds this package, and needs the other built ([how to run it](../finite-tower-acceptance/README.md#building)).

## Building

The toolchain is the one named in [`lean-toolchain`](lean-toolchain) (Lean 4.36.0; install with [elan](https://github.com/leanprover/elan)). In this directory, which needs only the copy of con-leche's fragment in `../proved-core/`:

```sh
lake build                                         # the tower, the rules, the theorems and the three examples
lake env lean FiniteTowerTests/FirstCut.lean       # the axioms under the theorem for files without inductive types
lake env lean FiniteTowerTests/Whole.lean          # the axioms under the whole theorem
lake env lean FiniteTowerTests/Refused.lean        # what the rules refuse
```

## Files

`Tower/` the tower and its laws · `Rules.lean`, `Checks.lean` the rules · `Model/IsModel.lean` what a model is · `Model/` the proof · `First.lean` the theorem for files without inductive types ·
`Main.lean` the whole · `Relabel.lean` a file with other numbers in its sorts · `Example*.lean` the examples.

The names and the comments of the published files were changed from the project's work copy; the rest of the code is the same.

## Licence

`Model/`, with `Rules.lean`, `Checks.lean`, `Laws.lean`, `First.lean`, `Main.lean` and `Tower/Instance.lean`, adapts con-leche's text, much of it by way of [`bounded-fragment/`](../bounded-fragment/README.md) and [`zf-stages/`](../zf-stages/README.md), and is under Apache-2.0 only,
as the header of each says; con-leche's licence is in [`LICENSE-con-leche`](LICENSE-con-leche). The rest is MIT OR Apache-2.0, at your option. This project is not affiliated with or endorsed by con-leche's authors.
