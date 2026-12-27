# Why ZF proves the laws of `zf-stages/`: an argument on paper

[&larr; back to the README](../README.md)

[`zf-stages/`](../zf-stages/README.md) states a set interface in Lean, as 28 laws, and proves from
them that the first subject has a model. [`zf-wider/`](../zf-wider/README.md) starts from the same laws, with none added, for the 188 propositions of
✱2 to ✱5 of the Principia formalization's release 16.0.0. This page argues that ZF without the axiom of choice
proves each of the 28 laws, for one named set.

**No proof checker has checked this argument.** It was read line by line, and all 28 laws were checked one by one in more
than one separate review; these were this project's own reviews. We know of no mathematician outside the project who has
read it. Milestone U's clause "every law is a theorem of ZF" rests on this page and on nothing else. Milestone U2 rests on it in the same way. What Lean checked is
separate: that the laws hold of a set built in Mathlib's `ZFSet`. Lean's own logic is stronger than ZF, so that does not
show that ZF proves them.

The laws, with their names, are in
[`Stages.lean`](../zf-stages/ZfStages/Stages.lean).

## Set-up

Everything below is meant to go through in ZF: no axiom of choice, no inaccessible cardinal.
Replacement and infinity are used once, to know that the ordinals ω²·n and ω³ and the sets
V<sub>α</sub> for α ≤ ω³ exist.

- *M* = V<sub>ω³</sub>, and rk is the rank. Facts used: V<sub>α</sub> is transitive; x ∈ V<sub>α</sub> exactly when
  rk x < α; rk V<sub>α</sub> = α; y ⊆ x gives rk y ≤ rk x; y ∈ x gives rk y < rk x.
- The Kuratowski pair is (a, b) = {{a}, {a, b}}, of rank at most max(rk a, rk b) + 2, and
  (a, b) = (c, d) only if a = c and b = d.
- pt = {{∅}}, of rank 2; one = {pt}.
- `univ 0` is the power set of {pt}, and `univ n` = S<sub>n</sub> = V<sub>ω²·n</sub> for n ≥ 1. Since ω²·n is a limit
  of limit ordinals, ρ < ω²·n gives ρ + ω < ω²·n (\*). The ordinals ω²·n are cofinal in ω³.
- A function F is *bounded on* A if there is one n with F a ∈ `univ n` for every a ∈ A. The same is said of a family B of
  sets B a, the *fibres*.

The operations, each defined outright, so that nothing is chosen:

- `sep A P` = {z ∈ A : P z}.
- `graph F A` = {(a, F a) : a ∈ A} if F is bounded on A, and {(a, pt) : a ∈ A} if not. In both
  cases it is a subset of A × S<sub>n</sub> for some n, so it exists by separation and has rank below ω³.
- `piSet A B` = the set of all graphs of functions f on A with f(a) ∈ B a, if B is bounded on
  A; if not, the same with every B a replaced by {pt}. It is a subset of the power set of A × S<sub>n</sub>,
  so it is in *M*.
- `app f a` = the y with (a, y) ∈ f if there is exactly one, and pt if not.
- `tuple [x₁, …, xₖ]` = (x₁, (…, (xₖ, ∅))); `tag i x` = (i + 1, x), with i + 1 the von Neumann
  numeral.

## The laws

Each law is stated with its premises, as in the Lean file, and then argued for. Here m, n, i, j are natural
numbers, P is a predicate on *M*, F and B are functions from *M* to *M*, and the other letters are members of *M*.

**Sets and stages.**

- `ext`: sets with the same members are equal. *Why:* members of members of *M* are in *M*, so extensionality of sets gives it.
- `mem_sep`: the members of `sep A P` are the z ∈ A with P z. *Why:* {z ∈ A : P z} ⊆ A, so its rank is no larger. P is a
  subset of *M*, hence a set, so this is one instance of separation with a parameter.
- `mem_one`: the only member of `one` is pt. *Why:* pairing.
- `mem_univ_zero`: T ∈ `univ 0` exactly when every member of T is pt. *Why:* `univ 0` is the power set of {pt}.
- `univ_mem_succ`: `univ n` ∈ `univ (n+1)`. *Why:* rk S<sub>n</sub> = ω²·n < ω²·(n+1), and `univ 0` has finite rank.
- `univ_mono`: if m ≤ n, every member of `univ m` is in `univ n`. *Why:* V<sub>α</sub> ⊆ V<sub>β</sub> for α ≤ β, and members
  of `univ 0` have finite rank.
- `exists_univ`: every x is in some `univ n`. *Why:* rk x < ω³, so rk x < ω²·n for some n.
- `univ_trans`: if n ≥ 1, A ∈ `univ n` and x ∈ A, then x ∈ `univ n`. *Why:* V<sub>α</sub> is transitive. (At n = 0 the law
  would be false: pt ∈ {pt} ∈ `univ 0`, and pt is not a subset of {pt}.)
- `mem_univ_of_sub`: if A ∈ `univ n` and every member of B is in A, then B ∈ `univ n`. *Why:* subsets do not raise the rank;
  at n = 0, a subset of a subset of {pt} is one.

**Functions.**

- `app_graph`: if F is bounded on A and a ∈ A, then `app (graph F A) a` = F a. *Why:* (a, F a) ∈ `graph F A`, and because
  pairs are injective it is the only pair there with first component a.
- `graph_mem_piSet`: if B is bounded on A, and F x ∈ B x for every x ∈ A, then `graph F A` ∈ `piSet A B`. *Why:* if
  every B x is in `univ n`, then every F x is in S<sub>max(n,1)</sub> by transitivity. So F is bounded on A, its graph is
  the real one, and it is in the product by definition.
- `app_mem_piSet`: if B is bounded on A, f ∈ `piSet A B` and a ∈ A, then `app f a` ∈ B a. *Why:* f is the graph of a
  function with values in the fibres.
- `graph_app_eq`: if f ∈ `piSet A B`, then `graph (x ↦ app f x) A` = f. B need not be bounded. *Why:* f is the graph
  of a function with values in the fibres B a if B is bounded on A, and in {pt} if not. Either way its values are bounded on A and
  x ↦ `app f x` returns them.
- `graph_congr`: if F x = F′ x for every x ∈ A, then `graph F A` = `graph F′ A`. `piSet_congr`: if B x = B′ x for every x ∈ A,
  then `piSet A B` = `piSet A B′`. *Why:* the definitions, and the question whether F or B is bounded on A, look only at arguments in A.
- `graph_dom_unique`: if `graph F A` = `graph F′ A′`, then A = A′. *Why:* A is the set of first components, in the unbounded
  case too.
- `piSet_mem_univ`: if n ≥ 1, A and C are in `univ n`, and B x ⊆ C for every x ∈ A, then `piSet A B` ∈ `univ n`. *Why:* the
  fibres are subsets of C ∈ S<sub>n</sub>, so they are members of S<sub>n</sub>, and B is bounded on A. Every member of the product is a
  subset of A × C, and with ρ = max(rk A, rk C) every such subset has rank at most ρ + 2. So the product has rank at most
  ρ + 3 < ω²·n.
- `app_mem_univ`: if n ≥ 1 and f ∈ `univ n`, then `app f a` ∈ `univ n`, for every a. *Why:* if (a, y) ∈ f then
  y ∈ {a, y} ∈ (a, y) ∈ f, and S<sub>n</sub> is transitive; the value pt has rank 2.

**The point.** The only member of pt is {∅}, and the only member of that is ∅. Both members of a pair
are non-empty sets, so ∅ is not a member of a pair, {∅} is not a pair, and ∅ is not a pair.

- `app_pt`: `app pt a` = pt for every a. *Why:* pt has no pair among its members.
- `graph_ne_pt`: no graph is pt. *Why:* every member of a graph is a pair, and pt has the member {∅}, which is not.
- `graph_not_mem_pt`: no graph is a member of pt. *Why:* the only candidate, {∅}, has the member ∅, which is not a pair.
- `pt_not_mem_univ_zero`: pt ∉ `univ 0`. *Why:* {∅} ∈ pt and {∅} ≠ pt.
- `pt_subsingleton`: any two members of pt are equal. *Why:* it has one member.

**Tuples, tags, closed sets.**

- `tuple_inj`: finite lists with the same tuple are equal. *Why:* by induction on the length, since pairs are injective and ∅ is not a pair.
- `tag_inj`: if `tag i x` = `tag j y`, then i = j and x = y. *Why:* pairs are injective, and so is i ↦ i + 1 on numerals.
- `tag_ne_pt`: `tag i x` ≠ pt. *Why:* a pair (a, b) equals {{∅}} only if {a} = {∅}, that is a = ∅; and i + 1 ≠ ∅. (With
  the numeral i in place of i + 1 the law fails: (∅, ∅) = pt.)
- `tag_not_mem_pt`: `tag i x` ∉ pt. *Why:* {∅} is not a pair.
- `hull`: if n ≥ 1 and finitely many sets X are given, each in `univ n`, then there is a Y ∈ `univ n` that includes each X,
  contains the tuple of every finite list of its members, and contains `tag i x` for every i and every x ∈ Y. *Why:* let
  ρ < ω²·n be the largest of the ranks of the X (0 if there are none), and Y = V<sub>ρ+ω</sub>. By (\*) Y ∈ S<sub>n</sub>. Each X has
  rank at most ρ, so X ⊆ V<sub>ρ</sub> ⊆ Y. ρ + ω is a limit above every finite ordinal, so Y contains ∅ and the numerals
  and is closed under pairs, hence under tuples and tags. Y is defined from the ranks, not chosen.

**One sentence, not a schema.** "For every predicate P on *M*" and "for every function F from *M* to
*M*" quantify over subsets of *M* and of *M* × *M*, which are sets. So "*M* with these operations satisfies the
interface" is a single sentence of set theory, and the argument above is meant as a ZF proof of it.

## What the weaker condition of `zf-wider/` asks of this page

Nothing new, as far as we can see. The 28 laws are imported as they stand, so the argument above serves for both. What is new there is in the Lean proof from the laws: at several places it needs that the values of a family lie in *some* one set of a stage. That there is such a bound is used only
to show that a set which is given outright, a function space or a least closed family, is a member of the stage; no bound is chosen, and the set does not depend on it. By our reading that carries over to ZF as the rest does. No machine checked that, and the two steps named below stand in this proof as well.

## What this does not give

It argues that ZF proves that the interface has a model. That everything Lean derives *from* the
interface could also be derived in ZF is a further claim, with less to support it: we read the
Lean proof for it, and no machine checked it. By that reading the proof uses the structure, functions
and predicates on it, natural numbers, finite lists and terms, all of which are sets here, and no Lean
universe above the structure's own.

Two steps of the Lean proof have the form of a choice. A ZF version would have to treat them apart, and we have not
written one. (A *recursor* is the function that defines by recursion on an inductive type. Its *motive* says in which type
the result for each argument lies.)

In both packages:

- `pickMem` picks a member of the motive's value at each argument of a function-valued field. The lemma that uses it,
  `motive_inhabited`, is stated for any motive whose values are types. The proof applies it only where they are
  propositions, and there the only member to pick is the point. A ZF version would state the lemma for that case.
- `recSem` picks a value that the recursion's graph relates to an argument. Its lemma `RecGraph_recSem` asks only that some
  value exists, and in that generality it does not carry over to ZF without choice. A ZF version could take the unique
  value where there is exactly one, and the point elsewhere. Its recursion laws would then have to be proved from uniqueness
  (`RecGraph_fun`), which the proof has for fitting parameters where the elimination is not into `Prop`; into `Prop` the
  recursor is the point. The bound on the recursor's value (`recSem_mem_univ`), which the Lean proof has at all arguments,
  would need a proof of its own.
