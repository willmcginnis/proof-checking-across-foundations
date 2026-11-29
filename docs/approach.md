# The approach

[&larr; back to the README](../README.md)

## A fragment, not all of Lean

Proving a checker for the whole of Lean sound is a large project, and others are already
far along with it ([docs/upstream.md](upstream.md)). This work aims lower and further at
once: a checker for only the part of Lean the Principia Mathematica derivations use, proved
sound against foundations weaker than the ones upstream relies on, after a first proof on
upstream's own base.

The fragment was measured on 2026-10-15 ([docs/progress.md](progress.md)): no axioms, universe
levels up to 2, no quotients, and a short list of kernel features. In that measurement of the
build, the later blocks (✱13 to ✱25) used no kernel features beyond those the earlier blocks
already used. That is an observation about that build, not a general claim about Principia.
On it, the plan is one checker for the whole fragment, covered and proved feature by
feature, rather than one checker per part of Principia. The low-to-high
✱ order is kept for checking Principia's content on the Metamath side.

## The four lanes

| Lane | What it proves | Milestones |
|---|---|---|
| L | The checker itself, in Lean, covering the fragment one kernel feature at a time: Π types and β-reduction, proof irrelevance, structures, inductive families, universe levels, literals | K.1 to K.6 |
| Z | Soundness against plain ZF, stated in Lean. Its riskiest step is gate U: building the fragment's types and universes from the plain ZF axioms alone | U, Z |
| S | The same kind of result in Metamath's set.mm, so that Lean is not in the trust chain at all | S1, S2 |
| P | The ramified type theory of Principia Mathematica itself, in three forks: with the axiom of reducibility, without it, and without it plus extensionality | P1 |

## The order of work

At each step the work builds the least that unlocks the next step, goes on, and fills the
earlier step in afterwards. The first subject is the slice of the 195 theorems of ✱1 to ✱5
that do not use the hypothesis rule, with `String` swapped out: in the feature measurement of 2026-10-15, the one declaration in that slice that needed proof irrelevance is reached only through `String`. The full subject, with `String`,
is a later step.

The same rule orders the foundations. The first soundness proof is planned against the base
that con-leche's own proof uses, ZF without infinity and choice plus an ω-chain of
Grothendieck universes, stated in Lean
([docs/upstream.md](upstream.md)), because that is the shortest route to a first result.
Plain ZF, set.mm and the ramified theory are separate goals of equal standing, worked
beside it; none of them waits on another.

## Where trust stops

The work is done at the level of what a checker accepts. It does not verify compilers,
assemblers or hardware itself, and a machine-code-verified checker of its own is not
planned. For the question of whether a checker's binary is faithful to its proof, it relies on
upstream's three stacks, each built a different way: con-leche, written and proved in Lean;
con-ron, a Rust port whose proof goes through Aeneas; and con-agua, x86-64 machine code
whose proof rests on a model of x86-64 ([docs/upstream.md](upstream.md)). It records what each of those trusts, and will check
their proofs for itself ([docs/verification.md](verification.md)).

## What is still open

The exact statement the soundness theorem will prove is not chosen yet (milestone A). The
options run from "never accepts a proof of False", through "everything accepted is true in
a model", to "and the accepted file holds exactly the Principia statements, unchanged".
Pass conditions for the later milestones are written down before each is marked started;
code for one may come earlier, as the checker's did ([docs/progress.md](progress.md)).
