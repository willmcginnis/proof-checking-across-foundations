# The approach

[&larr; back to the README](../README.md)

Where this page speaks of a yes of `proved-core verify` and names no kind, it is one by con-leche's rules. The second kind, with structure eta, is [on the progress page](progress.md#a-second-kind-of-yes-structure-eta).

## A fragment, not all of Lean

Proving a checker for the whole of Lean sound is a large project, and others are already
far along with it: several of their verified checkers read all of Mathlib ([docs/upstream.md](upstream.md)). This work aims lower and further at
once: a checker for only the part of Lean the Principia Mathematica derivations use, first proved
sound on upstream's own base, and then, as further goals, soundness results against other
foundations. The plain ZF goal is for one named file, not for every file the checker accepts.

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
| Z | Soundness against plain ZF, stated in Lean. Its riskiest step was gate U: giving the first subject's types and universes values in sets that ZF has. Gate U is met, one of its clauses by an argument on paper ([below](#pass-conditions-for-gate-u-lane-z-and-lane-p)), and so is U2, for a second file | U, U2, Z |
| S | It compares statements: does each of Principia's propositions of ✱1 to ✱5, as formalized, match an assertion (a theorem, an axiom or the rule) of set.mm, the main library of Metamath? Shown for one so far (S1); the table for all of them is in progress (S2). This is not about a proof checker. A soundness result in set.mm belongs to lane Z's later goal ([below](#pass-conditions-for-lane-s)) | S1, S2 |
| P | The ramified type theory of Principia Mathematica itself, in three forks: with the axiom of reducibility, without it, and without it plus extensionality | P1, P |

## The order of work

At each step the work builds the least that unlocks the next step, goes on, and fills the
earlier step in afterwards. The first subject is the slice of 195 of the 218 theorems of ✱1 to ✱5
on this project's list, those that do not use the hypothesis rule, with `String` swapped for `Nat`: in the feature measurement of 2026-10-15, the one declaration in that slice that needed proof irrelevance is reached only through `String`. The step after it
is the same slice with `String` kept, then ✱9; since release 0.11.0 both programs cover the
first subject, that slice with `String` kept, and 27 of ✱9's 28 propositions, with ✱9·31 absent in every form and `String` swapped for `Nat` (milestones PC4, BF2 and BF3, [docs/progress.md](progress.md#new-in-release-0110)). The file
with all 28 (✱9·31 only under the definitions as printed) is accepted by the proved core since release 0.16.0 and not by the checker. Since release 0.14.0 Lean proves theorems of the same kinds about it without assuming that a program accepts it
(milestone BF5, [docs/progress.md](progress.md#new-in-release-0140)). Since release 0.15.0 there is also a theorem about every
file with neither an axiom nor a quotient constant (below, a *plain file*) that `proved-core verify` says yes to, below a universe bound of 3 or 4 (milestone EF1,
[docs/progress.md](progress.md#one-theorem-for-every-file)). Since release 0.16.0 that command says yes, with ten times the usual work budget, to one file
with 2,231 of the 2,282 theorems whose names begin with `PM.` in the formalization's release 3.0.0 (milestone EF3, [docs/progress.md](progress.md#2231-theorems-of-the-principia-formalization-in-one-file)). For this the proved core
was rebuilt, and it no longer follows the checker in `checker/` step by step. Since release 0.17.0 the command and the theorem also cover files with Lean's three standard axioms
and its quotient constants (milestone EF4, [docs/progress.md](progress.md#files-with-leans-own-axioms)). Since release 0.18.0 the theorem is about the bytes of the file, so that for a yes of the command the program's reader is no longer trusted (milestone EF5, [docs/progress.md](progress.md#a-yes-is-about-the-bytes-of-the-file)). Since release 0.19.0 points 1 to 4 of the theorem of milestone EF1 are proved for the declarations of two chapters of the formalization, ✱2 and ✱54, without assuming a program's verdict (milestone EF7, [docs/progress.md](progress.md#two-chapters-with-a-proof-that-leans-own-kernel-checked)), and since release 0.22.0 for those of all numbered propositions that its release 16.0.0 proves (milestone EF12). Since release 0.21.0 the command has a second kind of yes, for files that need structure eta, a rule that con-leche's fragment does not have; the rule is proved sound here (milestone EF9, [docs/progress.md](progress.md#a-second-kind-of-yes-structure-eta)). Since release 0.22.0 it takes files with opaque constants, whose values it hides from what follows them (milestone EF11, [docs/progress.md](progress.md#opaque-constants)).

The same rule orders the foundations. The first soundness proof is planned against the base
that con-leche's own proof uses, ZF without infinity and choice plus an ω-chain of
Grothendieck universes, stated in Lean
([docs/upstream.md](upstream.md)), because that is the shortest route to a first result.
Plain ZF, set.mm and the ramified theory are separate goals of equal standing, worked
beside it; none of them waits on another.

## Pass conditions for gate U, lane Z and lane P

Gate U was met on 2026-12-22 as worded below. That wording was last changed on 2026-12-21, the day the work on it
began, when `List` at level 0 was added to what it asks. For lane Z and
lane P this is proposed wording: neither milestone is started, and the wording can still change before one is. Each names
the theory in which a model that makes the checker's verdicts true would be built. What
existed before gate U was met (milestones PC2 and PC3) is conditional: a model in any `V` equipped with an
instance of con-leche's set-theory class `ConLeche.SetTheory`, or of its chain of
universes `UnivLib`, of which neither con-leche's fragment at the pinned commit nor this
project supplies one. Milestones BF1 and BF2 add, for three named files only, a model in Mathlib's
`ZFSet.{3}` at bound 3 with no assumed instance, given acceptance by the compiled proved
core, constants with level parameters only at listed level values. BF3 adds, under the same condition and
within a stated bound, that no closed term proves `False` after each file. BF4 removes that condition
for the three files: Lean proves instead that their declarations follow the rules of con-leche's fragment. BF5 proves the same for a
fourth file, all 28 propositions of ✱9 (✱9·31 only under the definitions as printed). EF1 has a model with no assumed instance, at a limited range of level values, for every plain
file that `proved-core verify` says yes to, and EF2 the same for the four files with no program involved. By themselves, BF1 to BF5 leave a false equation such as
`0 = 1` open ([why](progress.md#what-the-older-theorems-leave-open)); EF1 and EF2 exclude it, for the equations that the
[full statement](progress.md#one-theorem-for-every-file) names. All of these are
built in Lean's type theory and are not results about plain ZF. Nor is what met gate U: that ZF
proves its laws is argued on paper only, and the proof from them uses Lean's logic.

The subject in each of the three wordings below is the first subject, the
399-declaration slice of ✱1 to ✱5, named by its sha256. Each wording fixes the claim, the evidence, and what counts as an
honest negative result.

**Gate U.** (Its first heading was "the subject's types and universes built from plain ZF", which claims too much;
the milestone's present title says what was shown.) One of:

1. a written set interface whose every law is a theorem of ZF (stages of the cumulative
   hierarchy in place of universes; no inaccessible cardinal; no choice), together with a
   proof checked by Lean, with no `sorry` and no axiom beyond Lean's standard three, that
   each type the subject reaches has a value in it: the sorts at levels 0 to 3 (the
   subject's own sorts reach level 2; level 3 is the type of a level-2 sort), the six
   inductive types, and `List` eliminated at levels 0, 1 and 2; or
2. a located failure: one named declaration of the subject and one named rule, with a
   written, reviewed argument that no such interface can give that declaration's type a
   value.

An instance of con-leche's own interface does not count, since its laws include the strong
ones; nor does a claim about Lean in general.

*Outcome, 2026-12-22: the first branch, by [`zf-stages/`](../zf-stages/README.md).* Its label is "ZF-style axioms
stated in Lean". The set interface, the values of the types and the sorts, and the axioms are checked by Lean. **The clause
that every law is a theorem of ZF is met by an argument on paper, [docs/zf-laws.md](zf-laws.md), and by nothing
more:** no proof checker has checked it. And the proof from the laws is a Lean proof; that ZF could carry it out was only
read, not checked.

*Since 2026-12-27 a second file has a model over the same laws (milestone U2):* the 188 numbered propositions of ✱2 to ✱5 of the formalization's release 16.0.0, unchanged, by
[`zf-wider/`](../zf-wider/README.md), which asks a weaker condition of a file. The label and the argument on paper are the same ([docs/progress.md](progress.md#the-188-propositions-of-2-to-5-over-the-same-laws)).

**Lane Z: soundness against plain ZF.** First stage: a Lean development with no `sorry` and
no axiom declaration, its printed axioms limited to Lean's standard three, proves that,
for the first subject, in any structure satisfying the gate-U interface, the declarations
the checker accepts have a model, so the file does not prove `False`. This is for that
file only, not every file the checker accepts; the reason is in the note on
`ms-fragment-zf` in
[docs/progress.md](progress.md#checking-work-for-the-principia-formalization). The result is
labelled "ZF-style axioms stated in Lean", not "plain ZF". The goal is the same statement
strengthened in three ways, each reported separately when it lands: every accepted theorem
is true in the model; the
accepted file is shown to hold exactly the pinned Principia statements, unchanged; and
every use of Separation and Replacement in the Lean proof is a listed first-order
instance, with the interface's laws each proved in set.mm, where the full axiom list of
each proof is read by two programs that agree. If gate U ends in a located failure, lane Z
closes as "not possible for this subject as stated", with that failure as its evidence.
The checker that does the accepting is the one the proof is about; while that is a
re-implementation and not the checker in `checker/`, the label says so.

Milestone Z stays "not started". `zf-stages/` does prove, for this file and any structure satisfying the interface, that it has
a model and that no constant in it, and no closed term of a stated shape, proves `False`: from con-leche's rules with no
program assumed, and also from acceptance by the re-implementation in `proved-core/`. But the first stage, as worded above,
sets no such limit on the terms: it says that the file does not prove `False`. Nothing there is about the checker in
`checker/`. The laws in set.mm belong to the later goal, and none has been proved there.
Milestone U2 changes none of this: it is about another file, it too speaks only of closed terms that meet a condition, and it says nothing of a program.

**From truth in a model to a derivation: an unproved step.** The subject's theorems are
about `PM.Thm φ` (for example, after introducing `p` and `q`, `PM.t2_02` concludes
`PM.Thm (PM.s2_02 p q)`), where `PM.Thm` is the subject's inductive type of derivations in
Principia's system. That an accepted `PM.Thm φ` is true in a model does not by itself give
a derivation of φ: that needs a further lemma, taking an element of the model's
interpretation of `PM.Thm φ` back to a derivation, and this project has not proved one,
for any model. So "every accepted theorem is true in the model", here and in lane P
below, is a statement about the model only until that lemma exists. Another
route to the same conclusion needs no model: for the first subject's 195 theorems,
[`derivation-certificates/`](../derivation-certificates/README.md) proves each of the
195 statements (171 derivable formulas, 22 derived rules, 2 statements about every list of
hypotheses) in a hand-written copy of `PM.Thm`'s system, 193 of them from
certificates checked by a small checker that is proved sound and 2 by induction from
those, and proves that copy equivalent to `PM.Thm`. For those
195 statements that gives what the model route lacks, checked by Lean's kernel. It says nothing about the proof
checker: it is not the missing lemma, which stays unproved.

**Lane P (milestone P): soundness against the ramified theory of Principia.** With
reducibility, all of:

1. Principia's primitive propositions (those of ✱1, then ✱9's or ✱10 and ✱11's, then
   ✱12·1 and ✱12·11) and identity (✱13) exist as a formal system that six Metamath
   verifiers accept, with ✱12·1 and ✱12·11 each separately named. The wording names which
   quantifier base is used and which reading of orders. The axiom of infinity is not among
   Principia's primitive propositions: it is carried as a named hypothesis, or as a named
   added axiom in a separate, labelled file.
2. A machine-checked proof, whose only assumptions are that system's primitive
   propositions and the listed hypotheses, through an encoding that is written down and
   reviewed, that the first subject's accepted declarations have a model: first that the
   file does not prove `False`, then that every accepted theorem is true in the model
   (which gives a derivation of φ from an accepted `PM.Thm φ` only with the unproved
   lemma described under lane Z).
3. An audit printed as three lists, read from the proof by a program: Principia's
   primitive propositions used (✱12·1 and ✱12·11 shown separately), hypotheses added to
   Principia used, and definitions used.

Without reducibility: the same three points with ✱12·1 and ✱12·11 absent from the audit,
or a located failure (the named declaration and rule at which the construction needs
reducibility, with a reviewed argument), labelled with the reading of orders it is for. A
located failure counts as meeting the condition. The third fork (without reducibility,
with the second edition's extensionality) is not worded yet.

On 2026-12-22 six Metamath verifiers accepted the proofs of two databases of the companion project, from ✱1 to
✱13·101: one with ✱12·1 and ✱12·11, one without them, with comprehension at the lowest order in their
place ([metamath-harness/](../metamath-harness/README.md)). This is not point 1: whether their assumptions are
Principia's was not judged, and the axiom of infinity is in neither.

What is not known: whether Principia's theory is strong enough to hold the model at all.
Any subject with an infinite inductive type forces the axiom of infinity into the audit,
and the first result may be a located failure for the full subject, or a pass for a
smaller one; the board will say which.

## Pass conditions for lane S

Before release 0.15.0 lane S was described as "the same kind of result" as soundness against ZF, in set.mm. Its two milestones are not
that. They ask whether Principia's propositions, as the Lean formalization states them, match assertions of
[set.mm](https://github.com/metamath/set.mm): its theorems, whose proofs small independent programs check at every step, its axioms and its rule. Soundness in set.mm stays where
it was, in lane Z's goal: the interface's laws, each proved in set.mm.

Both conditions were worded on 2026-12-22, after this project had compared the statements; their full text is in the table of
[docs/progress.md](progress.md#milestones). They rest on a translation fixed in advance:

- each letter p, q, r … becomes a set.mm letter for a formula, different letters for different letters;
- the five signs go over one for one: ∼ to `-.`, ∨ to `\/`, ⊃ to `->`, the dot to `/\`, ≡ to `<->`;
- a premise of a derived rule becomes a hypothesis of the set.mm assertion.

Principia starts from ∼ and ∨ and defines the other three; set.mm starts from `-.` and `->`. Principia's definitions, read as
equivalences, are set.mm theorems with exactly the translated text: `imor` for ✱1·01, `anor` for ✱3·01, `dfbi2` for ✱4·01.

**What a match does not say.**

- It is a match of formulas. The Lean theorem says that a formula has a derivation in Principia's system; the set.mm assertion
  states the formula, for any formulas of set theory in place of its letters. Neither gives the other without a further argument.
- A Metamath verifier checks that each proof follows from the file's assumptions, not that a statement is Principia's or that the
  translation is right.
- The matches are with set.mm's own theorems, axioms and rule of inference; it proves the theorems in its own way, from that rule and its three axioms of propositional logic. Principia's own
  proofs are not checked by this, and no axiom of set theory is used.
- **Nothing here is about a proof checker, its soundness, or the consistency of Lean.**

*State on 2026-12-22.* S1 is met for ✱4·21, "p ≡ q is equivalent to q ≡ p", whose text is that of set.mm's `bicom` at commit `405ce88`.

S2 is in progress. Every entry of its table has an assertion of set.mm with exactly the translated text:

- the 193 theorems of ✱2 to ✱5 on the formalization's list of 218. They state 188 numbered propositions; five are there under two names. Three of the 188, ✱2·02,
  ✱2·17 and ✱2·77, are set.mm's own three axioms of propositional logic, `ax-1`, `ax-3` and `ax-2`. The others are theorems there;
- ✱1·1, which is set.mm's rule of inference; ✱1·2 to ✱1·6; and the three definitions, read as equivalences.

What is missing for S2: the two programs that compared the texts are by one author and read set.mm in much the same way, and 31 of the entries were read by one
of them only (22 of the 193, and the nine of ✱1 and the definitions). And for one definition, ✱4·01, only one program has listed the axioms that the set.mm theorem uses.

These counts are from this project's own comparison, whose programs and tables are not published. **Nobody has repeated it
independently.**

## Where trust stops

The work is done at the level of what a checker accepts. It does not verify compilers,
assemblers or hardware itself, and a machine-code-verified checker of its own is not
planned. For the question of whether a checker's binary is faithful to its proof, it relies on
upstream's three stacks, each built a different way: con-leche, written and proved in Lean;
con-ron, a Rust port whose proof goes through Aeneas; and con-agua, an x86-64 assembly file
whose proof rests on a model of x86-64 ([docs/upstream.md](upstream.md)). It records what each of those trusts. (Two newer projects, Doppio and soulgem, have theorems about a finished x86-64 program file; they are on the same page.) It built
all three on 2026-11-29, and on 2026-12-21 had Lean print the axioms of all their main
theorems and ran each on the full Principia export ([docs/verification.md](verification.md)).

## What is still open

This project decided on 2026-11-28 what acceptance must imply (milestone A): never accepting a proof
of `False` is the gate, and the strongest option below stays the goal. The exact theorem
about the checker is not written yet. Milestone BF3 is about the re-implementation in
`proved-core/`, for three files and within a stated bound; BF4 and BF5 are about the files themselves and
say nothing about what either program accepts. Milestones EF1 and EF4 are about every file that `proved-core verify` says yes to, EF1 about plain files and EF4 about those with Lean's own axioms or quotient constants; EF5 is about the bytes of these files ([docs/progress.md](progress.md#one-theorem-for-every-file)).
One part of it is what this gate asks, for the re-implementation's checking function in Lean: no theorem of such a file states
`∀ p : Prop, p` or an inductive type without constructors. One such file, of milestone EF3, has 2,231 theorems of the
Principia formalization's release 3.0.0. That its declaration records are those of the release's export, unchanged, was compared by a program and is not part of the theorem.
For the checker in `checker/` the gate is still open. The
options run from "never accepts a proof of False", through "everything accepted is true in
a model", to "and the accepted file holds exactly the Principia statements, unchanged".
Pass conditions for the later milestones are written down before each is marked started;
code for one may come earlier, as the checker's did ([docs/progress.md](progress.md)).
The wordings for gate U, lane Z and lane P are [above](#pass-conditions-for-gate-u-lane-z-and-lane-p), and so are [those for lane S](#pass-conditions-for-lane-s).
