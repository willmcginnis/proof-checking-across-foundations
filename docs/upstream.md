# Upstream

[&larr; back to the README](../README.md)

Who already checks Lean's kernel, or proves something about a checker. Each entry says, in a
sentence or two, what its repository states; for the exact statements, the inputs each
theorem covers and its assumptions, read that project's own documents. Our three build and test
reports are on [docs/verification.md](verification.md).

<!-- generated:verification-summary:start -->
Our own runs ([docs/verification.md](verification.md)): con-leche at `4d39834`: every step pass. con-ron at `62cd8ab`: build, accept-good, reject-bad pass; axioms differs. con-agua at `472e4a8`: every step pass.
<!-- generated:verification-summary:end -->

Those runs can show that a proof builds, which axioms Lean prints for its main theorem, and
how the binary behaves on one good input and two bad ones. They cannot establish that a theorem means
what a README says it means. Their pass criterion for the axioms, that a main theorem prints
only `propext`, `Classical.choice` and `Quot.sound`, is this project's criterion, not
upstream's. At the commit we built, `62cd8ab`, con-ron's OVERVIEW stated that its main theorems
also depend on a fourth axiom, `PINS_TEXT._native.decide.ax_1`, which Aeneas spends on the
embedded pin text. Upstream removed that axiom on 2026-12-02 (commit `e64ccbe`): at
`204009c` the repository's own check lists only the three for its ten main theorems; that
version was not built by us.

We built [con-leche-hol](https://github.com/AndrewVSutherland/con-leche-hol) (commit
`65c619a`) ourselves on 2026-12-21 and confirmed that HOL4 accepts its version of `Fragment.model_exists`,
the con-leche theorem that the model statement of `proved-core/` uses, with no oracles
(steps HOL4 takes on trust) and only HOL4's four standard axioms; that this version matches the Lean original was checked by
reading and testing, not proved, and it does not cover our own checker or the edited copy of
the fragment in `bounded-fragment/`.

In summary, read on 2026-12-26, with what had changed by 2026-12-27 read again (what was measured on 2026-11-28 is said in the table):

- **Several verified checkers now read all of Mathlib.** In the Lean Kernel Arena's [results of 2026-12-27](https://arena.lean-lang.org/test/mathlib/)
  (at its commit `8701363`) eight of the nine checkers marked as verified accept Mathlib: by the clock, soulgem in 20 seconds, leap-kernel in 22, doppio in 61, con-ron in 114,
  con-leche in 140, con-agua in 157, one of metalean's in 362 and con-panqueque in 539. (They use different numbers of threads, and the time that the arena shows first is another one, which follows the number of instructions; by that doppio comes first of the eight. The other one of metalean's ended in an error.) This project's proved core reads
  neither Mathlib nor nested or mutual inductive types.
- **con-leche's family.** con-ron, con-agua, Doppio and con-panqueque carry con-leche's result to other programs. Their
  soundness results rest on con-leche's proof, so they are not independent of it.
  con-ron's README states that its main theorems are con-leche's, word for word, about
  con-ron's binary; its OVERVIEW names one change, the premise that the program ran, which
  is about the Lean translation of its Rust driver. con-agua's README states that if its
  assembly accepts, con-leche and con-ron accept too, "up to resource limits"; its theorem
  is about the assembly file in a Lean model of x86-64, and concludes that con-ron's
  "twin", the Lean version of its checker, accepts. Doppio's theorem is about a finished program file.
- con-ron's README says its twin and its Rust are proved "(partially)" correct; see its
  OVERVIEW for what that covers.
- **metalean's family.** metalean has a written type system for Lean, and proofs about it. soulgem and Leap each start from its rules and
  change or extend them: soulgem's theorem is about the bytes of its program file, Leap's about the checking engine of a toolchain in Rust.
- **Rocq4All** is a checker for Lean's files and Rocq's, with its proofs in Rocq. By its README they rest on statements about its type theory that are assumed for now: injectivity for soundness, and normalisation too for completeness.
- **This project's `proved-core verify`** follows con-leche's rules, with one rule more in its second kind of yes. It rests on an edited copy of the proofs of con-leche's fragment, so it is not independent of them either.
- **What the models assume.**
  con-leche's README states ZF without infinity and choice plus an ω-chain of Grothendieck
  universes, and lists assuming only a chain of finite length as future work; Doppio's theorem uses the same set theory. con-agua's
  OVERVIEW states that its model and no-`False` corollaries take such a model and that its
  accept and verdict theorems take none. metalean and Leap assume a strictly increasing sequence of
  inaccessible cardinals. soulgem assumes, for every n, that a sentence is true if its proof needs at most n universes ([below](#soulgem-and-this-project)).
  By our reading all of these assume more than plain ZF. So does what this project has about every file: its model has three or four nested universes, which Lean's own type universes supply.
  This plan's gate U asks,
  for one named file only, the first subject, for laws that ZF proves; it was met on
  2026-12-22, that ZF proves them being an argument on paper ([docs/approach.md](approach.md)). Milestone U2 does the same for a second file, [the 188 propositions of ✱2 to ✱5](progress.md#the-188-propositions-of-2-to-5-over-the-same-laws).

## soulgem and this project

[soulgem](https://github.com/gonercat/soulgem) is the project closest to this one, and does more than it in several respects. It was read here on 2026-12-26 at its commit `a57ca12`, version 0.2.4: the claim, the file format, the
rules and the assumption in its `STATEMENT.lean`, but not its proof, and its description of the processor only in passing. We built its proof on that day from its sources, with its own script `check.py`. con-ron, which that script runs with `--verified`, accepted the whole proof, 137,051 declarations, and Lean printed only `propext`, `Classical.choice` and `Quot.sound` for its two main theorems. By the same script the definitions in `STATEMENT.lean` are those of the proof, and the program file in the repository is the one that the theorem is about.

**What it has and `proved-core verify` has not:**

- a theorem about a finished program file, so that no compiler has to be trusted for the checker; a description of the processor and of Linux takes its place ([its trusted base](https://github.com/gonercat/soulgem/blob/a57ca12/README.md#trusted-base));
- nested and mutual inductive types, and all of Mathlib;
- exports with free spacing and any order of keys in their JSON records, and format 3.2.0 as well as 3.1.0;
- truth, for some statements of a file that it accepts. A theorem, a safe definition or a safe opaque constant is true if its type is literally one of soulgem's `Plain` sentences, the constants in it are declared as in Lean, and no `UNPROVED` line names it.
  Such a sentence is built from `Prop`, `Nat` with `Nat.zero`, `Nat.succ` and `Nat.rec`, functions, `∀`, `→`, `Eq` and `False`. The usual `+`, `2` or `∧` are not among these. This project's theorem speaks of a model, not of truth;
- lines `TRUE φ ;` in its output. Their sentences φ have the words of arithmetic: sum, difference, product, quotient, remainder, power and greatest common divisor, ≤, <, divides, "is prime", and with "and", "or" and "there is" the usual logic. Every complete line of this kind in the reported output holds, even without acceptance; it says that φ is true, not that the file proves it (`Line.Says` in `STATEMENT.lean`).

**What this project's theorem says and soulgem's does not:**

- **A bound with each yes, and no hypothesis but the yes.** A yes of `verify` names the bound 3 or 4 ([the theorem](progress.md#a-yes-is-about-the-bytes-of-the-file)). soulgem's main theorems assume `Upto n` for every n: a `Plain` sentence is true if some proof of it needs at most n universes of sets,
  where n also limits how deep declarations use each other in that proof. By its README Lean proves `Upto n` for each single number n; for all n together it is assumed. Its library has one theorem for every n up to 10,000 (`Soulgem.upto`), and another that for each run some n is enough, with nothing assumed if that n is at most 10,000 (`checker_each`; both in
  `Soulgem/Theory/Truth/`). We know of no theorem and no output of the program that gives the n of a file, and we have not worked one out. So we do not say how far apart the two are.
- **One model of all the declarations** of the file, with its projections, numbers and strings, at the level values that it covers; and that no closed term proves a false statement of one of three kinds, if both are within the bound at the same level values. soulgem states of every checked declaration that it has a derivation in its rules, and truth in the two cases above.

Both are proved in Lean, from its three standard axioms and with its own type universes, so neither shows that Lean is consistent.
The two follow different rules, con-leche's and metalean's. Neither project says that a yes means that Lean's own kernel accepts the file; soulgem's README calls its rules "a little wider" than Lean's, and for this project
the known differences are in [a table](what-a-yes-rests-on.md#what-leans-kernel-does-by-itself).

**Proofs checked by Lean's own kernel.** soulgem has a tool, `tools/accepts.py`, that proves in Lean that its program can accept a small file. By the text of the tool, a file of 114 kilobytes took 12 minutes and 10 GB of memory with 8 processes. This project's theorem
about [all numbered propositions of one release](progress.md#all-numbered-propositions-of-one-release-with-a-proof-that-leans-own-kernel-checked) is of another kind: it speaks of a list of declarations, not of the bytes of a file, and of no program.

## Verified checkers and related projects

<!-- generated:upstream-checkers:start -->
Each row is a summary and leaves conditions out: the exact statements and what they assume are in the project's own documents, linked in the row. A row is about the commit in it unless it names another. It is as measured on 2026-11-28 and corrected against the sources on 2026-12-21, unless its notes say "read 2026-12-26" or a later day. The newest commits were looked up again on 2026-12-27, and the arena was counted that day. Sources included repository metadata, READMEs and the additional files named here and in the comparison above. Commit dates are UTC, as GitHub shows them.

| Project | What its repository states | What it trusts | Last commit | Licence | Relation here | Notes |
|---|---|---|---|---|---|---|
| [con-leche](https://github.com/leanprover/con-leche) | An external checker for Lean, written in Lean, with a Lean proof that, given a suitable set theory, the declarations of an accepted file have a model in it. A corollary, `main_no_False`, is about theorems of type `False`. ([README.md](https://github.com/leanprover/con-leche/blob/4d39834/README.md), [OVERVIEW.md](https://github.com/leanprover/con-leche/blob/4d39834/OVERVIEW.md)) | By its README, ZF without infinity and choice plus an ω-chain of Grothendieck universes, with choice inherited from Lean. Its OVERVIEW adds assumptions about real runs. | `4d39834`, 2026-11-26 | Apache-2.0 | build on | This project stays at `4d39834`, as the library that it builds on and as the checker that it compares with. At that commit con-leche accepted the export of release 3.0.0 of the Principia formalization on 2026-12-21. At `f619b39` and `2605918` the verdicts on the first subject and its 22 altered copies were the same; on 1,192 files in all, `2605918` answers differently on 121, most of them con-leche's own tests. Its maintainer suggested copying the fragment, which has no stability guarantee ([issue 29](https://github.com/leanprover/con-leche/issues/29)); its authors do not maintain [our copy](../proved-core/vendor/con-leche-fragment-4d39834/README.md) and have not endorsed this use. Read 2026-12-26 at its commit `ee811ae`: the fragment is that of `2605918`, and a chain of finite length is still listed as future work. |
| [con-ron](https://github.com/leanprover/con-ron) | con-leche ported to Rust, with con-leche's main theorems about con-ron's binary, under assumptions about its input and output. ([README.md](https://github.com/leanprover/con-ron/blob/62cd8ab/README.md), [OVERVIEW.md](https://github.com/leanprover/con-ron/blob/62cd8ab/OVERVIEW.md)) | con-leche's own assumptions; Aeneas and Charon as the Rust-to-Lean translator; `rustc` and Rust's library. Its README says it is "not a high assurance verification effort, given the reliance on Aeneas as a Rust-to-Lean translator". | `62cd8ab`, 2026-11-27 | Apache-2.0 | compare against | Its proof reuses con-leche's, so it is not an independent one. Read 2026-12-26 at its commit `f8b538b`: its README states the same. |
| [con-agua](https://github.com/leanprover/con-agua) | con-leche reimplemented in x86-64 assembly, which a verified compiler makes from a small language. If the assembly accepts, con-leche and con-ron accept too, up to resource limits. ([README.md](https://github.com/leanprover/con-agua/blob/472e4a8/README.md), [OVERVIEW.md](https://github.com/leanprover/con-agua/blob/472e4a8/OVERVIEW.md)) | Kraken's model of x86-64; the assembler, the linker and the loader; a small program in C; the operating system; Lean's kernel; and for the model con-leche's set theory. | `472e4a8`, 2026-11-27 | Apache-2.0 | compare against | Its proof goes down to an assembly file. Created 2026-10-25. Its README read 2026-12-26 at its commit `13528dd`. |
| [Doppio](https://github.com/leanprover/doppio) | A checker in x86-64 machine code for Linux, with a Lean theorem about its program file. If a run ends with status 0, con-leche's parser reads the bytes that the run read, and its checking function accepts the declarations with con-leche's built-in ones; these declarations have a model in every set theory in con-leche's sense, and none has the type `False` or `Empty`, an unused `sorryAx` left out in both. ([README.md](https://github.com/leanprover/doppio/blob/519cff1/README.md)) | That Lean, where the theorem is read, is a 64-bit program; a model of the processor and one of Linux; con-leche's definitions and its set theory; Lean's kernel. Not the assembler or the linker. | `519cff1`, 2026-12-24 | Apache-2.0 | compare against | Read 2026-12-27. Its README calls it "an experimental, unsupported research preview". It reuses con-leche's result about the model, and adds what is said of `False` and `Empty`. In this project's own run of 2026-12-26 (not published) the program of its release of 2026-12-24 accepted the file with the 3,090 numbered propositions of release 16.0.0 of the Principia formalization. Its proof was not built by us. |
| [con-panqueque](https://github.com/flamingoponderado/con-panqueque) | con-leche ported to Pancake, a low-level language of the CakeML project, with a theorem about its main program, `mainBody3`: if that returns from the start that is described, con-leche parses the input and its pure checker accepts the declarations. ([README.md](https://github.com/flamingoponderado/con-panqueque/blob/73f2c16/README.md), [SOUNDNESS.md](https://github.com/flamingoponderado/con-panqueque/blob/73f2c16/docs/SOUNDNESS.md)) | A 64-bit platform; that Lean's runtime hashes match their definitions; that the theorem about the program and the one about its compiler fit together; the assembler and the linker; a small program in C. For its parallel program, more. | `73f2c16`, 2026-12-23 | Apache-2.0 | compare against | Read 2026-12-26. Its README warns: "Nobody has reviewed it carefully". Its result goes through con-leche's proof, so it is not an independent one. Not built or run by us. |
| [metalean](https://github.com/intgrah/metalean) | A formalisation of Lean's type theory in Lean, nested and mutual inductive types included. Type checking is decidable, and, given a sequence of inaccessible cardinals, every well-formed extension of its initial environment that adds no axiom is consistent. It has four checkers for Lean exports; for one of them, UnsafeFast, it states a theorem about what it accepts. ([README.md](https://github.com/intgrah/metalean/blob/de4f46d/README.md)) | For consistency, a strictly increasing sequence of inaccessible cardinals. By its README UnsafeFast uses "unsafe optimisations". | `de4f46d`, 2026-12-27 | Apache-2.0 | compare against | Read 2026-12-27. soulgem and Leap build on its rules. Not built by us. |
| [soulgem](https://github.com/gonercat/soulgem) | A checker for Lean export files with a Lean theorem about the bytes of its program file. If a run ends with exit code 0, the bytes that it read are a Lean export file, and each declaration of it that is not unsafe or partial has a derivation in soulgem's type theory, whose rules are a modified copy of metalean's. Some of the file's theorems are true then ([which](#soulgem-and-this-project)). Every complete `TRUE` line in the reported output holds, even without acceptance. ([README.md](https://github.com/gonercat/soulgem/blob/a57ca12/README.md), [STATEMENT.lean](https://github.com/gonercat/soulgem/blob/a57ca12/STATEMENT.lean)) | For every n, that a sentence is true if its proof needs at most n universes of sets; its descriptions of the processor and of Linux; Lean's kernel; and more, in its README under [Trusted base](https://github.com/gonercat/soulgem/blob/a57ca12/README.md#trusted-base). | `a57ca12`, 2026-12-25 | Apache-2.0 | compare against | Read 2026-12-26. Its proof was built by us that day. In this project's own run (not published) its program accepted the file with the 3,090 numbered propositions of release 16.0.0 of the Principia formalization. The project closest to this one: [compared above](#soulgem-and-this-project). |
| [Leap](https://github.com/zksecurity/leap) | A Lean toolchain in Rust, with a proof about the checking engine of its kernel. Under assumptions about the host and the caller, every safe declaration that the engine accepts and does not take back is derivable in metalean's typing rules, which Leap extends. With inaccessible cardinals too, the accepted environment has a set-theoretic model if every accepted safe axiom is one of Lean's three at its standard type. The reader of export files is outside the proof. ([README.md](https://github.com/zksecurity/leap/blob/58337af/kernel/verification/README.md)) | `rustc`; its own versions of Charon and Aeneas, which translate Rust into Lean; models of Rust's library; Lean's kernel; and more, in its [ASSUMPTIONS.md](https://github.com/zksecurity/leap/blob/58337af/kernel/verification/ASSUMPTIONS.md). | `58337af`, 2026-12-27 | Apache-2.0 | compare against | Read 2026-12-27. Not built or run by us. |
| [Lean4Lean](https://github.com/digama0/lean4lean) | Lean's kernel in (mostly) pure Lean, derived from the C++ kernel, with metatheory in `Lean4Lean.Theory`, and in `Lean4Lean.Verify` the proof that the implementation satisfies that specification. ([README.md](https://github.com/digama0/lean4lean/blob/23fd034/README.md)) | Partial, by our reading: a grep (not a review) found 23 non-comment lines using `sorry` in `Theory/` and `Verify/`, and `Verify/Axioms.lean` declares 32 axioms. | `23fd034`, 2026-11-21 | Apache-2.0 | compare against | The plan runs it rather than aiming at all of it. On 2026-12-26 its newest commit was `d0d21c1`, of 2026-12-14; there the definition of a well-formed inductive declaration is still `sorry`. Not built by us. |
| [Rocq4All](https://github.com/MetaRocq/Rocq4All) | A type checker for the type theories of both Lean and Rocq, developed in Rocq on a fork of MetaRocq, with proofs that it is sound and complete against a written specification, and that a fragment of this specification is consistent. By its README a faster version, not yet proved correct in its optimisations, checks Mathlib. ([README.md](https://github.com/MetaRocq/Rocq4All/blob/e63fe9e/README.md)) | Statements about its type theory that are assumed for now: injectivity of type constructors, and for completeness normalisation; for consistency an intuitionistic set theory with universes; Rocq's kernel; its extraction to OCaml and its translation of Lean's files. | `e63fe9e`, 2026-12-21 | MIT | compare against | Read 2026-12-26. Its proof is checked by Rocq's kernel, not by Lean's. Not built or run by us. |
| [con-leche-hol](https://github.com/AndrewVSutherland/con-leche-hol) | con-leche's theorem `Fragment.model_exists`, in a version for the prover HOL4. | HOL4 with its four standard axioms, and that its version says what the Lean one says. | `65c619a`, 2026-12-01 | MIT | background | Built by us on 2026-12-21: see the text above. No commit since. |
| [lean4lean-model](https://github.com/digama0/lean4lean-model) | States one target theorem: consistency of Lean4Lean's theory, assuming infinitely many inaccessible cardinals. It is not proved there: its proof is `sorry`. | `Lean4LeanModel/Consistency.lean`, its only Lean source file besides the root import file, was read 2026-12-21. Not built by us. | `27fb3b6`, 2026-09-23 | none detected | background | - |
| [lean-models](https://github.com/spitters/lean-models) | Models of a type theory like Lean's, built in Lean without choice and without excluded middle. Its main theorem: a statement `∀ x : ℕ, ∃ y : ℕ, a x y = b x y` that this theory proves from `propext`, and from `choice` for some types, is true, if a and b are functions that it computes by definitional equality in the same context and under the same bound on its sorts. ([README.md](https://github.com/spitters/lean-models/blob/9443cac/README.md)) | Read as a README only. | `9443cac`, 2026-12-25 | MIT | background | Read 2026-12-26. Near this project's plain ZF question, by another way. Not a checker. |
| [MetaRocq](https://github.com/MetaRocq/metarocq) | A verified checker for Rocq's kernel, in Rocq. | Read as metadata only. | `2301883`, 2026-12-22 | MIT | background | The analogue in another prover. |
| [CakeML and Candle](https://github.com/CakeML/cakeml) | A HOL Light clone verified down to machine code. | Read as metadata only. | `bcbbad3`, 2026-12-27 | BSD-3-Clause | background | The template for verifying an implementation, not only a logic. |
| [Metamath Zero](https://github.com/digama0/mm0) | Listed with the background reading; its repository was not read beyond its last commit and licence. | Read as metadata only. | `d2ba6e7`, 2026-12-13 | CC0-1.0 | background | - |

| Relation | Means |
|---|---|
| build on | the likely base for this work |
| compare against | a result to set beside ours, or another checker to add to the release check of the Principia build; some of these checkers share a soundness proof |
| background | related work in another prover or an earlier stage, read for method |

<sub>Generated from `data/upstream.json` by `scripts/render.py`.</sub>
<!-- generated:upstream-checkers:end -->

## The Lean Kernel Arena

Running many checkers on shared tests exposes disagreements, but several
entries share an implementation or derive from one, as the table says. So agreement among them is not independent confirmation.
Its list changes quickly: it had 36 checkers on 2026-11-28 and 35 on 2026-12-26, many of them others, and one more a day later.

<!-- generated:chart-upstream-families:start -->
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="charts/upstream-families-dark.svg">
  <img alt="Bar chart: the Lean Kernel Arena&#x27;s 36 checkers in 4 code families, marking the family &#x27;Marked as verified&#x27;. The same counts and names are in the family table of docs/upstream.md." src="charts/upstream-families-light.svg" width="880">
</picture>
<!-- generated:chart-upstream-families:end -->

<!-- generated:upstream-families:start -->
[Lean Kernel Arena](https://github.com/leanprover/lean-kernel-arena): last commit `8701363`, 2026-12-27; 36 checker files. Runs every listed checker on shared tests to find where they disagree. 9 of them are marked as verified in the arena, the other 27 are not.

| Family | Checkers | Marked verified | Members | Notes |
|---|---|---|---|---|
| Marked as verified | 9 | yes | con-leche, con-ron, con-agua, con-panqueque, doppio, metalean-safe-fast, metalean-unsafe-fast, soulgem, leap-kernel | Those whose entry in the arena says `verified: true`, which each project sets for itself. Not nine independent proofs: con-ron, con-agua, con-panqueque and doppio rest on con-leche's, and soulgem and leap-kernel build on metalean's. leap-kernel's entry says: "The proof covers the engine as Leap calls it, not the `lean4export` reader and command-line path used here." |
| Official | 1 | no | official | Lean's C++ kernel. lean4checker is archived and built into Lean as leanchecker from v4.28.0; comparator is archived and is lake comparator or lake check from v4.35.0. |
| Port, fork or adaptation of another kernel, by its own entry | 5 | no | lean-ember, orleans, sokonanoda, sieve, lean-meat | lean-ember builds on Lean4Lean, one of the two kernels of orleans is a port of Lean's own (by its entry a part of the program, its arithmetic with big numbers, is proved free of overflow, and the rest is not proved), sokonanoda a distant fork of nanoda, sieve's core is adapted from another checker, Leck, and lean-meat is a fork of bee-lean. |
| Others | 21 | no | aitp, bean, bee-lean, blean, diesis, gruszka, hyperlean, kefir, kefir-wasm, lean-jl, leanox, lojok, mean, nano-lean, pestka, pluplu, rpylean, sedno, serit, slean, sprigpi | Their origins were not traced further than their entries in the arena. kefir-wasm is kefir built for WebAssembly. Some of the entries say that a part follows the algorithm of Lean's kernel. nanoda, which this project uses as a second checker, and Lean4Lean are not in the arena's list any more. |

<sub>Generated from `data/upstream.json` by `scripts/render.py`.</sub>
<!-- generated:upstream-families:end -->

## How this page is re-measured

A dated re-check, done by hand when the work resumes, not on a timer:

1. For each repository in the tables, its archived flag and its last commit:
   `gh api repos/OWNER/NAME` and `gh api "repos/OWNER/NAME/commits?per_page=1"`.
2. The arena's checker list, compared with the family table above:
   `gh api repos/leanprover/lean-kernel-arena/contents/checkers --jq '.[].name'`.
3. For the verified checkers, the README and the main theorem file read again, and the
   runs of [docs/verification.md](verification.md) repeated at the new commit.
4. The result written into `data/upstream.json` with the new date, and a line in
   [CHANGELOG.md](../CHANGELOG.md) on what changed.
