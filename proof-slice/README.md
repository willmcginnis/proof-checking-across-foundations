# The proof slice (alpha)

[&larr; back to the README](../README.md)

**ALPHA: a small proof experiment, published as it stands.** This is version 0.1.0. It is
neither this project's checker, [`../proved-core/`](../proved-core/README.md), nor the older program in [`../checker/`](../checker/README.md), and it proves nothing about
either. Its end-to-end theorems are conditional on a set-theoretic structure that is not
constructed here.

## What it is

A deliberately tiny type inference, a definitional-equality test, head reduction and a
declaration check, written over the term type of the proof fragment that
[con-leche](https://github.com/leanprover/con-leche) publishes (`Fragment.Expr`, at commit
`4d39834`; con-leche gives that fragment no stability guarantee, so the pinned commit is
the target, not con-leche as it stands today). Each is machine-checked in Lean to yield that fragment's own judgement
(`Infer`, `DefEq`, `Red`, and for declarations `Checks`), at every level oracle
(any correct way to decide when two universe levels are equal or ordered). The point
is to compare two ways of writing such a proof:

- **(a) prove afterwards**: a plain function, and a separate theorem that whatever it
  returns is a derivation;
- **(b) proof-carrying**: the function returns each answer together with its derivation,
  so the theorem is a projection.

| File | What it holds |
|---|---|
| `ProofSlice/Reduce.lean` | head reduction (β, ζ, δ), a sound level test and a first equality test (equal as terms, or equal at the head after head reduction) |
| `ProofSlice/After.lean` | inference in style (a), and its theorem `inferA_sound` |
| `ProofSlice/Carry.lean` | inference in style (b) |
| `ProofSlice/Monad.lean` | both styles again in a monad of the same shape as the older program's core (a failure, and a work budget) |
| `ProofSlice/Mutual.lean` | inference and equality by congruence, calling each other, in both styles |
| `ProofSlice/Decls.lean` | a check of a list of definitions and theorems, proved to give the fragment's `Checks` |
| `ProofSlice/EndToEnd.lean` | given `[IndLib V]`, what that check accepts has a model, through the fragment's `model_exists` |
| `Tests/` | runs of the functions on small cases, and the axiom print |

## What it is not

- It is not the checker, and it covers far less: no inductive types, no ι-reduction, no η,
  no proof irrelevance and no lazy δ.
- Its end-to-end theorems hold in every set theory `V` with the fragment's universe and
  inductive libraries (`[IndLib V]`), and two of them also take a level oracle
  (`[LevelOracle]`; one is defined here, `classicalOracle`). No such `V` is constructed here, and a
  search of con-leche's Lean sources at the pinned commit found the class
  `IndLib` and no instance of it. Until one is constructed, they give no unconditional
  result.

## What was measured

One run, by this project, in a throwaway Linux container; the figures are
entered by hand from this project's build-and-test log,
`proof-slice-build.log` (not published). The
build gave no
warnings, the sources contain no `sorry` and declare no axiom; 20 of 20 slice tests and 7
of 7 declaration tests passed; Lean printed the axioms of 20 named theorems and functions
(17 of this directory's and 3 of the fragment's), and each rests on Lean's standard three
(`propext`, `Classical.choice`, `Quot.sound`) and on nothing else.

## Building

The Lean toolchain is the one named in [`lean-toolchain`](lean-toolchain). Then, in this
directory:

```sh
lake build                       # fetches con-leche at the commit pinned in lakefile.lean
lake exe slice-tests             # exit code: the number of failures
lake exe decl-tests              # exit code: the number of failures
lake env lean Tests/Axioms.lean  # prints the axioms of the main theorems
```

These commands were run as typed on a fresh copy of the published files; each came out as its comment says.

## Credit and licence

This code is licensed under MIT OR Apache-2.0, at your option, as is all material written
for this project (the repository README's *Licence* section), except `ProofSlice/EndToEnd.lean`,
which is under Apache-2.0 only: one step of a proof in it is that of con-leche's
`no_empty_prop_inhabitant` (`whitepaper/Fragment/Main.lean`), modified, as its header says.

It imports con-leche's proof fragment unchanged: `lake build` fetches con-leche from
<https://github.com/leanprover/con-leche> at commit
`4d3983423b57b7aa127118e1677517e5b40b959e`. con-leche is licensed under Apache-2.0. No
con-leche file is copied into this directory. `ProofSlice/After.lean` follows, in its own words, the pattern
con-leche uses for its own bridge proofs (`ConLeche/Verify/Rules`): unfold one step, case
on each sub-run, close with the rule whose premises are the sub-runs.

This project is not affiliated with or endorsed by con-leche's authors or the Lean FRO.
