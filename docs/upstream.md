# Upstream

[&larr; back to the README](../README.md)

Who already checks Lean's kernel, or proves something about a checker. Each entry says, in a
sentence or two, what its repository states; for the exact statements, the inputs each
theorem covers and its assumptions, read that project's own README and OVERVIEW. What we
have checked ourselves is on [docs/verification.md](verification.md).

<!-- generated:verification-summary:start -->
Our own runs ([docs/verification.md](verification.md)): con-leche at `4d39834`: build, axioms, reject-bad pass; accept-good pending. con-ron at `62cd8ab`: build, reject-bad pass; axioms differs; accept-good pending. con-agua at `472e4a8`: build, axioms, reject-bad pass; accept-good pending.
<!-- generated:verification-summary:end -->

Those runs can show that a proof builds, which axioms Lean prints for its main theorem, and
how the binary behaves on a good and a bad input. They cannot establish that a theorem means
what a README says it means. Their pass criterion for the axioms, that a main theorem prints
only `propext`, `Classical.choice` and `Quot.sound`, is this project's criterion, not
upstream's. con-ron's OVERVIEW states that its main theorems also depend on a fourth axiom,
`PINS_TEXT._native.decide.ax_1`, which Aeneas spends on the embedded pin text.

The short version, measured 2026-11-28:

- **con-leche**, the Lean FRO's verified checker, has two siblings, con-ron and con-agua.
  con-ron's README states that its main theorems are con-leche's, word for word, about
  con-ron's binary. con-agua's README states that if its assembly accepts, con-leche and
  con-ron accept too, "up to resource limits". So, by their own accounts, the two newer
  ones are proved against con-leche, not con-leche against them.
- con-ron's README says its twin and its Rust are proved "(partially)" correct; see its
  OVERVIEW for what that covers.
- **The models stated by con-leche, con-agua and metalean assume more than plain ZF.**
  con-leche's README states ZF without infinity and choice plus an ω-chain of Grothendieck
  universes, and lists assuming only a chain of finite length as future work. con-agua's
  OVERVIEW states that its model and no-`False` corollaries take such a model and that its
  accept and verdict theorems take none. metalean's README states a translation into ZFC
  with an axiom giving the nth inaccessible cardinal for every n below ω. That gap is this
  plan's gate U ([docs/approach.md](approach.md)).

## Verified checkers and related projects

<!-- generated:upstream-checkers:start -->
Measured 2026-11-28, read only: repository metadata, the READMEs, OVERVIEW files and theorem files of the verified checkers, and the Lean Kernel Arena's checker files. Nothing was built or run. Commit dates are UTC, as GitHub shows them.

| Project | What its repository states | What it trusts | Last commit | Licence | Relation here | Notes |
|---|---|---|---|---|---|---|
| [con-leche](https://github.com/leanprover/con-leche) | Its README states an external checker for Lean, written in Lean and proved in Lean not to accept a proof of False, whose main theorem is that the declarations of an accepted file have a model in a suitable set theory. See its OVERVIEW for the exact statements, the argument lists each covers (it says none covers `--trusted`) and the file shape `main_no_False` is about. | By its README, ZF without infinity and choice plus an ω-chain of Grothendieck universes, with choice inherited from Lean as the meta-logic. Its OVERVIEW adds assumptions about real runs: that a run is one of its IO model's, that Lean's compiler and runtime execute the code as written, and that a C hash of large `Nat` literals behaves as a function of the number. See its OVERVIEW for their exact form. | `4d39834`, 2026-11-26 | Apache-2.0 | build on | Its README lists assuming only a chain of finite length as future work, which is this plan's gate U approached from the other side. It accepted the Principia build on 2026-10-15, in that formalization's own release check; this project's own run on the Principia export is still pending. Re-measured 2026-12-02 at its commit f619b39: on this record's first subject and its 22 altered copies con-leche gave the same verdicts as at 4d39834, and its proof fragment (whitepaper/Fragment) differs between the two commits in comments only; this record's pin stays 4d39834. An issue this project opened on 2026-12-02 asked whether whitepaper/Fragment is meant to stay usable as a library; its maintainer answered that the fragment has no stability guarantee and serves to check the whitepaper's prose, and suggested copying it: https://github.com/leanprover/con-leche/issues/29. Since version 0.4.1, proved-core builds from an unchanged copy of the part it uses, at 4d39834 (proved-core/vendor/con-leche-fragment-4d39834/README.md); con-leche's authors do not maintain that copy and have not endorsed this use. |
| [con-ron](https://github.com/leanprover/con-ron) | Its README states con-leche ported to Rust, with con-leche's main theorems, word for word, about con-ron's binary, covering the driver too, under assumptions about how the IO behaves. Its OVERVIEW states that runs with `--trusted` or `--constant` are outside the theorems and that the scheduler has no main theorem of its own; see it for the argument lists covered. | Its OVERVIEW's trust list includes con-leche's own assumptions; Aeneas and Charon as the Rust-to-Lean translator; `rustc`, the Rust standard library and the allocator; the release build's `overflow-checks = true`; and that a run of the binary is one of its IO model's. See its OVERVIEW for the full list. Its README says it is "not a high assurance verification effort, given the reliance on Aeneas as a Rust-to-Lean translator". | `62cd8ab`, 2026-11-27 | Apache-2.0 | compare against | A second, independently compiled verified checker. |
| [con-agua](https://github.com/leanprover/con-agua) | Its README states con-leche reimplemented at the x86 assembly level, the assembly produced by a verified compiler from a small language, with a theorem over the Kraken x86 semantics that if the assembly accepts, con-leche and con-ron accept too (up to resource limits). Its OVERVIEW also states results about returning and about reject and decline outcomes; see it for the exact statements and their assumptions. | Its OVERVIEW's trusted base lists Kraken's x64 semantics; the assembler, linker and loader; the assembler-file parser; the C harness `main.c`; reading the file; the operating system; and Lean's kernel with con-leche's own assumptions. See its OVERVIEW for what each covers. | `472e4a8`, 2026-11-27 | Apache-2.0 | compare against | The nearest existing thing to a smaller reimplementation, formally proved. Created 2026-10-25. |
| [metalean](https://github.com/intgrah/metalean) | A verified type checker for an idealised Lean type theory: what it accepts is derivable, and the theory is consistent relative to ZFC with inaccessibles. A slow checker and a fast one that handles Nat and String literals. | ZFC with inaccessibles; the fast checker also trusts some unsafe or implemented_by code, by its README's account. No nested inductives. | `8b370d9`, 2026-11-24 | Apache-2.0 | compare against | The route with a written-down type system for the fragment. |
| [Lean4Lean](https://github.com/digama0/lean4lean) | Its README states Lean's kernel in (mostly) pure Lean, derived from the C++ kernel, with metatheory in `Lean4Lean.Theory`, and `Lean4Lean.Verify` as the proof that the implementation satisfies that abstract specification. | A grep (not a review) found 23 non-comment lines using `sorry` in `Theory/` and `Verify/`, so this record classes it as partial verification. | `23fd034`, 2026-11-21 | Apache-2.0 | compare against | Not independent of the C++ kernel. The plan runs it rather than aiming at all of it. |
| [lean4lean-model](https://github.com/digama0/lean4lean-model) | The Lean4Lean theorems that need Mathlib. | Read as metadata only. | `27fb3b6`, 2026-09-23 | none detected | background | - |
| [MetaRocq](https://github.com/MetaRocq/metarocq) | A verified checker for Rocq's kernel, in Rocq. | Read as metadata only. | `0f34d18`, 2026-11-27 | MIT | background | The analogue in another prover. |
| [CakeML and Candle](https://github.com/CakeML/cakeml) | A HOL Light clone verified down to machine code. | Read as metadata only. | `080a3bd`, 2026-11-25 | BSD-3-Clause | background | The template for verifying an implementation, not only a logic. |
| [Metamath Zero](https://github.com/digama0/mm0) | Listed with the background reading; its repository was not read beyond its last commit and licence. | Read as metadata only. | `0d414c0`, 2026-09-30 | CC0-1.0 | background | - |

| Relation | Means |
|---|---|
| build on | the likely base for this work |
| compare against | a second, independent result to set beside ours, or to add to the release check of the Principia build |
| background | related work in another prover or an earlier stage, read for method |

<sub>Generated from `data/upstream.json` by `scripts/render.py`.</sub>
<!-- generated:upstream-checkers:end -->

## The Lean Kernel Arena

The arena runs every listed checker on shared tests. Most of its checkers have no proof
about themselves. Running many checkers on shared tests exposes disagreements, but several
entries share an implementation or derive from one: the two official entries are the same
kernel at two releases, and lean4cobol is a port of Lean4Lean, which its README describes
as derived from the C++ kernel. So agreement among them is not independent confirmation.

<!-- generated:chart-upstream-families:start -->
<picture>
  <source media="(prefers-color-scheme: dark)" srcset="charts/upstream-families-dark.svg">
  <img alt="Bar chart: the Lean Kernel Arena&#x27;s 36 checkers in 7 code families, marking the Verified family, whose members have a proof about the checker, and lean4lean as partial verification. The same counts and names are in the family table of docs/upstream.md." src="charts/upstream-families-light.svg" width="880">
</picture>
<!-- generated:chart-upstream-families:end -->

<!-- generated:upstream-families:start -->
[Lean Kernel Arena](https://github.com/leanprover/lean-kernel-arena): last commit `df9e3c7`, 2026-11-28; 36 checker files. Runs every listed checker on shared tests to find where they disagree. Only the Verified family has a proof about the checker; lean4lean is partial verification; the others are checked by differential testing only. By class: 5 with a proof about the checker, 1 partial verification, 30 differential only.

| Family | Checkers | Proof about the checker | Members | Notes |
|---|---|---|---|---|
| Verified | 5 | yes | con-leche, con-ron, con-agua, metalean-fast, metalean-slow | - |
| Experimental driver around a verified kernel | 1 | no | con-ron-stream | con-ron-stream is an experimental disk-backed driver for con-ron, from a third-party fork. con-ron's theorems are about con-ron's own driver, so they do not cover this one, and it is counted as differential testing only. |
| Official | 2 | no | official, official-nightly | Lean's C++ kernel. lean4checker is archived and built into Lean as leanchecker from v4.28.0; comparator is archived and is lake comparator or lake check from v4.35.0. |
| From the C++ kernel | 2 | partial verification: lean4lean; no: lean4cobol | lean4lean, lean4cobol | lean4lean is partial verification: its README describes a proof of the implementation against its specification, and a grep found unfinished (`sorry`) lines in it. lean4cobol is a COBOL port of lean4lean. |
| nanoda family (Rust) | 6 | no | nanoda, nanobruijn, nanoclo, nanoclo-fortran, sokonanoda, mathgraph | nanoda already re-checks each Principia release. |
| Written from the type theory | 16 | no | tenet, tenet-hs, tenet-jvm, eink0rn, gruszka, kefir, kefir-wasm, kiota, logos-kernel, nano-lean, lazylean, pestka, pestka-wasm, vow-lean-kernel, rpylean, evmlean | In C#, Haskell, Java, Rust, C++, Aver, Vow, RPython and Solidity. |
| Small or incomplete | 4 | no | mini, canonical-min, ind-models, overfull | ind-models is a model checker for inductive types; overfull is written in TeX. |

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
