/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
New in link 0.4.0: the bounded model theorem for ✱9 without ✱9·31
(shapes copied from the
String-kept subject's in StringKeptEnd.lean).
-/
import BoundedFragmentLink.EndToEnd
import BoundedFragmentLink.Star9Census

/-!
# ✱9 without ✱9·31, in `ZFSet.{3}`

The subject is the closure of 27 of the 28 roots of ✱9 in the Principia formalization at `757ca2d` (all but
`PM.F9.f9_31_printed`): 27 of ✱9's 28 propositions, each stated for every reading (`R : PM.F9.Reading`). **✱9·31
is not in it in any form**: the formalization also has ✱9·31 under other readings (`f9_31` and others), and none
of those is in the subject either. ✱9·31 says ((∃x)φx ∨ (∃x)φx) ⊃ (∃x)φx, the existential case of ✱1·2. In this
module `Star9` and the `star9_…` theorems are about these 27. The slice was cut by the slicer 1.2.0 and swapped
(`String` replaced by `Nat`, `String.decEq` by `Nat.decEq`, the atoms `"p" "q" "r"` by `0 1 2`):
`star9-27.string-as-nat.ndjson`, 361 declarations. It is read by `subject-gen`
into `Star9.decls` (`Star9/Decls.lean`, generated); its admissible pairs are `Star9.A` (`Star9/A.lean`,
generated from `censusClosure`). The census, coverage and the per-block listing of consumed annotations are
proved by kernel evaluation in `Star9Census.lean`.

**Why not all 28 roots.** The root `PM.F9.f9_31_printed` needs `PM.F9.Star9_31Printed.tautF_thm`, a
`decide` over a truth table that proved-core 0.6.0 did not finish at any budget tried
(declined at 2,000,000,000 and at 20,000,000,000 steps, the latter after 804 s and about 6.5 GiB: the budgets ran out). The
hypothesis of the bounded model theorem is that every declaration is accepted; a declined lemma leaves a hole in the run, so
no theorem in this package that assumes acceptance is stated for all 28 roots. `kernel-acceptance/link/` proves theorems of
the same kinds for them (`Star9Full`), without that hypothesis. This subject is the closure of the 27 roots that do not reach that lemma.

* `star9_model`: given acceptance by the proved core, a model of the subject's fragment declarations in
  `ZFSet.{3}` (bounded-chain's instance `IndLibB 3 ZFSet.{3}`, no hypothesis) at the valuations `Star9.A`
  admits; and every inductive block's records agreeing with the generated block that is stored
  (`BlockMatches`; no block of this subject consumes an annotation, `star9_blocks_annotations`).
* `star9_closed_iff`, `star9_model_closed`: for every stored constant with no level parameter the bounded
  clause is upstream's unrestricted one (`ModelOfAll`).

## What is checked outside Lean, for this subject

* **Acceptance `h`**, by running the compiled proved core of the same tree on the swapped slice **at
  `--budget 200000000`** (at the default budget, 20,000,000 steps per declaration, 358 of the 361 are
  accepted and the theorems `PM.F9.f9_5`, `PM.F9.f9_3`, `PM.F9.f9_501` are declined for the budget:
  measured with proved-core 0.6.0): `proved-core check --list --budget 200000000`, exit 0, `ACCEPTED: all 361
  declarations (205 definitions and theorems, 156 members of 32 inductive blocks; theorems accepted: 68 of
  68)`, in the same run of this project's unpublished build script as the build
  (its log names the version). The theorems take acceptance at a parameter `budget`; the obligation is
  discharged at `budget = 200000000`.
* **That `Star9.decls` is the reading of that file**: that script re-runs `subject-gen` on it
  and requires its output to equal the committed `Star9/Decls.lean` byte for byte (its header comment aside), runs the round trip
  (the elaborated term's printed text equals the reader's serialization), and checks that the file
  proved-core accepted has the sha256 written in `Decls.lean`'s header. Nothing in Lean states that
  `Star9.decls` is the reading of that file.
* **That the file is ✱9 without ✱9·31**: the slicer's own checks (`verify --roots`: the unswapped
  slice is exactly the closure of the 27 roots; `unswap`: the manifest inverts the swap byte for byte),
  recorded with the file (not published). The theorems are about the swapped slice. That ✱9's
  propositional content does not depend on what an atom is (strings or numbers) is argued
  on paper, checked by no machine.
* **The rewriting of projections**: the fragment has no projection, so the reader replaces each `s.i` by an
  application of the structure's recursor (73 in this subject by the generator's count, `rewritten-projections`;
  in the values of 34 definitions and the proofs of 2 theorems, none in a type). The core checks the terms that
  result; that each means the projection it replaces is not proved.
* **The Nat literals** of the swapped slice are 0, 1 and 2. Each is both an atom and an ordinary numeral of the
  slice: the swap sends the atoms `"p"`, `"q"`, `"r"` to 0, 1, 2 and merges each with a numeral that was already
  there, so it keeps the atoms distinct from one another, not from the slice's numerals. Each literal is read as
  a `Nat.succ` chain over `Nat.zero`, constructors of the file's `Nat` block.
  The reader layer declines a file with a literal unless its `Nat` block and the listed `Nat` operations it
  declares (here `Nat.ble` and `Nat.beq`) have pinned texts (the literal pins, an executable check outside the
  proved part). Those pins were generated from the 28-root swapped slice of the same export (the `Nat` block's
  text is also the String-kept subject's), so on this subject the check compares the export with itself. What
  is left is that this export's `Nat` is Lean 4.34.1's, which rests on where the export came from, and that
  Lean's own `Nat.zero` and `Nat.succ` are zero and successor.

## What the model clause leaves open

The clause asks the 103 constants with level parameters only at the 197 pairs of a constant and its level
values that `Star9.A` lists; at any other valuation the conclusion says nothing about them.
-/

namespace BoundedFragmentLink

/-- **The bounded model theorem for ✱9 without ✱9·31**. If the proved core accepts
every declaration of `Star9.decls` (27 of ✱9's 28 propositions; ✱9·31 is not in it in any form) at work budget
`budget`, its fragment declarations have a model of their
constants at every valuation in `Star9.A`, in `ZFSet.{3}` with bounded-chain's instance
`IndLibB 3 ZFSet.{3}`; and every inductive block's records agree with the generated block that is stored, the
recursor up to consumed annotations (none here). Only acceptance `h` is a hypothesis; outside Lean it is
discharged by the compiled proved core of the same tree at `budget = 200000000` (at the default budget proved-core
0.6.0 did not accept every declaration). The census is proved by kernel evaluation (`star9_census`). -/
theorem star9_model (budget : Nat)
    (h : ∀ it ∈ (ProvedCore.run Star9.decls budget).items, it.outcome = .accepted) :
    (∃ M : Fragment.Name → List Nat → ZFSet.{3}, @BoundedFragment.IsModel ZFSet.{3}
        (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib (fun c vs => (c, vs) ∈ Star9.A) M
        (Fragment.constantsOf (Star9.decls.flatMap fun d => ProvedCore.toDecls d .accepted))) ∧
      ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ Star9.decls →
        ∃ S, ProvedCore.specOfE types ctors recs = .ok S ∧ ProvedCore.BlockMatches types ctors recs S :=
  run_model_bounded 3 ZFSet.{3} Star9.decls budget h Star9.A star9_census

/-- **What the bound costs on the closed constants of ✱9 without ✱9·31: nothing.** For every stored constant of this
subject (27 of ✱9's 28 propositions; ✱9·31 is not in it in any form) with no level
parameter, the bounded clause of `star9_model` is upstream's unrestricted one (`ModelOfAll`), in
`ZFSet.{3}` with the bridge's `SetLib`. -/
theorem star9_closed_iff (M : Fragment.Name → List Nat → ZFSet.{3}) :
    ∀ c ci, Fragment.constantsOf
        (Star9.decls.flatMap fun d => ProvedCore.toDecls d .accepted) c ci →
      ci.lparams = [] →
      (@BoundedFragment.ModelOf ZFSet.{3} (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib
          (fun c vs => (c, vs) ∈ Star9.A) M c ci ↔
        @BoundedFragment.ModelOfAll ZFSet.{3} (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib
          M c ci) :=
  fun c ci hc hps =>
    @BoundedFragment.ModelOf_iff_of_closed ZFSet.{3}
      (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib (fun c vs => (c, vs) ∈ Star9.A)
      M c ci hps
      (star9_closed_admitted c ci hc hps)

/-- **The model of ✱9 without ✱9·31 with the closed constants unrestricted** (27 of ✱9's 28 propositions; ✱9·31 is
not in the subject in any form): the model of `star9_model`, in which moreover
every stored constant with no level parameter satisfies upstream's unrestricted clause. Acceptance `h` at
`budget`, as in `star9_model` (discharged outside Lean at `budget = 200000000`). -/
theorem star9_model_closed (budget : Nat)
    (h : ∀ it ∈ (ProvedCore.run Star9.decls budget).items, it.outcome = .accepted) :
    ∃ M : Fragment.Name → List Nat → ZFSet.{3},
      @BoundedFragment.IsModel ZFSet.{3} (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib
          (fun c vs => (c, vs) ∈ Star9.A) M
          (Fragment.constantsOf (Star9.decls.flatMap fun d => ProvedCore.toDecls d .accepted)) ∧
        ∀ c ci, Fragment.constantsOf
            (Star9.decls.flatMap fun d => ProvedCore.toDecls d .accepted) c ci →
          ci.lparams = [] →
          @BoundedFragment.ModelOfAll ZFSet.{3} (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib
            M c ci := by
  obtain ⟨⟨M, hM⟩, -⟩ := star9_model budget h
  exact ⟨M, hM, fun c ci hc hps => (star9_closed_iff M c ci hc hps).1 (hM c ci hc)⟩

end BoundedFragmentLink
