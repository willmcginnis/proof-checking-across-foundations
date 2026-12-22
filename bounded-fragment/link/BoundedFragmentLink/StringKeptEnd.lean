/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
New in link 0.3.0: the bounded model theorem for the first subject with
String kept
(shapes copied from the first subject's in EndToEnd.lean). 0.4.1: `stringKept_annotations_identity`, and
docstrings on what `BlockMatches` does and does not say.
-/
import BoundedFragmentLink.EndToEnd
import BoundedFragmentLink.StringKeptCensus

/-!
# The first subject with String kept, in `ZFSet.{3}`

The subject is `star1-5-no-hy-195.ndjson` (✱1 to ✱5 of the Principia
formalization at 6b95af9: the 195 theorems whose slice does not reach the hypothesis rule, String kept; 631 records, 726 declarations),
read by `subject-gen` with proved-core's reader layer (Nat literals read as `natLitTerm`) into
`StringKept.decls` (`StringKept/Decls.lean`, generated); its admissible pairs `StringKept.A`
(`StringKept/A.lean`, generated from `censusClosure`). The census, coverage and the per-block listing of
consumed annotations are proved by kernel evaluation in `StringKeptCensus.lean`.

* `stringKept_model`: given acceptance by the proved core, a model of the subject's fragment declarations
  in `ZFSet.{3}` (bounded-chain's instance `IndLibB 3 ZFSet.{3}`, no hypothesis) at the valuations
  `StringKept.A` admits; and every inductive block's records agreeing with the generated block that is
  stored, which is the block the model is a model of (`BlockMatches`: the recursor's type and rules agree only
  after the consumed annotations are removed from the generated ones; which blocks
  consume which names is `stringKept_blocks_annotations`).
* `stringKept_annotations_identity` (0.4.1): given acceptance, every consumed annotation is stored, in the
  environment of the declarations before its block, as the identity on its type argument. `BlockMatches` and
  `stringKept_model` do not say this. That the file's own recursor type is therefore definitionally equal to
  the stored one is argued (unfold the identity), proved nowhere.
* `stringKept_closed_iff`, `stringKept_model_closed`: for every stored constant with no level parameter the
  bounded clause is upstream's unrestricted one (`ModelOfAll`).

## What is checked outside Lean, for this subject

* **Acceptance `h`**, by running the compiled proved core of the same tree on the export at the default budget
  of 20,000,000 steps per declaration (`proved-core check --list`: exit 0, `ACCEPTED: all 726 declarations
  (590 definitions and theorems, 136 members of 41 inductive blocks; theorems accepted: 242 of 242)`), in the
  same run of this project's unpublished build script as the build (its
  log names the version). `h` is about this package's own `ProvedCore.run`, so another version's acceptance
  does not discharge it.
* **That `StringKept.decls` is the reading of that export**: that script re-runs `subject-gen` on it
  and requires its output to equal the committed `StringKept/Decls.lean` byte for byte (its header comment aside), runs
  the round trip (the elaborated term's printed text equals the reader's serialization), and checks that
  the export proved-core accepted has the sha256 written in `Decls.lean`'s header. Nothing in Lean states
  that `StringKept.decls` is the reading of that file.
* **The rewriting of projections**: the fragment has no projection, so the reader replaces each `s.i` by an
  application of the structure's recursor (46 in this subject by the generator's count, `rewritten-projections`;
  all in the values of definitions, none in a type or a theorem's proof). The core checks the terms that
  result; that each means the projection it replaces is not proved.
* **The reading of the 7 Nat literals above 256**: read as `Nat.add (Nat.mul 257 q) r`, the
  reading proved to denote the literal when `Nat.add` and `Nat.mul` are addition and multiplication
  (`ProvedCore.natDenote_natLitTerm`); that the file's constants named `Nat.add`, `Nat.mul` are those
  operations is a stated reading obligation (the core checks their types, not what they compute). The
  literals up to 256 are `Nat.succ` chains over `Nat.zero`, constructors of the file's `Nat` block.
  The reader layer declines a file with a literal unless its `Nat` block and the listed `Nat` operations it
  declares have pinned texts (the literal pins, an executable check outside the proved part). The pins were
  generated from this very export, so on this subject the check compares the file with itself. What is left
  is that this export's `Nat` block and operations are Lean 4.34.1's, which rests on where the export came
  from, and that Lean's own definitions are the numbers and the operations their names say.

## What the model clause leaves open

The clause asks the 165 constants with level parameters only at the 244 pairs of a constant and its level
values that `StringKept.A` lists; at any other valuation the conclusion says nothing about them.
-/

namespace BoundedFragmentLink

/-- **The bounded model theorem for the first subject with String kept**. If the proved
core accepts every declaration of `StringKept.decls`, its fragment declarations have a model of their
constants at every valuation in `StringKept.A`, in `ZFSet.{3}` with bounded-chain's instance
`IndLibB 3 ZFSet.{3}`; and every inductive block's records agree with the generated block that is stored, the
recursor's type and rules only after the consumed annotations are removed from the generated ones. The model
is a model of the generated blocks; that each consumed annotation is an identity is the separate
`stringKept_annotations_identity`, and that the file's recursor type is definitionally equal to the stored one
is argued, proved nowhere. Only acceptance `h` is a hypothesis; the census is proved by kernel
evaluation (`stringKept_census`). -/
theorem stringKept_model (budget : Nat)
    (h : ∀ it ∈ (ProvedCore.run StringKept.decls budget).items, it.outcome = .accepted) :
    (∃ M : Fragment.Name → List Nat → ZFSet.{3}, @BoundedFragment.IsModel ZFSet.{3}
        (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib (fun c vs => (c, vs) ∈ StringKept.A) M
        (Fragment.constantsOf (StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted))) ∧
      ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ StringKept.decls →
        ∃ S, ProvedCore.specOfE types ctors recs = .ok S ∧ ProvedCore.BlockMatches types ctors recs S :=
  run_model_bounded 3 ZFSet.{3} StringKept.decls budget h StringKept.A stringKept_census

/-- **The String-kept subject's consumed annotations are identities.** If the proved core accepts every
declaration of `StringKept.decls`, then for every inductive block of it, each annotation name its recursor
comparison consumes (`ProvedCore.annConsumedRec`; `outParam` in six blocks, none in the others:
`stringKept_blocks_annotations`) is stored, in the environment of the declarations before the block, as the
identity on its type argument (`ProvedCore.annIdentB`). `ProvedCore.run_blocks_annotations` at this subject;
it says nothing about definitional equality of the two recursor types. -/
theorem stringKept_annotations_identity (budget : Nat)
    (h : ∀ it ∈ (ProvedCore.run StringKept.decls budget).items, it.outcome = .accepted) :
    ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ StringKept.decls →
      ∃ S before after, ProvedCore.specOfE types ctors recs = .ok S ∧
        StringKept.decls = before ++ Checker.Translate.FDecl.induct types ctors recs :: after ∧
        ∀ n ∈ ProvedCore.annConsumedRec S,
          ProvedCore.annIdentB (Fragment.applyAll (before.flatMap fun d => ProvedCore.toDecls d .accepted)
            Fragment.Env.empty).find? n = true :=
  ProvedCore.run_blocks_annotations StringKept.decls budget h

/-- **What the bound costs on the String-kept subject's closed constants: nothing.** For every stored
constant with no level parameter, the bounded clause of `stringKept_model` is upstream's unrestricted one
(`ModelOfAll`), in `ZFSet.{3}` with the bridge's `SetLib`. -/
theorem stringKept_closed_iff (M : Fragment.Name → List Nat → ZFSet.{3}) :
    ∀ c ci, Fragment.constantsOf
        (StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted) c ci →
      ci.lparams = [] →
      (@BoundedFragment.ModelOf ZFSet.{3} (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib
          (fun c vs => (c, vs) ∈ StringKept.A) M c ci ↔
        @BoundedFragment.ModelOfAll ZFSet.{3} (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib
          M c ci) :=
  fun c ci hc hps =>
    @BoundedFragment.ModelOf_iff_of_closed ZFSet.{3}
      (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib (fun c vs => (c, vs) ∈ StringKept.A)
      M c ci hps
      (stringKept_closed_admitted c ci hc hps)

/-- **The String-kept model with the closed constants unrestricted**: the model of `stringKept_model`, in
which moreover every stored constant with no level parameter satisfies upstream's unrestricted clause. -/
theorem stringKept_model_closed (budget : Nat)
    (h : ∀ it ∈ (ProvedCore.run StringKept.decls budget).items, it.outcome = .accepted) :
    ∃ M : Fragment.Name → List Nat → ZFSet.{3},
      @BoundedFragment.IsModel ZFSet.{3} (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib
          (fun c vs => (c, vs) ∈ StringKept.A) M
          (Fragment.constantsOf (StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted)) ∧
        ∀ c ci, Fragment.constantsOf
            (StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted) c ci →
          ci.lparams = [] →
          @BoundedFragment.ModelOfAll ZFSet.{3} (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib
            M c ci := by
  obtain ⟨⟨M, hM⟩, -⟩ := stringKept_model budget h
  exact ⟨M, hM, fun c ci hc hps => (stringKept_closed_iff M c ci hc hps).1 (hM c ci hc)⟩

end BoundedFragmentLink
