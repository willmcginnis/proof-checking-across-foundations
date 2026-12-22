/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
New in link 0.4.0: the bounded model theorem over a reflexive block,
its test (shapes copied from the
String-kept subject's in StringKeptEnd.lean).
-/
import BoundedFragmentLink.EndToEnd
import BoundedFragmentLink.QFCensus

/-!
# `QF`, a small file with reflexive fields, in `ZFSet.{3}`

proved-core 0.6.0 checks reflexive fields (a constructor field that is a function into the block: here
the last field of `PM.QF.all`, of type `V t → PM.QF V`); 0.5.0 declined them at the front door. Every
piece downstream (the fragment's `IndOk`, the generated recursor's inductive hypotheses for a reflexive
field, ι; the bounded copy's `BlockModel`, `IndRec`, `InstallInd`) existed before; `model_exists`
excludes only nested blocks. This
file is its test: the bounded model theorem, built over a subject with a reflexive
block (`run_model_bounded` at `ZFSet.{3}`, with the census `qf_census` proved by kernel evaluation).

## What is checked outside Lean, for this subject

* **Acceptance `h`**, by running the compiled proved core of the same tree on that file at the default
  budget of 20,000,000 steps per declaration (`proved-core check --list`: exit 0, `ACCEPTED: all 21
  declarations (0 definitions and theorems, 21 members of 4 inductive blocks; theorems accepted: 0 of 0)`), in
  the same run of this project's unpublished build script as the build (its log
  names the version).
* **That `QF.decls` is the reading of that file**: that script re-runs `subject-gen` on it
  and requires its output to equal the committed `QF/Decls.lean` byte for byte (its header comment aside), runs the round trip
  (the elaborated term's printed text equals the reader's serialization), and checks that the file
  proved-core accepted has the sha256 written in `Decls.lean`'s header. Nothing in Lean states that
  `QF.decls` is the reading of that file. The file has no Nat or String literal and no projection, so
  neither the reading of literals nor the rewriting of projections (StringKeptEnd.lean) arises.

The model clause asks the 7 constants with level parameters only at the one valuation each that `QF.A` lists
(all zeros); at any other the conclusion says nothing about them.
-/

namespace BoundedFragmentLink

/-- **The bounded model theorem over a reflexive block**. If the proved core accepts every
declaration of `QF.decls` (the file `d-qf.ndjson`, whose block `PM.QF` has reflexive fields), its
fragment declarations have a model of their constants at every valuation in `QF.A`, in `ZFSet.{3}` with
bounded-chain's instance `IndLibB 3 ZFSet.{3}`; and every inductive block's records agree with the generated
block that is stored (`BlockMatches`). Only acceptance `h` is a hypothesis (discharged outside Lean at the default
budget); the census is proved by kernel evaluation (`qf_census`). -/
theorem qf_model (budget : Nat)
    (h : ∀ it ∈ (ProvedCore.run QF.decls budget).items, it.outcome = .accepted) :
    (∃ M : Fragment.Name → List Nat → ZFSet.{3}, @BoundedFragment.IsModel ZFSet.{3}
        (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib (fun c vs => (c, vs) ∈ QF.A) M
        (Fragment.constantsOf (QF.decls.flatMap fun d => ProvedCore.toDecls d .accepted))) ∧
      ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ QF.decls →
        ∃ S, ProvedCore.specOfE types ctors recs = .ok S ∧ ProvedCore.BlockMatches types ctors recs S :=
  run_model_bounded 3 ZFSet.{3} QF.decls budget h QF.A qf_census

end BoundedFragmentLink
