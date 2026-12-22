/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
The end theorems.
-/
import ProvedCore.EndToEnd
import BoundedFragment.Main
import BoundedFragment.Census
import BoundedFragmentLink.Bridge
import BoundedFragmentLink.FirstSubject.Decls
import BoundedFragmentLink.FirstSubject.A
import BoundedChain.ZF.Instance

/-!
# End to end, over bounded level valuations

proved-core's top theorem `ProvedCore.run_model` says: if the proved core accepts every declaration
of a run, the run's declarations (read as the fragment's by `toDecls · .accepted`) have a model in
every `V` with con-leche's libraries, whose universe chain is unbounded. The theorems here say the
same of a **bounded** chain: in any `V` with bounded-chain's classes `IndLibB N V` (the universe laws
hold only up to `N`), at every level valuation an admissible set `A` admits, when the run's stored
syntax stays below `N` at those valuations.

* `run_model_bounded_of`: the general form, with the level invariant `DeclsBelow adm N` (`Below.lean`)
  as a hypothesis.
* `run_model_bounded`: the same with the invariant checked by the decidable census
  (`levelCensus N A … = true`, `Census.lean`) and `adm` the membership in `A`.
* `run_model_bounded_covered`: the same with coverage as a further hypothesis
  (`censusCovers A … = true`), and a third conjunct: every stored constant has a valuation of its
  parameter count in `A`.
* `firstSubject_model`: the first subject (its 399 stored constants, `FirstSubject.decls`) in
  `ZFSet.{3}` with bounded-chain's instance `IndLibB 3 ZFSet.{3}` (no hypothesis), the census proved by
  kernel evaluation (`decide +kernel`, never `native_decide`): only acceptance `h` stays a hypothesis,
  as in every proved-core theorem.
* `firstSubject_every_constant_admitted`: every stored constant of the first subject has an admissible
  valuation of its parameter count, so no clause of `firstSubject_model` is vacuous for lack of one.
* `firstSubject_closed_iff`, `firstSubject_model_closed`: for every stored constant with no level
  parameter the bounded clause is upstream's unrestricted one (`ModelOf_iff_of_closed`), so for those
  constants the conclusion says what `run_model`'s does (in the bounded `V`).

## How much the conclusions say

**With an empty admission list the model clause is vacuous** (the inductive-block conclusion still holds). `levelCensus N [] ds = true` for any
scoped, hole-free `ds` (with `A = []` no valuation is admitted, so there is nothing to check), and
then `run_model_bounded`'s model clause asks no constant at any valuation: it holds of every `M`.
`run_model_bounded` and `run_model_bounded_of` on their own can therefore be vacuous. What rules
that out is coverage (`censusCovers`, `censusCovers_sound`), a separate check:
`run_model_bounded_covered` takes it as a hypothesis and states its consequence, and for the first
subject it is proved by kernel evaluation (`firstSubject_covers`,
`firstSubject_every_constant_admitted`). Coverage guarantees one admitted valuation per constant,
not every valuation.

**What `firstSubject_model` says, constant by constant**, read from `FirstSubject.A` (414 pairs; 399
distinct names, one per stored constant). The 382 constants with no level parameter are admitted at
`[]`, and for each of them the clause is upstream's unrestricted one (`firstSubject_closed_iff`,
`firstSubject_model_closed`). The 17 constants with level parameters are asked only at these
valuations (32 pairs, in `A`'s order of first appearance):

* `List.rec`: `[0, 0]`, `[2, 0]`, `[1, 0]`
* `List`, `List.nil`, `List.cons`: `[0]` each
* `Nat.rec`: `[0]`
* `PUnit.rec`: `[0, 0]`
* `PUnit`, `PUnit.unit`: `[0]`, `[1]` each
* `PProd.rec`: `[0, 0, 0]`, `[0, 0, 1]`, `[1, 1, 1]`
* `PProd`, `PProd.mk`: `[0, 0]`, `[0, 1]`, `[1, 1]` each
* `List.below`, `List.brecOn.go`, `List.brecOn`, `List.casesOn`: `[0, 0]`, `[1, 0]` each
* `PM.F.rec`: `[0]`
* `PM.ctx.match_1`: `[0]`, `[1]`

At any other valuation the conclusion says nothing about these constants. `A` is the census's
closure (`censusClosure`, written out by `Scripts/FirstSubjectAGen.lean`): every stored constant at
its all-zero valuation, closed under the valuations the subject's own syntax reaches from those.

## What is checked outside the kernel

* **`FirstSubject.decls` is tied to the input file outside the kernel.** The input is
  `star1-5-no-hy-195.string-as-nat.ndjson` (the first subject at commit 6b95af9), sha256
  `6fd53cecd4b17387e4a0e9b3755c9515bed13c539742e02c8ff975ff0cc0d7f8` (the link harness passes it to the generator, which writes it into `Decls.lean`'s
  header). This
  project's unpublished build script, in its full mode,
  logs that sha256, re-runs the generator `first-subject-gen` on the file in a container and requires
  its output to equal the committed `FirstSubject/Decls.lean` byte for byte (for this published copy, once the output's header comment is rewritten as the published file's), and runs the round trip
  (the elaborated term's printed text equals the reader's own serialization of the file). Nothing in
  Lean states that `FirstSubject.decls` is the reading of that file.
* **Projections are rewritten by the reader**, outside the kernel: the fragment has none, so the reader
  replaces each `s.i` by an application of the structure's recursor (2 in this subject by the generator's
  count, `rewritten-projections`, in the values of two definitions). The proved core checks the terms that
  result; that each means the projection it replaces is not proved.
* **Acceptance `h` is established by running proved-core's compiled checker** on the same file, at the default
  budget of 20,000,000 steps per declaration (this project's unpublished build script runs it), as for every proved-core
  theorem; it stays a hypothesis here. `h` is about this package's own `ProvedCore.run`, so it is
  established by running the proved core of the same tree, whose version that script's log names; an earlier
  version's acceptance does not discharge it.

The judgments (`Checks`, `Decl`, `constantsOf`, …) and proved-core's `run`, `toDecls`, `specOfE`,
`BlockMatches` are imported, never copied. The `SetLib` in every conclusion is the one the bridge
(`Bridge.lean`) builds from the given `IndLibB N V`: `bound := N`, every other field the given
instance's.
-/

namespace BoundedFragmentLink

universe w

/-- **An accepted run stores only plain blocks**: every `Decl.ind S` among the fragment declarations
`toDecls · .accepted` of a list of reader declarations comes from `specOfE`, which builds no nested
class (`ProvedCore.specOfE_nest`). -/
theorem toDecls_accepted_plain (decls : List Checker.Translate.FDecl) :
    ∀ S, Fragment.Decl.ind S ∈ decls.flatMap (fun d => ProvedCore.toDecls d .accepted) →
      S.nest = none := by
  intro S hS
  obtain ⟨d, -, hd⟩ := List.mem_flatMap.mp hS
  cases d with
  | defn c v => simp [ProvedCore.toDecls] at hd
  | thm c v => simp [ProvedCore.toDecls] at hd
  | induct types ctors recs =>
    cases hE : ProvedCore.specOfE types ctors recs with
    | ok S' =>
      rw [ProvedCore.toDecls_ind hE] at hd
      have hS' : S = S' := by simpa using hd
      subst hS'
      exact ProvedCore.specOfE_nest hE
    | error e =>
      have h0 : ProvedCore.toDecls (.induct types ctors recs) .accepted = [] := by
        simp only [ProvedCore.toDecls, hE]
      rw [h0] at hd
      simp at hd

-- `letI` (inlined), as `ProvedCore.run_model` does: the instance the proof passes to `model_exists` is
-- then literally the bridge's structure; Mathlib's style linter would prefer `let` in a proof.
set_option linter.style.haveILetI false in
/-- **The top theorem over a bounded chain, general form**. If the proved core accepts
every declaration of the run, and the run's fragment declarations satisfy the level invariant
`DeclsBelow adm N` (every stored syntax below `N` at every valuation `adm` admits, `Below.lean`), then
they have a model of their constants at the admitted valuations in every `V` with bounded-chain's
classes up to `N` (the `SetLib` is the bridge's, `bound := N`); and every inductive block of the input
has records that agree with the generated block that is stored, the recursor's type and rules only after
the consumed annotations are removed (verbatim `ProvedCore.run_model`'s second conjunct; that each consumed
annotation is stored as the identity is the separate `ProvedCore.run_blocks_annotations`).

The model clause asks each constant only at the valuations `adm` admits, so on its own this can be
vacuous: with `adm` false everywhere `hlev` holds of any declarations without a hole and the
clause holds of every `M`. Whether a constant is asked at all is a separate matter (coverage:
`run_model_bounded_covered`, `firstSubject_every_constant_admitted`). -/
theorem run_model_bounded_of (N : Nat) (V : Type w) [BoundedChain.IndLibB N V]
    (decls : List Checker.Translate.FDecl) (budget : Nat)
    (h : ∀ it ∈ (ProvedCore.run decls budget).items, it.outcome = .accepted)
    (adm : Fragment.Name → List Nat → Prop)
    (hlev : BoundedFragment.DeclsBelow adm N
      (decls.flatMap fun d => ProvedCore.toDecls d .accepted)) :
    (∃ M : Fragment.Name → List Nat → V,
        @BoundedFragment.IsModel V (BoundedFragment.IndLib.ofIndLibB N V).toSetLib adm M
          (Fragment.constantsOf (decls.flatMap fun d => ProvedCore.toDecls d .accepted))) ∧
      ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ decls →
        ∃ S, ProvedCore.specOfE types ctors recs = .ok S ∧
          ProvedCore.BlockMatches types ctors recs S := by
  letI : Fragment.LevelOracle := ProvedCore.classicalOracle
  letI : BoundedFragment.IndLib V := BoundedFragment.IndLib.ofIndLibB N V
  exact ⟨BoundedFragment.model_exists V (ProvedCore.run_accepts decls budget h ProvedCore.classicalOracle).1
      adm hlev (toDecls_accepted_plain decls),
    ProvedCore.run_blocks_faithful decls budget h⟩

/-- **The top theorem over a bounded chain**. As `run_model_bounded_of`, with the level
invariant checked by the decidable census: if `levelCensus N A` passes on the run's fragment
declarations, they have a model at every valuation the list `A` admits for each constant
(`adm c vs := (c, vs) ∈ A`), in every `V` with bounded-chain's classes up to `N`.

**On its own this can be vacuous.** `levelCensus N [] ds = true` for any scoped `ds` without a
hole (with `A = []` there is nothing to check), and then the model clause asks no constant at any
valuation, so it holds of every `M`. That every stored constant is asked at least once comes from coverage, a separate check:
`run_model_bounded_covered` adds `censusCovers A … = true` and concludes that every stored constant
has an admitted valuation of its parameter count. -/
theorem run_model_bounded (N : Nat) (V : Type w) [BoundedChain.IndLibB N V]
    (decls : List Checker.Translate.FDecl) (budget : Nat)
    (h : ∀ it ∈ (ProvedCore.run decls budget).items, it.outcome = .accepted)
    (A : List (Fragment.Name × List Nat))
    (hlev : BoundedFragment.levelCensus N A
      (decls.flatMap fun d => ProvedCore.toDecls d .accepted) = true) :
    (∃ M : Fragment.Name → List Nat → V,
        @BoundedFragment.IsModel V (BoundedFragment.IndLib.ofIndLibB N V).toSetLib
          (fun c vs => (c, vs) ∈ A) M
          (Fragment.constantsOf (decls.flatMap fun d => ProvedCore.toDecls d .accepted))) ∧
      ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ decls →
        ∃ S, ProvedCore.specOfE types ctors recs = .ok S ∧
          ProvedCore.BlockMatches types ctors recs S :=
  run_model_bounded_of N V decls budget h _ (BoundedFragment.levelCensus_sound hlev)

/-- **The top theorem over a bounded chain, with coverage**. As
`run_model_bounded`, with the coverage check `censusCovers A … = true` (`Census.lean`) as a further
hypothesis, and a third conjunct, its consequence (`censusCovers_sound`): every constant the run's
fragment declarations store has a valuation of its parameter count in `A`, so no constant's clause
of the model is asked at no valuation at all. -/
theorem run_model_bounded_covered (N : Nat) (V : Type w) [BoundedChain.IndLibB N V]
    (decls : List Checker.Translate.FDecl) (budget : Nat)
    (h : ∀ it ∈ (ProvedCore.run decls budget).items, it.outcome = .accepted)
    (A : List (Fragment.Name × List Nat))
    (hlev : BoundedFragment.levelCensus N A
      (decls.flatMap fun d => ProvedCore.toDecls d .accepted) = true)
    (hcov : BoundedFragment.censusCovers A
      (decls.flatMap fun d => ProvedCore.toDecls d .accepted) = true) :
    (∃ M : Fragment.Name → List Nat → V,
        @BoundedFragment.IsModel V (BoundedFragment.IndLib.ofIndLibB N V).toSetLib
          (fun c vs => (c, vs) ∈ A) M
          (Fragment.constantsOf (decls.flatMap fun d => ProvedCore.toDecls d .accepted))) ∧
      (∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ decls →
        ∃ S, ProvedCore.specOfE types ctors recs = .ok S ∧
          ProvedCore.BlockMatches types ctors recs S) ∧
      ∀ c ci, Fragment.constantsOf (decls.flatMap fun d => ProvedCore.toDecls d .accepted) c ci →
        ∃ vs : List Nat, vs.length = ci.lparams.length ∧ (c, vs) ∈ A := by
  obtain ⟨hM, hB⟩ := run_model_bounded N V decls budget h A hlev
  refine ⟨hM, hB, ?_⟩
  intro c ci hc
  obtain ⟨d, hd, hm⟩ := hc
  exact BoundedFragment.censusCovers_sound hcov d hd (c, ci) hm

/-! ## The first subject, in `ZFSet.{3}` -/

set_option maxHeartbeats 0 in
/-- **The census of the first subject at `N = 3`**, by kernel evaluation. -/
theorem firstSubject_census :
    BoundedFragment.levelCensus 3 FirstSubject.A
      (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- **Coverage of the first subject**, by kernel evaluation: every stored constant has an entry of
its parameter count in `FirstSubject.A`. -/
theorem firstSubject_covers :
    BoundedFragment.censusCovers FirstSubject.A
      (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) = true := by
  decide +kernel

/-- **The closed corollary**. If the proved core accepts every declaration of the
first subject, its fragment declarations have a model of their constants at every valuation in
`FirstSubject.A`, in `ZFSet.{3}` with bounded-chain's instance `IndLibB 3 ZFSet.{3}` (the universe
chain `chain3`, no hypothesis); and every inductive block's records agree with the generated block that is
stored (`BlockMatches`; no block of this subject consumes an annotation, `firstSubject_blocks_exact`).
Only acceptance `h` is a hypothesis; the census is proved inside, by kernel evaluation. -/
theorem firstSubject_model (budget : Nat)
    (h : ∀ it ∈ (ProvedCore.run FirstSubject.decls budget).items, it.outcome = .accepted) :
    (∃ M : Fragment.Name → List Nat → ZFSet.{3},
        @BoundedFragment.IsModel ZFSet.{3} (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib
          (fun c vs => (c, vs) ∈ FirstSubject.A) M
          (Fragment.constantsOf (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted))) ∧
      ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ FirstSubject.decls →
        ∃ S, ProvedCore.specOfE types ctors recs = .ok S ∧
          ProvedCore.BlockMatches types ctors recs S :=
  run_model_bounded 3 ZFSet.{3} FirstSubject.decls budget h FirstSubject.A firstSubject_census

/-- **No clause of `firstSubject_model` is vacuous for lack of an admissible valuation**: every
constant the first subject stores has a valuation of its parameter count in `FirstSubject.A`. -/
theorem firstSubject_every_constant_admitted :
    ∀ c ci, Fragment.constantsOf
        (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) c ci →
      ∃ vs : List Nat, vs.length = ci.lparams.length ∧ (c, vs) ∈ FirstSubject.A := by
  intro c ci hc
  obtain ⟨d, hd, hm⟩ := hc
  exact BoundedFragment.censusCovers_sound firstSubject_covers d hd (c, ci) hm

/-- Every stored constant of the first subject with no level parameter is admitted at `[]`. -/
theorem firstSubject_closed_admitted :
    ∀ c ci, Fragment.constantsOf
        (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) c ci →
      ci.lparams = [] → (c, ([] : List Nat)) ∈ FirstSubject.A := by
  intro c ci hc hps
  obtain ⟨vs, hlen, hmem⟩ := firstSubject_every_constant_admitted c ci hc
  have hv : vs = [] := List.eq_nil_of_length_eq_zero (by simp [hlen, hps])
  subst hv
  exact hmem

/-- **What the bound costs on the first subject's closed constants: nothing.** For every stored
constant with no level parameter, the bounded clause of `firstSubject_model` is upstream's unrestricted
one (`ModelOfAll`, asked at every list of level values), in `ZFSet.{3}` with the bridge's `SetLib`. -/
theorem firstSubject_closed_iff (M : Fragment.Name → List Nat → ZFSet.{3}) :
    ∀ c ci, Fragment.constantsOf
        (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) c ci →
      ci.lparams = [] →
      (@BoundedFragment.ModelOf ZFSet.{3} (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib
          (fun c vs => (c, vs) ∈ FirstSubject.A) M c ci ↔
        @BoundedFragment.ModelOfAll ZFSet.{3} (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib
          M c ci) :=
  fun c ci hc hps =>
    @BoundedFragment.ModelOf_iff_of_closed ZFSet.{3}
      (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib (fun c vs => (c, vs) ∈ FirstSubject.A)
      M c ci hps
      (firstSubject_closed_admitted c ci hc hps)

/-- **The closed corollary with the closed constants unrestricted**: the model of `firstSubject_model`,
in which moreover every stored constant with no level parameter satisfies upstream's unrestricted
clause. -/
theorem firstSubject_model_closed (budget : Nat)
    (h : ∀ it ∈ (ProvedCore.run FirstSubject.decls budget).items, it.outcome = .accepted) :
    ∃ M : Fragment.Name → List Nat → ZFSet.{3},
      @BoundedFragment.IsModel ZFSet.{3} (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib
          (fun c vs => (c, vs) ∈ FirstSubject.A) M
          (Fragment.constantsOf (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted)) ∧
        ∀ c ci, Fragment.constantsOf
            (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) c ci →
          ci.lparams = [] →
          @BoundedFragment.ModelOfAll ZFSet.{3} (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib
            M c ci := by
  obtain ⟨⟨M, hM⟩, -⟩ := firstSubject_model budget h
  exact ⟨M, hM, fun c ci hc hps => (firstSubject_closed_iff M c ci hc hps).1 (hM c ci hc)⟩

end BoundedFragmentLink
