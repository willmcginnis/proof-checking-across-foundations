/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptanceLink.FirstSubjectAccepted
import KernelAcceptanceLink.General
import BoundedFragmentLink.NoProofOfFalse
import BoundedFragmentLink.FirstSubjectExact

/-!
# The first subject's headline theorems, with no acceptance hypothesis

Each theorem here is its namesake in `bounded-fragment/link/` (the name without `_proved`) with
`(budget)` and `(h)` removed and nothing else changed (`KernelAcceptanceLinkTests/SameStatement.lean` checks
that on the elaborated statements). `h` was: every item of `ProvedCore.run FirstSubject.decls budget` is
accepted, established by running the compiled proved core outside Lean. In its place the proofs use
`firstSubject_checks` and `firstSubject_blocks` (`FirstSubjectAccepted.lean`), theorems Lean's kernel checked.

All six theorems of that package about this subject that have `h` are here: `firstSubject_model`,
`firstSubject_model_closed`, `firstSubject_blocks_faithful_exact`, `firstSubject_no_proof_of_false`,
`firstSubject_not_infer_forallProp`, `firstSubject_no_theorem_of_false`. The subject declares no `False`, so there
is no statement about its own.

**What this does not say.**

* **Nothing about 23 of the 218 theorems on this project's list for ✱1 to ✱5.** The subject is the other 195, with
  everything they use. Left out are the ones whose proofs reach the formalization's hypothesis rule: 22 numbered
  propositions of ✱4 and ✱5 and the schema `PM.Pf.orE_schema`.
* Not that the proved core's `run` accepts the first subject: that is not proved in Lean. What is proved, and
  used, is that the subject's declarations pass con-leche's judgments and that its blocks' records agree with the
  generated blocks that are stored. No block of this subject consumes an annotation, so that agreement is exact
  (`firstSubject_blocks_faithful_exact_proved`).
* **Projections are rewritten by the reader**, outside the kernel (2 in this subject, in the values of two
  definitions): that each term put in place of a projection means that projection is not proved. The export has no
  Nat literals.
* **`String` is swapped for `Nat`** in this subject: the export is a slice of the formalization's compiled Lean code
  with `String` replaced by `Nat`, not that code itself. The cut and the swap are done and checked outside Lean;
  that the content does not depend on what an atom is is an argument, checked by no machine.
* That `FirstSubject.decls` is the reading of the export file stays a check outside Lean (sha256,
  byte-identical regeneration, round trip); so does that the slice comes from the formalization's compiled Lean code.
* The theorems rest on Lean's kernel, which now checked the derivations too (large proof terms), and on
  `propext`, `Classical.choice`, `Quot.sound`.
* As in the theorems of `bounded-fragment/link/`: the model is in Mathlib's `ZFSet.{3}` and speaks of each constant only at the
  valuations `FirstSubject.A` admits (sorts below 3); the 17 constants with level parameters are covered at
  32 listed pairs of a constant and its level values, and at any other values nothing is said about them. It is a model, not a derivation in the formalized calculus.
* Nothing here says that Lean, or con-leche's fragment in general, is consistent.
-/

namespace KernelAcceptanceLink

open BoundedFragmentLink

/-- **A model of the first subject.** Its fragment declarations have a model of their constants at every
valuation in `FirstSubject.A`, in `ZFSet.{3}` with bounded-chain's instance `IndLibB 3 ZFSet.{3}`; and every
inductive block's records agree with the generated block that is stored (`BlockMatches`; no block of this subject
consumes an annotation). No hypothesis. (`firstSubject_model` without `h`.) -/
theorem firstSubject_model_proved :
    (∃ M : Fragment.Name → List Nat → ZFSet.{3},
        @BoundedFragment.IsModel ZFSet.{3} (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib
          (fun c vs => (c, vs) ∈ FirstSubject.A) M
          (Fragment.constantsOf (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted))) ∧
      ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ FirstSubject.decls →
        ∃ S, ProvedCore.specOfE types ctors recs = .ok S ∧
          ProvedCore.BlockMatches types ctors recs S :=
  checked_model_bounded 3 ZFSet.{3} FirstSubject.decls firstSubject_checks firstSubject_blocks
    FirstSubject.A firstSubject_census

/-- **The same model, with the closed constants unrestricted**: every stored constant with no level parameter
moreover satisfies upstream's unrestricted clause (`ModelOfAll`). (`firstSubject_model_closed` without `h`.) -/
theorem firstSubject_model_closed_proved :
    ∃ M : Fragment.Name → List Nat → ZFSet.{3},
      @BoundedFragment.IsModel ZFSet.{3} (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib
          (fun c vs => (c, vs) ∈ FirstSubject.A) M
          (Fragment.constantsOf (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted)) ∧
        ∀ c ci, Fragment.constantsOf
            (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) c ci →
          ci.lparams = [] →
          @BoundedFragment.ModelOfAll ZFSet.{3} (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib
            M c ci := by
  obtain ⟨⟨M, hM⟩, -⟩ := firstSubject_model_proved
  exact ⟨M, hM, fun c ci hc hps => (firstSubject_closed_iff M c ci hc hps).1 (hM c ci hc)⟩

/-- **The first subject's blocks, compared exactly**: every inductive block's records agree with the
generated block that is stored, the recursor's type and rules compared exactly, no annotation removed
(`BlockMatchesExact`).
(`firstSubject_blocks_faithful_exact` without `h`.) -/
theorem firstSubject_blocks_faithful_exact_proved :
    ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ FirstSubject.decls →
      ∃ S, ProvedCore.specOfE types ctors recs = .ok S ∧
        ProvedCore.BlockMatchesExact types ctors recs S := by
  intro types ctors recs hm
  obtain ⟨S, hS, hB⟩ := firstSubject_blocks types ctors recs hm
  exact ⟨S, hS,
    (ProvedCore.BlockMatches_iff_exact (firstSubject_blocks_exact types ctors recs hm S hS)).1 hB⟩

-- stated for every level oracle on purpose, as in BoundedFragmentLink/NoProofOfFalse.lean
set_option linter.concreteInstances false

/-- **The first subject proves no `∀ p : Prop, p`.** In the environment its declarations end in, no closed
term `t` that is `Below` 3 at a valuation `φ` (sorts below 3, constants only at valuations `FirstSubject.A`
admits) is inferred a type `T` that the fragment's definitional equality relates to `∀ p : Prop, p`
(`Expr.pi (.sort .zero) (.bvar 0)`). It is about con-leche's judgments; it does not say that Lean is
consistent. (`firstSubject_no_proof_of_false` without `h`.) -/
theorem firstSubject_no_proof_of_false_proved [Fragment.LevelOracle]
    (φ : Fragment.Name → Nat) (t T : Fragment.Expr)
    (hb : BoundedFragment.Below (fun c vs => (c, vs) ∈ FirstSubject.A) 3 φ t)
    (ht : Fragment.Infer (Fragment.applyAll
      (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] t T)
    (hd : Fragment.DefEq (Fragment.applyAll
      (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] T
      (.pi (.sort .zero) (.bvar 0))) :
    False :=
  checked_no_proof_of_false_bounded 3 ZFSet.{3} (by decide) FirstSubject.decls firstSubject_checks
    FirstSubject.A firstSubject_census φ t T hb ht hd

/-- **No closed term has the type `∀ p : Prop, p` itself** in the first subject's environment, among the terms
`Below` 3 at the admitted valuations. (`firstSubject_not_infer_forallProp` without `h`.) -/
theorem firstSubject_not_infer_forallProp_proved [Fragment.LevelOracle]
    (φ : Fragment.Name → Nat) (t : Fragment.Expr)
    (hb : BoundedFragment.Below (fun c vs => (c, vs) ∈ FirstSubject.A) 3 φ t) :
    ¬ Fragment.Infer (Fragment.applyAll
      (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] t
      (.pi (.sort .zero) (.bvar 0)) :=
  fun ht => firstSubject_no_proof_of_false_proved φ t _ hb ht .refl

/-- **No theorem of `∀ p : Prop, p` passes the fragment's theorem check after the first subject**
(`Fragment.ThmOk` in the environment its declarations end in), when its proof is `Below` 3 at the admitted
valuations. (`firstSubject_no_theorem_of_false` without `h`.) -/
theorem firstSubject_no_theorem_of_false_proved [Fragment.LevelOracle]
    (c : Fragment.Name) (ci : Fragment.ConstInfo) (v : Fragment.Expr) (φ : Fragment.Name → Nat)
    (hok : Fragment.ThmOk (Fragment.applyAll
      (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) c ci v)
    (hty : ci.type = .pi (.sort .zero) (.bvar 0))
    (hb : BoundedFragment.Below (fun c vs => (c, vs) ∈ FirstSubject.A) 3 φ v) :
    False := by
  obtain ⟨-, ⟨-, -, ⟨v', T, hk, hinf, hdef, -⟩, -⟩, -⟩ := hok
  have hv : v = v' := Fragment.ConstKind.defn.inj hk
  subst hv
  have hdef' : Fragment.DefEq (Fragment.applyAll
      (FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] T
      ci.type := hdef
  rw [hty] at hdef'
  exact firstSubject_no_proof_of_false_proved φ v T hb hinf hdef'

end KernelAcceptanceLink
