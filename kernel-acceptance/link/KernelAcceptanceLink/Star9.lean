/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptanceLink.Star9Accepted
import KernelAcceptanceLink.General
import BoundedFragmentLink.Star9End
import BoundedFragmentLink.Star9NoProofOfFalse

/-!
# The headline theorems for ✱9 without ✱9·31, with no acceptance hypothesis

As `FirstSubject.lean`: each theorem is its namesake in `bounded-fragment/link/` (the name without
`_proved`) with `(budget)` and `(h)` removed and nothing else changed
(`KernelAcceptanceLinkTests/SameStatementStar9.lean`). In place of `h` the proofs use `star9_checks` and
`star9_blocks` (`Star9Accepted.lean`), theorems Lean's kernel checked.

All six theorems of that package about this subject that have `h` are here: `star9_model`, `star9_model_closed`,
`star9_no_proof_of_false`, `star9_not_infer_forallProp`, `star9_no_theorem_of_false`,
`star9_no_proof_of_False_constant`.

**What this does not say.**

* **Nothing about ✱9·31.** The subject is 27 of ✱9's 28 propositions, each for every reading; ✱9·31 is not in it in
  any form (`BoundedFragmentLink/Star9End.lean`). In this module `Star9` and the
  `star9_…` theorems are about the file without ✱9·31.
* **`String` is swapped for `Nat`.** The theorems are about the swapped slice: the atoms `"p"`, `"q"`, `"r"` are 0,
  1, 2 there. That ✱9's propositional content does not depend on what an atom is is an argument, checked by no
  machine. The three literals are read as `Nat.succ` chains over `Nat.zero`.
* Not that the proved core's `run` accepts this subject: what is proved is that its declarations pass con-leche's
  judgments and that its blocks' records agree with the generated blocks that are stored. No block of this subject
  consumes an annotation (`BoundedFragmentLink.star9_blocks_annotations`), so there is no statement here that one
  is an identity, and that package states none.
* **Projections are rewritten by the reader**, outside the kernel (73 in this subject, in the values of 34
  definitions and the proofs of 2 theorems): that each term put in place of a projection means that projection is
  not proved.
* That `Star9.decls` is the reading of the swapped slice stays a check outside Lean (sha256, byte-identical
  regeneration, round trip); so does that the slice comes from the formalization's compiled Lean code
  (`BoundedFragmentLink/Star9End.lean`).
* The theorems rest on Lean's kernel, which now checked the derivations too (large proof terms), and on `propext`,
  `Classical.choice`, `Quot.sound`.
* As in the theorems of `bounded-fragment/link/`: the model is in Mathlib's `ZFSet.{3}` and speaks of each constant only at the
  valuations `Star9.A` admits (sorts below 3); the 103 constants with level parameters are covered at 197
  listed pairs of a constant and its level values, and at any other values nothing is said about them. It is a model, not a derivation in the formalized
  calculus.
* Nothing here says that Lean, or con-leche's fragment in general, is consistent.
-/

namespace KernelAcceptanceLink

open BoundedFragmentLink

/-- **A model of ✱9 without ✱9·31** (27 of ✱9's 28 propositions; ✱9·31 is not in the subject in any
form). Its fragment declarations have a model of their constants at every valuation in `Star9.A`, in `ZFSet.{3}`
with bounded-chain's instance `IndLibB 3 ZFSet.{3}`; and every inductive block's records agree with the generated
block that is stored (`BlockMatches`: the recursor up to consumed annotations, none here). No hypothesis.
(`star9_model` without `h`.) -/
theorem star9_model_proved :
    (∃ M : Fragment.Name → List Nat → ZFSet.{3}, @BoundedFragment.IsModel ZFSet.{3}
        (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib (fun c vs => (c, vs) ∈ Star9.A) M
        (Fragment.constantsOf (Star9.decls.flatMap fun d => ProvedCore.toDecls d .accepted))) ∧
      ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ Star9.decls →
        ∃ S, ProvedCore.specOfE types ctors recs = .ok S ∧ ProvedCore.BlockMatches types ctors recs S :=
  checked_model_bounded 3 ZFSet.{3} Star9.decls star9_checks star9_blocks Star9.A star9_census

/-- **The same model, with the closed constants unrestricted**: every stored constant with no level parameter
moreover satisfies upstream's unrestricted clause (`ModelOfAll`). (`star9_model_closed` without `h`.) -/
theorem star9_model_closed_proved :
    ∃ M : Fragment.Name → List Nat → ZFSet.{3},
      @BoundedFragment.IsModel ZFSet.{3} (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib
          (fun c vs => (c, vs) ∈ Star9.A) M
          (Fragment.constantsOf (Star9.decls.flatMap fun d => ProvedCore.toDecls d .accepted)) ∧
        ∀ c ci, Fragment.constantsOf
            (Star9.decls.flatMap fun d => ProvedCore.toDecls d .accepted) c ci →
          ci.lparams = [] →
          @BoundedFragment.ModelOfAll ZFSet.{3} (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib
            M c ci := by
  obtain ⟨⟨M, hM⟩, -⟩ := star9_model_proved
  exact ⟨M, hM, fun c ci hc hps => (star9_closed_iff M c ci hc hps).1 (hM c ci hc)⟩

-- stated for every level oracle on purpose, as in BoundedFragmentLink/NoProofOfFalse.lean
set_option linter.concreteInstances false

/-- **✱9 without ✱9·31 proves no `∀ p : Prop, p`.** In the environment its declarations end in,
no closed term `t` that is `Below` 3 at a valuation `φ` (sorts below 3, constants only at valuations
`Star9.A` admits) is inferred a type `T` that the fragment's definitional equality relates to
`∀ p : Prop, p` (`Expr.pi (.sort .zero) (.bvar 0)`). It is about con-leche's judgments; it does not say that Lean
is consistent. (`star9_no_proof_of_false` without `h`.) -/
theorem star9_no_proof_of_false_proved [Fragment.LevelOracle]
    (φ : Fragment.Name → Nat) (t T : Fragment.Expr)
    (hb : BoundedFragment.Below (fun c vs => (c, vs) ∈ Star9.A) 3 φ t)
    (ht : Fragment.Infer (Fragment.applyAll
      (Star9.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] t T)
    (hd : Fragment.DefEq (Fragment.applyAll
      (Star9.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] T
      (.pi (.sort .zero) (.bvar 0))) :
    False :=
  checked_no_proof_of_false_bounded 3 ZFSet.{3} (by decide) Star9.decls star9_checks
    Star9.A star9_census φ t T hb ht hd

/-- **No closed term has the type `∀ p : Prop, p` itself** in the environment of ✱9 without ✱9·31, among the
terms `Below` 3 at the admitted valuations. (`star9_not_infer_forallProp` without `h`.) -/
theorem star9_not_infer_forallProp_proved [Fragment.LevelOracle]
    (φ : Fragment.Name → Nat) (t : Fragment.Expr)
    (hb : BoundedFragment.Below (fun c vs => (c, vs) ∈ Star9.A) 3 φ t) :
    ¬ Fragment.Infer (Fragment.applyAll
      (Star9.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] t
      (.pi (.sort .zero) (.bvar 0)) :=
  fun ht => star9_no_proof_of_false_proved φ t _ hb ht .refl

/-- **No theorem of `∀ p : Prop, p` passes the fragment's theorem check after ✱9 without ✱9·31**
(`Fragment.ThmOk` in the environment its declarations end in), when its proof is `Below` 3 at the admitted
valuations. (`star9_no_theorem_of_false` without `h`.) -/
theorem star9_no_theorem_of_false_proved [Fragment.LevelOracle]
    (c : Fragment.Name) (ci : Fragment.ConstInfo) (v : Fragment.Expr) (φ : Fragment.Name → Nat)
    (hok : Fragment.ThmOk (Fragment.applyAll
      (Star9.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) c ci v)
    (hty : ci.type = .pi (.sort .zero) (.bvar 0))
    (hb : BoundedFragment.Below (fun c vs => (c, vs) ∈ Star9.A) 3 φ v) :
    False := by
  obtain ⟨-, ⟨-, -, ⟨v', T, hk, hinf, hdef, -⟩, -⟩, -⟩ := hok
  have hv : v = v' := Fragment.ConstKind.defn.inj hk
  subst hv
  have hdef' : Fragment.DefEq (Fragment.applyAll
      (Star9.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] T
      ci.type := hdef
  rw [hty] at hdef'
  exact star9_no_proof_of_false_proved φ v T hb hinf hdef'

/-- **✱9 without ✱9·31 proves no `False`, its own declared constant.** In the environment its
declarations end in, no closed term `t` that is `Below` 3 at a valuation `φ` (sorts below 3, constants only at
valuations `Star9.A` admits) is inferred a type `T` that the fragment's definitional equality relates to the
constant `False` at no levels, the `False` this subject declares. It covers exactly the terms
`star9_no_proof_of_false_proved` covers; it says nothing of a term outside them, nor of any other empty type.
(`star9_no_proof_of_False_constant` without `h`.) -/
theorem star9_no_proof_of_False_constant_proved [Fragment.LevelOracle]
    (φ : Fragment.Name → Nat) (t T : Fragment.Expr)
    (hb : BoundedFragment.Below (fun c vs => (c, vs) ∈ Star9.A) 3 φ t)
    (ht : Fragment.Infer (Fragment.applyAll
      (Star9.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] t T)
    (hd : Fragment.DefEq (Fragment.applyAll
      (Star9.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] T
      (.const "False" [])) :
    False :=
  checked_no_proof_of_False_constant_bounded 3 ZFSet.{3} (by decide) Star9.decls star9_checks
    Star9.A star9_census star9_False_stored star9_False_admitted φ t T hb ht hd

end KernelAcceptanceLink
