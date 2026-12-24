/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptanceLink.Star9FullAccepted
import KernelAcceptanceLink.General
import KernelAcceptanceLink.Annotations
import BoundedFragmentLink.Star9FullCensus

/-!
# The headline theorems for ✱9 with ✱9·31: all 28 propositions, no acceptance hypothesis

Each statement is its namesake in `Star9.lean` (`star9_…_proved`) with `Star9.decls` and `Star9.A` replaced by
`Star9Full.decls` and `Star9Full.A` and nothing else changed, but for two whose twin is elsewhere: `star9Full_closed_iff`
(`BoundedFragmentLink.star9_closed_iff`) and `star9Full_annotations_identity_proved` (the String-kept subject's, in
`StringKept.lean`). `KernelAcceptanceLinkTests/SameStatementStar9Full.lean` compares them all, but not the helper `star9Full_annotationsIdentB`. There is
no older theorem with an acceptance hypothesis for this subject: the compiled proved core of that time did not finish on one of its
lemmas, so the hypothesis had not been established. The two model theorems use both `star9Full_checks` and `star9Full_blocks`
(`Star9FullAccepted.lean`), theorems Lean's kernel checked; the four about `False` use the first only;
`star9Full_annotations_identity_proved` and `star9Full_closed_iff` use neither.

**What this does not say.**

* **✱9·31 is here only under the definitions as printed**: `PM.F9.f9_31_printed`, with no added rule (`Reading.printed`), and
  `f9_31_printed_any`, which its proof uses, with any added rule; the other 27 propositions are stated for every reading.
  ✱9·31 under the formalization's two other definitions of "or" is not in the subject.
* **`String` is swapped for `Nat`.** The atoms `""`, `"p"`, `"q"`, `"r"`, `"s"` are 0, 1, 2, 3, 4 there. That ✱9's propositional
  content does not depend on what an atom is is an argument, checked by no machine. The literals are read as `Nat.succ` chains
  over `Nat.zero`.
* Not that the proved core's `run` accepts this subject, which is a matter of running it. What is proved is that its
  declarations pass con-leche's judgments and that its blocks' records agree with the generated blocks that are stored.
* **Three blocks consume an annotation** (`HAdd`, `Membership`, `HAppend`: `outParam`, twice each;
  `BoundedFragmentLink.star9Full_blocks_annotations`): their recursors are compared after it is removed. That `outParam` is stored as
  the identity is `star9Full_annotations_identity_proved`; that the file's own recursor type is definitionally equal to the stored
  one is proved nowhere.
* **Projections are rewritten by the reader**, outside the kernel: that each term put in place of a projection means that
  projection is not proved.
* That `Star9Full.decls` is the reading of the swapped slice stays a check outside Lean (sha256, byte-identical regeneration,
  round trip); so does that the slice comes from the formalization's compiled Lean code.
* The theorems rest on Lean's kernel, which checked the derivations too (large proof terms), and on `propext`,
  `Classical.choice`, `Quot.sound`.
* The model is in Mathlib's `ZFSet.{3}` and speaks of each constant only at the valuations `Star9Full.A` admits (sorts below 3);
  at any other valuation nothing is said about the constants with level parameters. It is a model, not a derivation in the
  formalized calculus.
* Nothing here says that Lean, or con-leche's fragment in general, is consistent.
-/

namespace KernelAcceptanceLink

open BoundedFragmentLink

/-- **What the bound costs on the closed constants of ✱9 with ✱9·31: nothing.** For every stored constant of this
subject with no level parameter, the bounded clause is upstream's unrestricted one (`ModelOfAll`), in `ZFSet.{3}` with the
bridge's `SetLib`. -/
theorem star9Full_closed_iff (M : Fragment.Name → List Nat → ZFSet.{3}) :
    ∀ c ci, Fragment.constantsOf
        (Star9Full.decls.flatMap fun d => ProvedCore.toDecls d .accepted) c ci →
      ci.lparams = [] →
      (@BoundedFragment.ModelOf ZFSet.{3} (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib
          (fun c vs => (c, vs) ∈ Star9Full.A) M c ci ↔
        @BoundedFragment.ModelOfAll ZFSet.{3} (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib
          M c ci) :=
  fun c ci hc hps =>
    @BoundedFragment.ModelOf_iff_of_closed ZFSet.{3}
      (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib (fun c vs => (c, vs) ∈ Star9Full.A)
      M c ci hps
      (star9Full_closed_admitted c ci hc hps)

/-- **A model of ✱9 with ✱9·31** (all 28 propositions, ✱9·31 under
the definitions as printed). Its fragment declarations have a model of their constants at every valuation in `Star9Full.A`, in `ZFSet.{3}`
with bounded-chain's instance `IndLibB 3 ZFSet.{3}`; and every inductive block's records agree with the generated
block that is stored (`BlockMatches`: the recursor only after the consumed annotations are removed from the generated one, `outParam` in three
blocks). No hypothesis. -/
theorem star9Full_model_proved :
    (∃ M : Fragment.Name → List Nat → ZFSet.{3}, @BoundedFragment.IsModel ZFSet.{3}
        (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib (fun c vs => (c, vs) ∈ Star9Full.A) M
        (Fragment.constantsOf (Star9Full.decls.flatMap fun d => ProvedCore.toDecls d .accepted))) ∧
      ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ Star9Full.decls →
        ∃ S, ProvedCore.specOfE types ctors recs = .ok S ∧ ProvedCore.BlockMatches types ctors recs S :=
  checked_model_bounded 3 ZFSet.{3} Star9Full.decls star9Full_checks star9Full_blocks Star9Full.A star9Full_census

/-- **The same model, with the closed constants unrestricted**: every stored constant with no level parameter
moreover satisfies upstream's unrestricted clause (`ModelOfAll`). -/
theorem star9Full_model_closed_proved :
    ∃ M : Fragment.Name → List Nat → ZFSet.{3},
      @BoundedFragment.IsModel ZFSet.{3} (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib
          (fun c vs => (c, vs) ∈ Star9Full.A) M
          (Fragment.constantsOf (Star9Full.decls.flatMap fun d => ProvedCore.toDecls d .accepted)) ∧
        ∀ c ci, Fragment.constantsOf
            (Star9Full.decls.flatMap fun d => ProvedCore.toDecls d .accepted) c ci →
          ci.lparams = [] →
          @BoundedFragment.ModelOfAll ZFSet.{3} (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib
            M c ci := by
  obtain ⟨⟨M, hM⟩, -⟩ := star9Full_model_proved
  exact ⟨M, hM, fun c ci hc hps => (star9Full_closed_iff M c ci hc hps).1 (hM c ci hc)⟩

set_option maxHeartbeats 0 in
/-- Every annotation a block of this subject consumes is stored as the identity before the block, by kernel evaluation. -/
theorem star9Full_annotationsIdentB : annotationsIdentB Fragment.Env.empty Star9Full.decls = true := by
  decide +kernel

/-- **This subject's consumed annotations are identities.** For every inductive block of it, each annotation name its recursor
comparison consumes (`ProvedCore.annConsumedRec`; `outParam` in three blocks, none in the others) is stored, in the environment of
the declarations before the block, as the identity on its type argument (`ProvedCore.annIdentB`). It says nothing about
definitional equality of the two recursor types. It is about the declarations as stored, and uses neither of the two acceptance
theorems. Its twin is the String-kept subject's, since ✱9 without ✱9·31 has no such block. -/
theorem star9Full_annotations_identity_proved :
    ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ Star9Full.decls →
      ∃ S before after, ProvedCore.specOfE types ctors recs = .ok S ∧
        Star9Full.decls = before ++ Checker.Translate.FDecl.induct types ctors recs :: after ∧
        ∀ n ∈ ProvedCore.annConsumedRec S,
          ProvedCore.annIdentB (Fragment.applyAll (before.flatMap fun d => ProvedCore.toDecls d .accepted)
            Fragment.Env.empty).find? n = true :=
  annotations_identity_of Star9Full.decls star9Full_annotationsIdentB

-- stated for every level oracle on purpose, as in BoundedFragmentLink/NoProofOfFalse.lean
set_option linter.concreteInstances false

/-- **✱9 with ✱9·31 proves no `∀ p : Prop, p`.** In the environment its declarations end in,
no closed term `t` that is `Below` 3 at a valuation `φ` (sorts below 3, constants only at valuations
`Star9Full.A` admits) is inferred a type `T` that the fragment's definitional equality relates to
`∀ p : Prop, p` (`Expr.pi (.sort .zero) (.bvar 0)`). It is about con-leche's judgments; it does not say that Lean
is consistent. -/
theorem star9Full_no_proof_of_false_proved [Fragment.LevelOracle]
    (φ : Fragment.Name → Nat) (t T : Fragment.Expr)
    (hb : BoundedFragment.Below (fun c vs => (c, vs) ∈ Star9Full.A) 3 φ t)
    (ht : Fragment.Infer (Fragment.applyAll
      (Star9Full.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] t T)
    (hd : Fragment.DefEq (Fragment.applyAll
      (Star9Full.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] T
      (.pi (.sort .zero) (.bvar 0))) :
    False :=
  checked_no_proof_of_false_bounded 3 ZFSet.{3} (by decide) Star9Full.decls star9Full_checks
    Star9Full.A star9Full_census φ t T hb ht hd

/-- **No closed term has the type `∀ p : Prop, p` itself** in the environment of ✱9 with ✱9·31, among the
terms `Below` 3 at the admitted valuations. -/
theorem star9Full_not_infer_forallProp_proved [Fragment.LevelOracle]
    (φ : Fragment.Name → Nat) (t : Fragment.Expr)
    (hb : BoundedFragment.Below (fun c vs => (c, vs) ∈ Star9Full.A) 3 φ t) :
    ¬ Fragment.Infer (Fragment.applyAll
      (Star9Full.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] t
      (.pi (.sort .zero) (.bvar 0)) :=
  fun ht => star9Full_no_proof_of_false_proved φ t _ hb ht .refl

/-- **No theorem of `∀ p : Prop, p` passes the fragment's theorem check after ✱9 with ✱9·31**
(`Fragment.ThmOk` in the environment its declarations end in), when its proof is `Below` 3 at the admitted
valuations. -/
theorem star9Full_no_theorem_of_false_proved [Fragment.LevelOracle]
    (c : Fragment.Name) (ci : Fragment.ConstInfo) (v : Fragment.Expr) (φ : Fragment.Name → Nat)
    (hok : Fragment.ThmOk (Fragment.applyAll
      (Star9Full.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) c ci v)
    (hty : ci.type = .pi (.sort .zero) (.bvar 0))
    (hb : BoundedFragment.Below (fun c vs => (c, vs) ∈ Star9Full.A) 3 φ v) :
    False := by
  obtain ⟨-, ⟨-, -, ⟨v', T, hk, hinf, hdef, -⟩, -⟩, -⟩ := hok
  have hv : v = v' := Fragment.ConstKind.defn.inj hk
  subst hv
  have hdef' : Fragment.DefEq (Fragment.applyAll
      (Star9Full.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] T
      ci.type := hdef
  rw [hty] at hdef'
  exact star9Full_no_proof_of_false_proved φ v T hb hinf hdef'

/-- **✱9 with ✱9·31 proves no `False`, its own declared constant.** In the environment its
declarations end in, no closed term `t` that is `Below` 3 at a valuation `φ` (sorts below 3, constants only at
valuations `Star9Full.A` admits) is inferred a type `T` that the fragment's definitional equality relates to the
constant `False` at no levels, the `False` this subject declares. It covers exactly the terms
`star9Full_no_proof_of_false_proved` covers; it says nothing of a term outside them, nor of any other empty type. -/
theorem star9Full_no_proof_of_False_constant_proved [Fragment.LevelOracle]
    (φ : Fragment.Name → Nat) (t T : Fragment.Expr)
    (hb : BoundedFragment.Below (fun c vs => (c, vs) ∈ Star9Full.A) 3 φ t)
    (ht : Fragment.Infer (Fragment.applyAll
      (Star9Full.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] t T)
    (hd : Fragment.DefEq (Fragment.applyAll
      (Star9Full.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] T
      (.const "False" [])) :
    False :=
  checked_no_proof_of_False_constant_bounded 3 ZFSet.{3} (by decide) Star9Full.decls star9Full_checks
    Star9Full.A star9Full_census star9Full_False_stored star9Full_False_admitted φ t T hb ht hd

end KernelAcceptanceLink
