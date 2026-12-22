/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptanceLink.StringKeptAccepted
import KernelAcceptanceLink.Annotations
import KernelAcceptanceLink.General
import BoundedFragmentLink.StringKeptEnd
import BoundedFragmentLink.StringKeptNoProofOfFalse

/-!
# The headline theorems for the first subject with String kept, with no acceptance hypothesis

As `FirstSubject.lean`: each theorem is its namesake in `bounded-fragment/link/` (the name without
`_proved`) with `(budget)` and `(h)` removed and nothing else changed
(`KernelAcceptanceLinkTests/SameStatementStringKept.lean`). In place of `h` the proofs use `stringKept_checks` and
`stringKept_blocks` (`StringKeptAccepted.lean`), theorems Lean's kernel checked, and for
`stringKept_annotations_identity_proved` one evaluation by the kernel (`Annotations.lean`).

All seven theorems of that package about this subject that have `h` are here: `stringKept_model`,
`stringKept_annotations_identity`, `stringKept_model_closed`, `stringKept_no_proof_of_false`,
`stringKept_not_infer_forallProp`, `stringKept_no_theorem_of_false`, `stringKept_no_proof_of_False_constant`.

**What this does not say.**

* **Nothing about 23 of the 218 theorems on this project's list for ✱1 to ✱5.** The subject is the other 195, with
  everything they use. Left out are the ones whose proofs reach the formalization's hypothesis rule: 22 numbered
  propositions of ✱4 and ✱5 and the schema `PM.Pf.orE_schema`.
* Not that the proved core's `run` accepts this subject: what is proved is that its declarations pass con-leche's
  judgments and that its blocks' records agree with the generated blocks that are stored.
* **Six blocks agree only after an annotation is removed.** For `HPow`, `HAdd`, `HMod`, `HSub`, `HMul` and `HDiv`,
  `BlockMatches` compares the recursor's type and rules after the `outParam` annotations Lean's kernel consumes are
  removed from the generated ones (`BoundedFragmentLink.stringKept_blocks_annotations`); the other 35 blocks have
  none. That `outParam` is stored as the identity is `stringKept_annotations_identity_proved`. That the file's own
  recursor type is therefore definitionally equal to the stored one is not proved here.
* **Projections are rewritten by the reader**, outside the kernel (46 in this subject, all in the values of
  definitions): that each term put in place of a projection means that projection is not proved.
* **The Nat literals are read, not proved equal to the file's.** The terms in `StringKept.decls` are `Nat.succ`
  chains for literals up to 256 and `Nat.add (Nat.mul 257 q) r` for the 7 above. That such a term denotes the
  literal is proved on the assumption that `Nat.add` and `Nat.mul` are addition and multiplication
  (`ProvedCore.natDenote_natLitTerm`); that the file's constants of those names are these operations is a reading
  obligation, stated and not proved (their types are checked, not what they compute).
* That `StringKept.decls` is the reading of the export file stays a check outside Lean (sha256, byte-identical
  regeneration, round trip); so does that the file is a slice of the formalization's compiled Lean code, and the cut.
* The theorems rest on Lean's kernel, which now checked the derivations too (large proof terms), and on `propext`,
  `Classical.choice`, `Quot.sound`.
* As in the theorems of `bounded-fragment/link/`: the model is in Mathlib's `ZFSet.{3}` and speaks of each constant only at the
  valuations `StringKept.A` admits (sorts below 3); the 165 constants with level parameters are covered at 244
  listed pairs of a constant and its level values, and at any other values nothing is said about them. It is a model, not a derivation in the formalized
  calculus.
* Nothing here says that Lean, or con-leche's fragment in general, is consistent.
-/

namespace KernelAcceptanceLink

open BoundedFragmentLink

/-- **A model of the first subject with String kept.** Its fragment declarations have a model of their constants
at every valuation in `StringKept.A`, in `ZFSet.{3}` with bounded-chain's instance `IndLibB 3 ZFSet.{3}`; and
every inductive block's records agree with the generated block that is stored, the recursor's type and rules only
after the consumed annotations are removed from the generated ones (six blocks have one). The model is a model of
the generated blocks. No hypothesis. (`stringKept_model` without `h`.) -/
theorem stringKept_model_proved :
    (∃ M : Fragment.Name → List Nat → ZFSet.{3}, @BoundedFragment.IsModel ZFSet.{3}
        (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib (fun c vs => (c, vs) ∈ StringKept.A) M
        (Fragment.constantsOf (StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted))) ∧
      ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ StringKept.decls →
        ∃ S, ProvedCore.specOfE types ctors recs = .ok S ∧ ProvedCore.BlockMatches types ctors recs S :=
  checked_model_bounded 3 ZFSet.{3} StringKept.decls stringKept_checks stringKept_blocks
    StringKept.A stringKept_census

set_option maxHeartbeats 0 in
/-- Every annotation a block of the String-kept subject consumes is stored as the identity before the block, by
kernel evaluation. -/
theorem stringKept_annotationsIdentB : annotationsIdentB Fragment.Env.empty StringKept.decls = true := by
  decide +kernel

/-- **The String-kept subject's consumed annotations are identities.** For every inductive block of it, each
annotation name its recursor comparison consumes (`ProvedCore.annConsumedRec`; `outParam` in six blocks, none in
the others) is stored, in the environment of the declarations before the block, as the identity on its type
argument (`ProvedCore.annIdentB`). It says nothing about definitional equality of the two recursor types. No
hypothesis; it is about the declarations as stored, and uses neither of the two facts `stringKept_checks` and `stringKept_blocks`.
(`stringKept_annotations_identity` without `h`.) -/
theorem stringKept_annotations_identity_proved :
    ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ StringKept.decls →
      ∃ S before after, ProvedCore.specOfE types ctors recs = .ok S ∧
        StringKept.decls = before ++ Checker.Translate.FDecl.induct types ctors recs :: after ∧
        ∀ n ∈ ProvedCore.annConsumedRec S,
          ProvedCore.annIdentB (Fragment.applyAll (before.flatMap fun d => ProvedCore.toDecls d .accepted)
            Fragment.Env.empty).find? n = true :=
  annotations_identity_of StringKept.decls stringKept_annotationsIdentB

/-- **The same model, with the closed constants unrestricted**: every stored constant with no level parameter
moreover satisfies upstream's unrestricted clause (`ModelOfAll`). (`stringKept_model_closed` without `h`.) -/
theorem stringKept_model_closed_proved :
    ∃ M : Fragment.Name → List Nat → ZFSet.{3},
      @BoundedFragment.IsModel ZFSet.{3} (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib
          (fun c vs => (c, vs) ∈ StringKept.A) M
          (Fragment.constantsOf (StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted)) ∧
        ∀ c ci, Fragment.constantsOf
            (StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted) c ci →
          ci.lparams = [] →
          @BoundedFragment.ModelOfAll ZFSet.{3} (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib
            M c ci := by
  obtain ⟨⟨M, hM⟩, -⟩ := stringKept_model_proved
  exact ⟨M, hM, fun c ci hc hps => (stringKept_closed_iff M c ci hc hps).1 (hM c ci hc)⟩

-- stated for every level oracle on purpose, as in BoundedFragmentLink/NoProofOfFalse.lean
set_option linter.concreteInstances false

/-- **The first subject with String kept proves no `∀ p : Prop, p`.** In the environment its declarations end in,
no closed term `t` that is `Below` 3 at a valuation `φ` (sorts below 3, constants only at valuations
`StringKept.A` admits) is inferred a type `T` that the fragment's definitional equality relates to
`∀ p : Prop, p` (`Expr.pi (.sort .zero) (.bvar 0)`). It is about con-leche's judgments; it does not say that Lean
is consistent. (`stringKept_no_proof_of_false` without `h`.) -/
theorem stringKept_no_proof_of_false_proved [Fragment.LevelOracle]
    (φ : Fragment.Name → Nat) (t T : Fragment.Expr)
    (hb : BoundedFragment.Below (fun c vs => (c, vs) ∈ StringKept.A) 3 φ t)
    (ht : Fragment.Infer (Fragment.applyAll
      (StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] t T)
    (hd : Fragment.DefEq (Fragment.applyAll
      (StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] T
      (.pi (.sort .zero) (.bvar 0))) :
    False :=
  checked_no_proof_of_false_bounded 3 ZFSet.{3} (by decide) StringKept.decls stringKept_checks
    StringKept.A stringKept_census φ t T hb ht hd

/-- **No closed term has the type `∀ p : Prop, p` itself** in the String-kept subject's environment, among the
terms `Below` 3 at the admitted valuations. (`stringKept_not_infer_forallProp` without `h`.) -/
theorem stringKept_not_infer_forallProp_proved [Fragment.LevelOracle]
    (φ : Fragment.Name → Nat) (t : Fragment.Expr)
    (hb : BoundedFragment.Below (fun c vs => (c, vs) ∈ StringKept.A) 3 φ t) :
    ¬ Fragment.Infer (Fragment.applyAll
      (StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] t
      (.pi (.sort .zero) (.bvar 0)) :=
  fun ht => stringKept_no_proof_of_false_proved φ t _ hb ht .refl

/-- **No theorem of `∀ p : Prop, p` passes the fragment's theorem check after the String-kept subject**
(`Fragment.ThmOk` in the environment its declarations end in), when its proof is `Below` 3 at the admitted
valuations. (`stringKept_no_theorem_of_false` without `h`.) -/
theorem stringKept_no_theorem_of_false_proved [Fragment.LevelOracle]
    (c : Fragment.Name) (ci : Fragment.ConstInfo) (v : Fragment.Expr) (φ : Fragment.Name → Nat)
    (hok : Fragment.ThmOk (Fragment.applyAll
      (StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) c ci v)
    (hty : ci.type = .pi (.sort .zero) (.bvar 0))
    (hb : BoundedFragment.Below (fun c vs => (c, vs) ∈ StringKept.A) 3 φ v) :
    False := by
  obtain ⟨-, ⟨-, -, ⟨v', T, hk, hinf, hdef, -⟩, -⟩, -⟩ := hok
  have hv : v = v' := Fragment.ConstKind.defn.inj hk
  subst hv
  have hdef' : Fragment.DefEq (Fragment.applyAll
      (StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] T
      ci.type := hdef
  rw [hty] at hdef'
  exact stringKept_no_proof_of_false_proved φ v T hb hinf hdef'

/-- **The first subject with String kept proves no `False`, its own declared constant.** In the environment its
declarations end in, no closed term `t` that is `Below` 3 at a valuation `φ` (sorts below 3, constants only at
valuations `StringKept.A` admits) is inferred a type `T` that the fragment's definitional equality relates to the
constant `False` at no levels, the `False` this subject declares. It covers exactly the terms
`stringKept_no_proof_of_false_proved` covers; it says nothing of a term outside them, nor of any other empty type.
(`stringKept_no_proof_of_False_constant` without `h`.) -/
theorem stringKept_no_proof_of_False_constant_proved [Fragment.LevelOracle]
    (φ : Fragment.Name → Nat) (t T : Fragment.Expr)
    (hb : BoundedFragment.Below (fun c vs => (c, vs) ∈ StringKept.A) 3 φ t)
    (ht : Fragment.Infer (Fragment.applyAll
      (StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] t T)
    (hd : Fragment.DefEq (Fragment.applyAll
      (StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] T
      (.const "False" [])) :
    False :=
  checked_no_proof_of_False_constant_bounded 3 ZFSet.{3} (by decide) StringKept.decls stringKept_checks
    StringKept.A stringKept_census stringKept_False_stored stringKept_False_admitted φ t T hb ht hd

end KernelAcceptanceLink
