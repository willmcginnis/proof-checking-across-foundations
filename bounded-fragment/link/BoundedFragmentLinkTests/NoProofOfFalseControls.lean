/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
Non-vacuity of the no-proof-of-False corollary's hypotheses (`BoundedFragmentLink/NoProofOfFalse.lean`)
in the first subject's own environment. Its companion control, the mock environment that does have a
proof (where the same statement is refuted), is MustFail/NoProofOfFalseMockProof.lean and its twin.
Built by this project's unpublished link harness.
-/
import BoundedFragmentLink.NoProofOfFalse

/-!
# The corollary's bound and typing hypotheses, `hb` and `ht`, are satisfiable together in the first subject's environment

`firstSubject_no_proof_of_false` assumes a closed term `t` with `Below … 3 φ t` and
`Fragment.Infer env [] t T` in the first subject's environment, and concludes that `T` is not
definitionally equal to `∀ p : Prop, p`. These two hypotheses are not contradictory on their own:
the identity on propositions, `fun (p : Prop) (h : p) => h` (`idProp`), is `Below` 3 at every valuation
and is inferred the type `∀ p : Prop, p → p` (`idPropTy`) in that environment (in every environment: it
names no constant). So the corollary's content is the last hypothesis, `hd`: the type inferred for such a
term is never `∀ p : Prop, p` up to definitional equality.

The witness names no constant, so it does not exercise `Below`'s constant clause at `FirstSubject.A`.
That every stored constant of the first subject is admitted at some valuation of its parameter count
(so the terms `Below` admits may use each of them) is `firstSubject_every_constant_admitted`
(`BoundedFragmentLink/EndToEnd.lean`), by kernel evaluation of the coverage check.
-/

namespace BoundedFragmentLinkTests.NoProofOfFalseControls

-- stated for every level oracle on purpose, as in BoundedFragmentLink/NoProofOfFalse.lean
set_option linter.concreteInstances false

/-- `fun (p : Prop) (h : p) => h`. -/
abbrev idProp : Fragment.Expr := .lam (.sort .zero) (.lam (.bvar 0) (.bvar 0))

/-- `∀ p : Prop, p → p`. -/
abbrev idPropTy : Fragment.Expr := .pi (.sort .zero) (.pi (.bvar 0) (.bvar 1))

/-- `idProp` is inferred the type `idPropTy` in every environment. -/
theorem infer_idProp [Fragment.LevelOracle] (env : Fragment.Env) :
    Fragment.Infer env [] idProp idPropTy :=
  Fragment.Infer.lam Fragment.Infer.sort Fragment.Red.refl
    (Fragment.Infer.lam (Fragment.Infer.bvar (A := .sort .zero) rfl) Fragment.Red.refl
      (Fragment.Infer.bvar (A := .bvar 0) rfl))

/-- `idProp` is `Below` every bound above 0, for every admissibility predicate and valuation. -/
theorem below_idProp (adm : Fragment.Name → List Nat → Prop) {N : Nat} (hN : 0 < N)
    (φ : Fragment.Name → Nat) : BoundedFragment.Below adm N φ idProp :=
  BoundedFragment.below_lam.2 ⟨BoundedFragment.below_sort.2 hN,
    BoundedFragment.below_lam.2 ⟨BoundedFragment.below_bvar.2 trivial, BoundedFragment.below_bvar.2 trivial⟩⟩

/-- **The hypotheses `hb` and `ht` of `firstSubject_no_proof_of_false` are satisfiable** in the first
subject's environment, at `FirstSubject.A` and the bound 3. -/
theorem firstSubject_hypotheses_satisfiable [Fragment.LevelOracle] :
    ∃ (φ : Fragment.Name → Nat) (t T : Fragment.Expr),
      BoundedFragment.Below (fun c vs => (c, vs) ∈ BoundedFragmentLink.FirstSubject.A) 3 φ t ∧
      Fragment.Infer (Fragment.applyAll
        (BoundedFragmentLink.FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] t T :=
  ⟨fun _ => 0, idProp, idPropTy, below_idProp _ (by decide) _, infer_idProp _⟩

end BoundedFragmentLinkTests.NoProofOfFalseControls
