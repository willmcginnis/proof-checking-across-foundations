/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
New in link 0.3.0. Non-vacuity of the String-kept no-proof-of-False
corollary's hypotheses (`BoundedFragmentLink/StringKeptNoProofOfFalse.lean`) in that subject's own
environment, with the first subject's witness (`NoProofOfFalseControls.lean`'s `idProp`, restated here
so this file imports only the library: the link's import boundaries do not list the test library).
-/
import BoundedFragmentLink.StringKeptNoProofOfFalse

/-!
# The corollary's bound and typing hypotheses, `hb` and `ht`, are satisfiable together in the String-kept subject's environment

`stringKept_no_proof_of_false` assumes a closed term `t` with `Below … 3 φ t` and
`Fragment.Infer env [] t T` in the String-kept subject's environment. The identity on propositions,
`fun (p : Prop) (h : p) => h` (`idProp`), is `Below` 3 at every valuation and is inferred the type
`∀ p : Prop, p → p` there (in every environment: it names no constant), so the corollary's content is its
last hypothesis, `hd`. The same two hypotheses are `stringKept_no_proof_of_False_constant`'s, so this witness serves it
too; `stringKept_False_witness` (0.4.2) is a second one, the constant `False` itself. That every stored constant is
admitted at some valuation
is `stringKept_every_constant_admitted` (`BoundedFragmentLink/StringKeptCensus.lean`).
-/

namespace BoundedFragmentLinkTests.StringKeptNoProofOfFalseControls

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

/-- **The hypotheses `hb` and `ht` of `stringKept_no_proof_of_false` are satisfiable** in the String-kept
subject's environment, at `StringKept.A` and the bound 3. -/
theorem stringKept_hypotheses_satisfiable [Fragment.LevelOracle] :
    ∃ (φ : Fragment.Name → Nat) (t T : Fragment.Expr),
      BoundedFragment.Below (fun c vs => (c, vs) ∈ BoundedFragmentLink.StringKept.A) 3 φ t ∧
      Fragment.Infer (Fragment.applyAll
        (BoundedFragmentLink.StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted)
        Fragment.Env.empty) [] t T :=
  ⟨fun _ => 0, idProp, idPropTy, below_idProp _ (by decide) _, infer_idProp _⟩

/-- **The same hypotheses with a witness that names a constant** (0.4.2): the subject's own `False` is
`Below` 3 at every valuation (`StringKept.A` admits it at `[]`) and is inferred the type `Prop`, so the constant
that `stringKept_no_proof_of_False_constant` speaks of is a proposition of this environment. -/
theorem stringKept_False_witness [Fragment.LevelOracle] (φ : Fragment.Name → Nat) :
    BoundedFragment.Below (fun c vs => (c, vs) ∈ BoundedFragmentLink.StringKept.A) 3 φ (.const "False" []) ∧
      Fragment.Infer (Fragment.applyAll
        (BoundedFragmentLink.StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted)
        Fragment.Env.empty) [] (.const "False" []) (.sort .zero) :=
  ⟨BoundedFragmentLink.stringKept_False_admitted.1,
    BoundedFragmentLink.infer_False_constant BoundedFragmentLink.stringKept_False_stored []⟩

end BoundedFragmentLinkTests.StringKeptNoProofOfFalseControls
