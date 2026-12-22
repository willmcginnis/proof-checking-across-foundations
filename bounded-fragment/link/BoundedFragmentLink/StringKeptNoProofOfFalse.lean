/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
New in link 0.3.0: the first subject with String kept proves no
`∀ p : Prop, p`; the three statements of NoProofOfFalse.lean, for this subject.

-/
import BoundedFragmentLink.NoProofOfFalseRun
import BoundedFragmentLink.StringKeptCensus

/-!
# The first subject with String kept proves no `∀ p : Prop, p`

As `NoProofOfFalse.lean` for the first subject, with `StringKept.decls` and `StringKept.A`:

* `stringKept_no_proof_of_false`: given acceptance, `Fragment.Infer env [] t T` and
  `Fragment.DefEq env [] T (∀ p : Prop, p)` give `False`, for a closed `t` that is `Below` 3 at the
  admitted valuations, `env` the environment the subject's accepted declarations end in;
* `stringKept_not_infer_forallProp`: the special case `T = ∀ p : Prop, p`;
* `stringKept_no_theorem_of_false`: one more theorem declaration after the subject, whose statement is
  `∀ p : Prop, p` and whose proof is such a term, never passes the fragment's theorem check
  (`Fragment.ThmOk`);
* `stringKept_no_proof_of_False_constant` (0.4.2): the first statement for the constant `False` in place of
  `∀ p : Prop, p`. The first subject declares no `False`; this one does (its block is listed in
  `stringKept_blocks_annotations`), and a closed term of that type is not literally covered by the other
  three.

The proof is `run_no_proof_of_false_bounded` (`NoProofOfFalseRun.lean`) at `ZFSet.{3}` with the census
`stringKept_census`; the last statement follows from it through `False.rec` at level 0
(`NoProofOfFalseConstant.lean`), with that the environment stores `False` and `False.rec` and that
`StringKept.A` admits them proved by kernel evaluation (`stringKept_False_stored`,
`stringKept_False_admitted`). What it does not say: as for the first subject; in particular acceptance `h` and the
tie of `StringKept.decls` to the export are established outside Lean (`StringKeptEnd.lean`'s module
docstring), and the statements cover only terms `Below` 3 at the valuations `StringKept.A` admits.
-/

namespace BoundedFragmentLink

-- stated for every level oracle on purpose, as in NoProofOfFalse.lean
set_option linter.concreteInstances false

/-- **The first subject with String kept proves no `∀ p : Prop, p`.** If the proved core accepts every
declaration of `StringKept.decls`, then in the environment its declarations end in, no closed term `t`
that is `Below` 3 at a valuation `φ` (sorts below 3, constants only at valuations `StringKept.A` admits)
is inferred a type `T` that the fragment's definitional equality (`Fragment.DefEq`) relates to
`∀ p : Prop, p` (`Expr.pi (.sort .zero) (.bvar 0)`). -/
theorem stringKept_no_proof_of_false [Fragment.LevelOracle] (budget : Nat)
    (h : ∀ it ∈ (ProvedCore.run StringKept.decls budget).items, it.outcome = .accepted)
    (φ : Fragment.Name → Nat) (t T : Fragment.Expr)
    (hb : BoundedFragment.Below (fun c vs => (c, vs) ∈ StringKept.A) 3 φ t)
    (ht : Fragment.Infer (Fragment.applyAll
      (StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] t T)
    (hd : Fragment.DefEq (Fragment.applyAll
      (StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] T
      (.pi (.sort .zero) (.bvar 0))) :
    False :=
  run_no_proof_of_false_bounded 3 ZFSet.{3} (by decide) StringKept.decls budget h StringKept.A
    stringKept_census φ t T hb ht hd

/-- **No closed term has the type `∀ p : Prop, p` itself** in the String-kept subject's environment,
among the terms `Below` 3 at the admitted valuations (the special case `T = ∀ p : Prop, p` of
`stringKept_no_proof_of_false`). -/
theorem stringKept_not_infer_forallProp [Fragment.LevelOracle] (budget : Nat)
    (h : ∀ it ∈ (ProvedCore.run StringKept.decls budget).items, it.outcome = .accepted)
    (φ : Fragment.Name → Nat) (t : Fragment.Expr)
    (hb : BoundedFragment.Below (fun c vs => (c, vs) ∈ StringKept.A) 3 φ t) :
    ¬ Fragment.Infer (Fragment.applyAll
      (StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] t
      (.pi (.sort .zero) (.bvar 0)) :=
  fun ht => stringKept_no_proof_of_false budget h φ t _ hb ht .refl

/-- **No theorem of `∀ p : Prop, p` passes the fragment's theorem check after the String-kept subject.**
A theorem declaration `c` with stored information `ci` and proof `v`, checked in the environment the
subject's accepted declarations end in (`Fragment.ThmOk`), never passes when its statement `ci.type` is
`∀ p : Prop, p` and its proof is `Below` 3 at the admitted valuations. -/
theorem stringKept_no_theorem_of_false [Fragment.LevelOracle] (budget : Nat)
    (h : ∀ it ∈ (ProvedCore.run StringKept.decls budget).items, it.outcome = .accepted)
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
  exact stringKept_no_proof_of_false budget h φ v T hb hinf hdef'

/-- **The first subject with String kept proves no `False`, its own declared constant** (0.4.2). If the
proved core accepts every declaration of `StringKept.decls`, then in the environment its declarations end
in, no closed term `t` that is `Below` 3 at a valuation `φ` (sorts below 3, constants only at valuations
`StringKept.A` admits) is inferred a type `T` that the fragment's definitional equality (`Fragment.DefEq`)
relates to the constant `False` at no levels, the `False` this subject declares. It covers exactly the terms
`stringKept_no_proof_of_false` covers; it says nothing of a term outside them, nor of any other empty type. -/
theorem stringKept_no_proof_of_False_constant [Fragment.LevelOracle] (budget : Nat)
    (h : ∀ it ∈ (ProvedCore.run StringKept.decls budget).items, it.outcome = .accepted)
    (φ : Fragment.Name → Nat) (t T : Fragment.Expr)
    (hb : BoundedFragment.Below (fun c vs => (c, vs) ∈ StringKept.A) 3 φ t)
    (ht : Fragment.Infer (Fragment.applyAll
      (StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] t T)
    (hd : Fragment.DefEq (Fragment.applyAll
      (StringKept.decls.flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) [] T
      (.const "False" [])) :
    False :=
  run_no_proof_of_False_constant_bounded 3 ZFSet.{3} (by decide) StringKept.decls budget h StringKept.A
    stringKept_census stringKept_False_stored stringKept_False_admitted φ t T hb ht hd

end BoundedFragmentLink
