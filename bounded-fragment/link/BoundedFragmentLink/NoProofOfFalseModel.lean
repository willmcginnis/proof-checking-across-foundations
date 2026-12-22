/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
New (not a copy): the model half of the no-proof-of-False corollary. It imports only the core package
(no Mathlib); `BoundedFragmentLink/NoProofOfFalse.lean` applies it to the first subject.
Added in link 0.2.0.
-/
import BoundedFragment.Sound

/-!
# Where there is a model, no closed term has the type `∀ p : Prop, p`

The proposition `∀ p : Prop, p` is, in the fragment's syntax, `Expr.pi (.sort .zero) (.bvar 0)`: a `Π`
over `Sort 0` whose body is the bound variable itself. It needs no declared constant (the first subject
declares no `False`), and it is empty in every model: a member would send the empty proposition
`truthVal False` to a member of itself.

* `not_mem_interp_forallProp`: in every `V` with the bounded set library, at every valuation `φ` and
  variable environment `ρ`, the interpretation of `∀ p : Prop, p` has no member.
* `no_closed_proof_of_forallProp`: in an environment `env` that has a model over bounded valuations
  (`m : EnvModel V adm env`) and whose stored syntax is below the bound at every admitted use
  (`EnvBelow`), with the bound at least 1 (so that `Sort 0` is below it): no closed term `t` that is
  `Below` the bound at some valuation `φ` (its sorts below the bound, its constants at admitted
  valuations) is inferred a type `T` (`Fragment.Infer env [] t T`) that the fragment's
  definitional equality relates (`Fragment.DefEq env [] T _`) to `∀ p : Prop, p`. The proof is the bounded
  soundness (`infer_sound`, `defeq_sound`): `t`'s value would be a member of `T`'s, which equals the
  empty set.

The judgments `Infer` and `DefEq` are the unchanged upstream ones (`Fragment.*`), at whatever level
oracle is in scope. The statement says nothing about a term that is not `Below` the bound (a sort at or
above the bound, or a constant at a valuation `adm` does not admit), and nothing about an environment
with no model.
-/

namespace BoundedFragmentLink

open BoundedFragment BoundedFragment.SetLib

universe u

section

variable {V : Type u} [BoundedFragment.SetLib V]

/-- **`∀ p : Prop, p` is empty in every model**: in every `V` with the bounded set library, at every
valuation and variable environment, the interpretation of `Expr.pi (.sort .zero) (.bvar 0)` has no
member (applied to the empty proposition `truthVal False`, a member would give a member of it). -/
theorem not_mem_interp_forallProp (M : Fragment.Name → List Nat → V) (φ : Fragment.Name → Nat)
    (ρ : Nat → V) (x : V) :
    ¬ x ∈ˢ BoundedFragment.interp M φ ρ (.pi (.sort .zero) (.bvar 0)) := by
  intro hx
  simp only [interp_pi, interp_sort, interp_bvar, Fragment.Level.eval_zero, Fragment.cons_zero] at hx
  have hF : (truthVal False : V) ∈ˢ (typeU 0 : V) := mem_typeU_zero.mpr (truthVal_mem_univ_zero False)
  have h := app_mem_piV hx hF
  exact of_mem_truthVal (p := False) h

variable [Fragment.LevelOracle]

/-- **No closed proof of `∀ p : Prop, p` where there is a model** (over bounded valuations). In an
environment with a model `m` over the valuations `adm` admits, whose stored syntax is below the bound at
every admitted use (`hE`), with the bound at least 1 (`hpos`): no closed term `t`, `Below` the bound at
a valuation `φ`, is inferred a type `T` that the fragment's definitional equality (`Fragment.DefEq`)
relates to `∀ p : Prop, p`. -/
theorem no_closed_proof_of_forallProp {adm : Fragment.Name → List Nat → Prop} {env : Fragment.Env}
    (m : BoundedFragment.EnvModel V adm env)
    (hE : BoundedFragment.EnvBelow adm (BoundedFragment.SetLib.bound (V := V)) env)
    (hpos : 0 < BoundedFragment.SetLib.bound (V := V)) (φ : Fragment.Name → Nat)
    {t T : Fragment.Expr} (ht : Fragment.Infer env [] t T)
    (hb : BoundedFragment.Below adm (BoundedFragment.SetLib.bound (V := V)) φ t)
    (hd : Fragment.DefEq env [] T (.pi (.sort .zero) (.bvar 0))) : False := by
  let ρ : Nat → V := fun _ => pt
  -- the term and its type are well-denoted, the type is a type, and the term is a member of it
  obtain ⟨-, hwT, hTy, hmem⟩ :=
    infer_sound (m := m) (φ := φ) hE ht ctxBelow_nil hb ρ (Sat_nil m.M φ ρ)
  -- both sides of the comparison are in the inferred-type class
  have hTb : BelowTy adm (BoundedFragment.SetLib.bound (V := V)) φ T :=
    infer_belowTy hE ht ctxBelow_nil hb
  have hPb : BelowTy adm (BoundedFragment.SetLib.bound (V := V)) φ (.pi (.sort .zero) (.bvar 0)) :=
    belowTy_pi.2 ⟨below_sort.2 (by rw [Fragment.Level.eval_zero]; exact hpos), below_bvar.2 trivial⟩
  -- `∀ p : Prop, p` is well-denoted and a type (so not the point)
  have hwP : WellDenoted m.M φ ρ (.pi (.sort .zero) (.bvar 0)) := by
    rw [WellDenoted_pi]
    refine ⟨WellDenoted_sort m.M φ ρ _, ?_, fun x _ => WellDenoted_bvar m.M φ (Fragment.cons x ρ) 0,
      fun x hx => ?_⟩
    · rw [interp_sort, Fragment.Level.eval_zero]
      exact IsTy_typeU 0 (Nat.zero_le _)
    · rw [interp_sort, Fragment.Level.eval_zero] at hx
      rw [interp_bvar, Fragment.cons_zero]
      exact IsTy_of_mem_typeU hx
  have hPne : interp m.M φ ρ (.pi (.sort .zero) (.bvar 0)) ≠ pt := by
    rw [interp_pi]
    exact IsTy_piV.ne_pt
  -- the fragment's definitional equality (`Fragment.DefEq`): the two denotations are equal
  have heq := defeq_sound (m := m) (φ := φ) hE hd ctxBelow_nil hTb hPb ρ (Sat_nil m.M φ ρ) hwT hwP
    hTy.ne_pt hPne
  rw [heq] at hmem
  exact not_mem_interp_forallProp m.M φ ρ _ hmem

end

end BoundedFragmentLink
