/- SPDX-License-Identifier: MIT OR Apache-2.0
Part of zf-stages 0.1.0, the package zf-stages/subject/ 0.1.0. Adapted from
bounded-fragment/link/BoundedFragmentLink/NoProofOfFalseModel.lean (0.2.0): the bound and the admitted valuations are
gone, `Below` is `Val`; new: `no_constant_forallProp`. -/
import ZfStages.Sound
import ZfStages.IsModel

/-!
# Where there is a model, nothing has the type `∀ p : Prop, p`

`∀ p : Prop, p` is, in the fragment's syntax, `Expr.pi (.sort .zero) (.bvar 0)`. It needs no declared constant, and it
is empty in every model: a member would send the empty proposition to a member of itself.

* `not_mem_interp_forallProp`: its interpretation has no member, in any structure with the stage interface;
* `no_constant_forallProp`: so no constant of a model (`IsModel`) has that type;
* `no_closed_proof_of_forallProp`: in an environment that has a model and whose stored terms have the shape, no closed
  term that may stand as a value (`Val`) is inferred a type that the fragment's definitional equality relates to it.

The last says nothing of a term that is not a `Val`: one that passes a `∀` with a varying body as an argument, or
abstracts to one.
-/

namespace ZfStagesSubject

open ZfStages ZfStages.SetLib

universe u

/-- The proposition `∀ p : Prop, p`. -/
abbrev forallProp : Fragment.Expr := .pi (.sort .zero) (.bvar 0)

variable {V : Type u} [ZfStages.SetLib V]

/-- **`∀ p : Prop, p` is empty** at every assignment, valuation and variable environment. -/
theorem not_mem_interp_forallProp (M : Fragment.Name → List Nat → V) (φ : Fragment.Name → Nat)
    (ρ : Nat → V) (x : V) : ¬ x ∈ˢ ZfStages.interp M φ ρ forallProp := by
  intro hx
  simp only [interp_pi, interp_sort, interp_bvar, Fragment.Level.eval_zero, Fragment.cons_zero] at hx
  have hF : (truthVal False : V) ∈ˢ (typeU 0 : V) := mem_typeU_zero.mpr (truthVal_mem_univ_zero False)
  have h := app_mem_piV (Bdd.id _) hx hF
  exact of_mem_truthVal (p := False) h

/-- **No constant of a model has the type `∀ p : Prop, p`.** -/
theorem no_constant_forallProp {M : Fragment.Name → List Nat → V}
    {C : Fragment.Name → Fragment.ConstInfo → Prop} (h : ZfStages.IsModel V M C) {c : Fragment.Name}
    {ci : Fragment.ConstInfo} (hc : C c ci) : ci.type ≠ forallProp := by
  intro hty
  have hm := (h c ci hc (ci.lparams.map fun _ => 0) (by simp)).1
  rw [hty] at hm
  exact not_mem_interp_forallProp _ _ _ _ hm

variable [Fragment.LevelOracle]

/-- **No closed proof of `∀ p : Prop, p` where there is a model.** -/
theorem no_closed_proof_of_forallProp {env : Fragment.Env} (m : ZfStages.EnvModel V env) (hE : EnvShape env)
    {t T : Fragment.Expr} (hv : Val t) (ht : Fragment.Infer env [] t T)
    (hd : Fragment.DefEq env [] T forallProp) : False := by
  let φ : Fragment.Name → Nat := fun _ => 0
  let ρ : Nat → V := fun _ => pt
  -- the term and its type are well-denoted, the type is a type, and the term is a member of it
  obtain ⟨-, hwT, hTy, hmem⟩ :=
    (infer_sound (m := m) (φ := φ) hE ht ctxTyp_nil (typ_of_val hv)).val hv ρ (Sat_nil m.M φ ρ)
  -- `∀ p : Prop, p` is well-denoted and a type (so not the point)
  have hwP : WellDenoted m.M φ ρ forallProp := by
    rw [WellDenoted_pi]
    refine ⟨WellDenoted_sort m.M φ ρ _, ?_, fun x _ => WellDenoted_bvar m.M φ (Fragment.cons x ρ) 0,
      fun x hx => ?_⟩
    · rw [interp_sort]; exact IsTy_typeU _
    · rw [interp_sort] at hx
      rw [interp_bvar, Fragment.cons_zero]
      exact IsTy_of_mem_typeU hx
  have hPne : interp m.M φ ρ forallProp ≠ pt := by
    rw [interp_pi]
    exact IsTy_piV.ne_pt
  -- the fragment's definitional equality: the two denotations are equal
  have heq := defeq_sound (m := m) (φ := φ) hE hd ctxTyp_nil (infer_typ hE ht ctxTyp_nil (typ_of_val hv))
    (typ_pi.2 ⟨typ_sort.2 trivial, typ_bvar.2 trivial⟩) ρ (Sat_nil m.M φ ρ) hwT hwP hTy.ne_pt hPne
  rw [heq] at hmem
  exact not_mem_interp_forallProp m.M φ ρ _ hmem

end ZfStagesSubject
