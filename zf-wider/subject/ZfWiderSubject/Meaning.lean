/-
SPDX-License-Identifier: Apache-2.0
Part of zf-wider 0.4.0, the package zf-wider/subject/ 0.1.0. The proofs follow zf-stages/subject/ZfStagesSubject/{TypesHaveValues,NoProofOfFalseModel}.lean,
whose definitions are used unchanged.
-/
import ZfWider.Main
import ZfStagesSubject.TypesHaveValues
import ZfStagesSubject.NoProofOfFalseModel

/-!
# What the main theorem says of any checked list of the wider condition

As zf-stages/subject/ says it for its condition, and in its words (`TypesHaveValues`, `BodiesHaveValues`, `forallProp`):

* `model_exists_types`: one model in which every declared type has a value with the constant in it, and every definition's value and every theorem's proof has a
  value in its type;
* `no_constant_false`, `no_proof_of_false`: no constant has the type `∀ p : Prop, p`, and no closed term that may stand as a value, by zf-stages' condition or by
  the wider one for the lists the file ends with, has a type that con-leche's rules make equal to it.
-/

namespace ZfWiderSubject

open ZfStages ZfStages.SetLib ZfStages.IndLib ZfStagesSubject

universe u

variable [Fragment.LevelOracle]

omit [Fragment.LevelOracle] in
/-- A model of an environment keeps the law for shorter lists at a smaller environment. -/
theorem oneLaw_restrict {V : Type u} [IndLib V] {H H' : Wider.Heads} (hle : H.Le H') {E E' : Fragment.Env} {m : EnvModel V E'}
    (h : ∀ n ci, E.find? n = some ci → E'.find? n = some ci) (hO : Wider.OneLaw H' m) : Wider.OneLaw H (envModelRestrict m h) :=
  fun c ci n w hf h1 hp hc => hO c ci n w (h _ _ hf) (hle.2 _ _ h1) hp hc

/-- A checked body is well-denoted and denotes a member of its declared type, in every model of the environment it was checked in that keeps the law. -/
theorem body_has_value {V : Type u} [IndLib V] {H : Wider.Heads} {P : Fragment.Env} (m : EnvModel V P) (hE : Wider.EnvShape H P) (hO : Wider.OneLaw H m)
    {c : Fragment.Name} {ci : Fragment.ConstInfo} {v : Fragment.Expr} (hk : ci.kind = .defn v)
    (hT : Wider.Typ H ci.type) (hv : Wider.Val H v) (hok : Fragment.DefOk P c ci) (φ : Fragment.Name → Nat) :
    WellDenoted m.M φ base v ∧ interp m.M φ base v ∈ˢ interp m.M φ base ci.type := by
  obtain ⟨-, ⟨s, l, hTs, hsl⟩, ⟨v', T, hk', hvT, hd, -⟩, -⟩ := hok
  rw [hk] at hk'
  cases hk'
  have hvs := (Wider.infer_sound (m := m) (φ := φ) hE hO hvT Wider.ctxTyp_nil (Wider.typ_of_val hv)).val hv base (Sat_nil _ _ _)
  have hTy := Wider.type_sound m φ hE hO Wider.ctxTyp_nil hT hTs hsl
  have heq := Wider.defeq_sound (m := m) (φ := φ) hE hO hd Wider.ctxTyp_nil
    (Wider.infer_typ hE hvT Wider.ctxTyp_nil (Wider.typ_of_val hv)) hT base (Sat_nil _ _ _)
    hvs.2.1 (hTy.wd base (Sat_nil _ _ _)) hvs.2.2.1.ne_pt (hTy.ty base (Sat_nil _ _ _)).ne_pt
  have hmem := hvs.2.2.2
  rw [heq] at hmem
  exact ⟨hvs.1, hmem⟩

/-- No closed term that may stand as a value (`Val H`) proves `∀ p : Prop, p` in an environment of the shape that has a model with the law of the list `one`. -/
theorem no_closed_proof_of_forallProp {V : Type u} [IndLib V] {H : Wider.Heads} {env : Fragment.Env} (m : EnvModel V env) (hE : Wider.EnvShape H env)
    (hO : Wider.OneLaw H m) {t T : Fragment.Expr} (hv : Wider.Val H t) (ht : Fragment.Infer env [] t T)
    (hd : Fragment.DefEq env [] T forallProp) : False := by
  let φ : Fragment.Name → Nat := fun _ => 0
  let ρ : Nat → V := fun _ => pt
  obtain ⟨-, hwT, hTy, hmem⟩ :=
    (Wider.infer_sound (m := m) (φ := φ) hE hO ht Wider.ctxTyp_nil (Wider.typ_of_val hv)).val hv ρ (Sat_nil m.M φ ρ)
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
  have heq := Wider.defeq_sound (m := m) (φ := φ) hE hO hd Wider.ctxTyp_nil (Wider.infer_typ hE ht Wider.ctxTyp_nil (Wider.typ_of_val hv))
    (Wider.typ_pi.2 ⟨Wider.typ_sort.2 trivial, Wider.typ_bvar.2 trivial⟩) ρ (Sat_nil m.M φ ρ) hwT hwP hTy.ne_pt hPne
  rw [heq] at hmem
  exact not_mem_interp_forallProp m.M φ ρ _ hmem

variable {H H' : Wider.Heads} {ds : List Fragment.Decl}

/-- **The main theorem, with all it gives**: one model, at every list of level values; every declared type, every definition's value and every theorem's proof
has a value there. No list is trusted, and nothing is asked of the model: the law of the list `one` is
proved along the way. -/
theorem model_exists_types (V : Type u) [IndLib V] (h : Fragment.Checks Fragment.Env.empty ds) (hshape : Wider.DeclsShape H ds H') :
    ∃ M : Fragment.Name → List Nat → V, IsModel V M (Fragment.constantsOf ds) ∧ TypesHaveValues V M (Fragment.constantsOf ds) ∧ BodiesHaveValues V M ds := by
  obtain ⟨m, -, ⟨-, hh⟩, -, -, hO, hin⟩ := Wider.Checks.blockModel (V := V) h H H' Fragment.Env.Scoped.empty Wider.envShape_empty hshape
    (BlockModel.empty (V := V) fun _ _ => pt) (fun _ _ _ _ hf => by simp at hf) (fun _ _ hf => by simp at hf) (Holds.empty _)
  refine ⟨m.M, fun c ci ⟨d, hd, hm⟩ => hh c ci (h.find?_of_stores hd hm),
    fun c ci ⟨d, hd, hm⟩ => typesHaveValues_of_envModel m.toEnvModel (h.find?_of_stores hd hm), fun c ci v hd vals _ => ?_⟩
  rcases hd with hd | ⟨hd, hk⟩
  · obtain ⟨H₀, P, hle, hP, hs, hok, hfind⟩ := hin _ hd
    have hs' : (Wider.CIShape H₀ ci ∧ Wider.NewConst H₀ c ci) ∧ Wider.Val H₀ v := hs
    have hok' : Fragment.ThmOk P c ci v := hok
    exact body_has_value (ci := { ci with kind := .defn v }) (envModelRestrict m.toEnvModel hfind) hP (oneLaw_restrict hle hfind hO) rfl hs'.1.1.1 hs'.2
      hok'.2.1 (Fragment.valOf ci.lparams vals)
  · obtain ⟨H₀, P, hle, hP, hs, hok, hfind⟩ := hin _ hd
    have hs' : Wider.CIShape H₀ ci ∧ Wider.NewConst H₀ c ci := hs
    have hv : Wider.Val H₀ v := by
      have h' := hs'.1.2
      rw [hk] at h'
      exact h'
    exact body_has_value (envModelRestrict m.toEnvModel hfind) hP (oneLaw_restrict hle hfind hO) hk hs'.1.1 hv hok (Fragment.valOf ci.lparams vals)

/-- **No constant of the list has the type `∀ p : Prop, p`.** -/
theorem no_constant_false (V : Type u) [IndLib V] (h : Fragment.Checks Fragment.Env.empty ds) (hshape : Wider.DeclsShape H ds H') :
    ∀ c ci, Fragment.constantsOf ds c ci → ci.type ≠ .pi (.sort .zero) (.bvar 0) := by
  intro c ci hc
  obtain ⟨M, hM, -⟩ := model_exists_types V h hshape
  exact no_constant_forallProp hM hc

/-- **No closed term that may stand as a value, by the lists the file ends with, has a type that con-leche's rules make equal to `∀ p : Prop, p`.** A term that
meets zf-stages' condition is one (`Wider.val_of_old`). -/
theorem no_proof_of_false (V : Type u) [IndLib V] (h : Fragment.Checks Fragment.Env.empty ds) (hshape : Wider.DeclsShape H ds H')
    (t T : Fragment.Expr) (hv : Wider.Val H' t) (ht : Fragment.Infer (Fragment.applyAll ds Fragment.Env.empty) [] t T)
    (hd : Fragment.DefEq (Fragment.applyAll ds Fragment.Env.empty) [] T (.pi (.sort .zero) (.bvar 0))) : False := by
  obtain ⟨m, -, -, -, hE, hO, -⟩ := Wider.Checks.blockModel (V := V) h H H' Fragment.Env.Scoped.empty Wider.envShape_empty hshape
    (BlockModel.empty (V := V) fun _ _ => pt) (fun _ _ _ _ hf => by simp at hf) (fun _ _ hf => by simp at hf) (Holds.empty _)
  exact no_closed_proof_of_forallProp m.toEnvModel hE hO hv ht hd

end ZfWiderSubject
