/-
SPDX-License-Identifier: Apache-2.0
Adapted from con-leche's whitepaper/Fragment/{InstallDef,InstallThm,Main,ModularModel}.lean, modified (github.com/leanprover/con-leche at 4d39834,
Apache License 2.0). Part of finite-tower 0.4.0.
-/
import FiniteTower.Model.Scope
import FiniteTower.Model.Sound
import FiniteTower.Model.Extend
import FiniteTower.Model.Holds

/-!
# One more accepted definition or theorem

From a model of the environment in which every stored constant holds (`Holds`), one of the environment with the new constant. The step for an inductive block
has the same form (`Model/StepInd.lean`).
-/

namespace FiniteTower
open Fragment
open TowerLib TowerIndLib

universe u

variable {V : Type u} [TowerIndLib V] [LevelOracle] {adm : Name → List Nat → Prop} {env : Env}

/-- **What one accepted declaration gives**: a model of the larger environment that agrees with the old one, in which every constant holds. -/
def Grows (m : EnvModel V adm env) (env' : Env) : Prop :=
  ∃ m' : EnvModel V adm env', (∀ n, (env.find? n).isSome → ∀ ls, m'.M n ls = m.M n ls) ∧ Holds adm env' m'.M

/-- A checked value extends the model whether stored as a definition or hidden as a theorem. -/
theorem step_value {c : Name} {ci : ConstInfo} (hs : Env.Scoped env) (m : EnvModel V adm env)
    (hh : Holds adm env m.M) (hok : DefOk (top (V := V)) adm env c ci)
    (k : ConstKind) (hk : k = .assumed ∨ k = ci.kind) :
    Grows m (env.add c { ci with kind := k }) := by
  obtain ⟨hfresh, hlp, ⟨s, u, hty, hr⟩, ⟨v, T, hkind, hv, hsub, hvps⟩, htps⟩ := hok
  rw [hkind] at hk
  have hsem (φ : Name → Nat) (ρ : Nat → V) :
      WellDenoted adm m.M φ ρ ci.type ∧ IsTy (interp m.M φ ρ ci.type) ∧
      WellDenoted adm m.M φ ρ v ∧ interp m.M φ ρ v ∈ˢ interp m.M φ ρ ci.type := by
    have hsat := Sat_nil adm m.M φ ρ
    obtain ⟨hw, hmem⟩ := Infer.mem_typeU_of (m := m) (infer_sound hty) (red_sound hr) hsat
    have hty' := IsTy_of_mem_typeU hmem
    obtain ⟨hwv, hwT, hT, hvT⟩ := closed_infer m φ hv ρ
    exact ⟨hw, hty', hwv, subty_sound (m := m) hsub ρ hsat hwT hw hT hty' _ hvT⟩
  obtain ⟨m', hag, -⟩ := extend (ci := { ci with kind := k }) hs m hfresh hlp hk
    ⟨hty.closedAt, hty.consts, htps⟩ ⟨hv.closedAt, hv.consts, hvps⟩ hsem
  refine ⟨m', hag, ?_⟩
  intro n info hf
  rw [Env.find?_add] at hf
  split at hf
  · subst n
    cases hf
    apply m'.modelOf (Env.find?_add_self _ _ _)
    intro _ _ _ _ _
    rcases hk with h | h <;> simp [h]
  · exact Holds.congr hs (fun d hd ls => (hag d hd ls).symm) hh n info hf

/-- An accepted definition. -/
theorem step_defn {c : Name} {ci : ConstInfo} (hs : Env.Scoped env) (m : EnvModel V adm env) (hh : Holds adm env m.M)
    (hok : DefOk (top (V := V)) adm env c ci) : Grows m (env.add c ci) := by
  exact step_value hs m hh hok ci.kind (.inr rfl)

/-- An accepted theorem: its statement is stored, and its proof is what the constant denotes. -/
theorem step_thm {c : Name} {ci : ConstInfo} {v : Expr} (hs : Env.Scoped env) (m : EnvModel V adm env) (hh : Holds adm env m.M)
    (hok : ThmOk (top (V := V)) adm env c ci v) : Grows m (env.add c ci) := by
  exact step_value hs m hh hok.2.1 ci.kind (.inl hok.1)

/-- Each entry of an accepted declaration is found under its name after installation. -/
theorem step_stored {N : Nat} {d : Decl} {n : Name} {ci : ConstInfo}
    (hok : DeclOk N adm env d) (hm : (n, ci) ∈ d.stores) :
    (d.apply env).find? n = some ci := by
  cases d with
  | defn c info | thm c info _ =>
    simp only [Decl.stores, Decl.apply, Env.add, Env.empty, List.mem_singleton] at hm
    cases hm
    exact Env.find?_add_self _ _ _
  | hole _ _ _ => exact False.elim hok
  | ind S =>
    obtain ⟨hpl, _, hnd, _⟩ := hok
    rw [List.nodup_cons, List.nodup_cons] at hnd
    obtain ⟨hname, hrec, hctors⟩ := hnd
    have hC : (S.envCtors Env.empty).consts =
        (S.ctors.map fun c => (c.name, S.ctorInfo c)).reverse ++ [(S.name, S.indInfo)] :=
      IndSpec.foldl_add_empty S S.ctors [(S.name, S.indInfo)]
    simp only [Decl.stores, Decl.apply, IndSpec.install, hpl, Env.add, hC, List.mem_cons,
      List.mem_append, List.mem_reverse, List.mem_map, List.not_mem_nil, or_false] at hm
    rw [Decl.apply, S.install_find? hpl]
    rcases hm with heq | ⟨c, hc, heq⟩ | heq <;> cases heq
    · rw [ite_eq_left rfl]
    · rw [ite_eq_right (fun h => hrec (by rw [← h]; exact List.mem_map_of_mem hc))]
      exact Env.find?_foldl_add_of_mem S.ctorInfo (S.envInd env) hctors hc
    · rw [ite_eq_right (fun h => hname (by rw [h]; exact List.mem_cons_self))]
      unfold IndSpec.envCtors
      rw [Env.find?_foldl_add_of_not_mem S.ctorInfo _ (fun c hc h =>
        hname (by rw [← h]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hc)))]
      exact Env.find?_add_self _ _ _

/-- **From the step to a list of declarations.** -/
theorem holds_of_steps {ds : List Decl}
    (hstep : ∀ (E : Env) (d : Decl), d ∈ ds → ∀ (m : EnvModel V adm E), Env.Scoped E → Holds adm E m.M → DeclOk (top (V := V)) adm E d →
      Grows m (d.apply E))
    (h : Checks (top (V := V)) adm Env.empty ds) : ∃ M : Name → List Nat → V, IsModel V adm M (constantsOf ds) := by
  have go {E : Env} {es : List Decl} (hc : Checks (top (V := V)) adm E es)
      (hsub : es ⊆ ds) (hs : Env.Scoped E) (m : EnvModel V adm E) (hh : Holds adm E m.M) :
      ∃ M : Name → List Nat → V, Holds adm E M ∧ IsModel V adm M (constantsOf es) := by
    induction hc with
    | nil =>
      refine ⟨m.M, hh, ?_⟩
      rintro n ci ⟨d, hd, _⟩
      cases hd
    | @cons E d es hd _ ih =>
      obtain ⟨m', -, hh'⟩ := hstep E d (hsub List.mem_cons_self) m hs hh hd
      obtain ⟨M, hM, htail⟩ := ih (fun _ he => hsub (List.mem_cons_of_mem _ he))
        (scoped_apply hs hd) m' hh'
      refine ⟨M, fun n ci hf => hM n ci (stored_apply hd hf), ?_⟩
      rintro n ci ⟨d', hd', hm⟩
      rcases List.mem_cons.mp hd' with rfl | hd'
      · exact hM n ci (step_stored hd hm)
      · exact htail n ci ⟨d', hd', hm⟩
  obtain ⟨M, -, hM⟩ := go h (List.Subset.refl _) Env.Scoped.empty
    (EnvModel.empty adm fun _ _ => pt) (Holds.empty _ _)
  exact ⟨M, hM⟩

end FiniteTower
