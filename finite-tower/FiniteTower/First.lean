/-
SPDX-License-Identifier: Apache-2.0
Part of finite-tower 0.4.0. The statements follow con-leche's whitepaper/Fragment/{Sound,Main}.lean (github.com/leanprover/con-leche at 4d39834,
Apache License 2.0), changed.
-/
import FiniteTower.Model.Step
import FiniteTower.Tower.Instance

/-!
# The first cut: files of definitions and theorems

The theorems of `Main.lean` for files without inductive types, which need nothing of `TowerIndLib` beyond `TowerLib`. It is a cut that
stands by itself: con-leche's rules with heights, all of them but ι in use, are sound in a finite tower of types over the natural numbers.
-/

namespace FiniteTower
open Fragment
open TowerLib

universe u

/-- In an environment without recursors, every reduction, inference and inclusion
has its semantic meaning. The five recursor rules all contradict the lookup invariant. -/
theorem first_sound {V : Type u} [TowerLib V] [LevelOracle] {adm : Name → List Nat → Prop}
    {E : Env} (m : EnvModel V adm E) (φ : Name → Nat)
    (hn : ∀ c ci, E.find? c = some ci → ∀ p q r s rules, ci.kind ≠ .recursor p q r s rules) :
    (∀ {Γ a b}, Red (top (V := V)) adm E Γ a b → RedSem m φ Γ a b) ∧
    (∀ {Γ a b}, Infer (top (V := V)) adm E Γ a b → InferSem m φ Γ a b) ∧
    (∀ {Γ a b}, SubTy (top (V := V)) adm E Γ a b → SubTySem m φ Γ a b) := by
  let N := top (V := V)
  let R := fun Γ a b (_ : Red N adm E Γ a b) => RedSem m φ Γ a b
  let D := fun Γ a b (_ : DefEq N adm E Γ a b) => DefEqSem m φ Γ a b
  let L := fun Γ a b (_ : DefEqLams N adm E Γ a b) => LamsSem m φ Γ a b
  let I := fun Γ T a b (_ : DefEqIn N adm E Γ T a b) => DefEqInSem m φ Γ T a b
  let T := fun Γ a b (_ : Infer N adm E Γ a b) => InferSem m φ Γ a b
  let S := fun Γ a b (_ : SubTy N adm E Γ a b) => SubTySem m φ Γ a b
  refine ⟨?_, ?_, ?_⟩
  all_goals
    first
    | apply @Red.rec _ N adm E R D L I T S
    | apply @Infer.rec _ N adm E R D L I T S
    | apply @SubTy.rec _ N adm E R D L I T S
    · exact fun {_ _} => Red.refl_sound
    · exact fun _ _ h₁ h₂ => Red.trans_sound h₁ h₂
    · exact fun _ h => Red.appFn_sound h
    · exact fun {_ _ _ _} => Red.beta_sound
    · exact fun {_ _ _ _} => Red.zeta_sound
    · exact fun hf hv hl => Red.delta_sound hf hv hl
    · exact fun hf hk => False.elim (hn _ _ hf _ _ _ _ _ hk)
    · exact fun hf hk => False.elim (hn _ _ hf _ _ _ _ _ hk)
    · exact fun hf hk => False.elim (hn _ _ hf _ _ _ _ _ hk)
    · exact fun hf hk => False.elim (hn _ _ hf _ _ _ _ _ hk)
    · exact fun hf hk => False.elim (hn _ _ hf _ _ _ _ _ hk)
    · exact fun {_ _} => DefEq.refl_sound
    · exact fun _ h => DefEq.symm_sound h
    · exact fun _ _ hr h => DefEq.redL_sound hr h
    · exact fun h => DefEq.sort_sound h
    · exact fun h => DefEq.const_sound h
    · exact fun _ _ ha hb => DefEq.pi_sound ha hb
    · exact fun _ _ _ _ _ ha hb ht hu hs => DefEq.lam_sound ha hb ht hu hs
    · exact fun _ _ _ _ hz ha hb ht hr => DefEq.lamProp_sound ha hb ht hr hz
    · exact fun _ _ hc hd ha hb => DefEq.lamConst_sound ha hb hc hd
    · exact fun _ _ _ _ _ _ hz ht hr ha hb hs hu => DefEq.etaProp_sound ht hr ha hb hs hu hz
    · exact fun _ _ _ _ hf ht hr ha => DefEq.appIn_sound hf ht hr ha
    · exact fun _ _ hf ha => DefEq.app_sound hf ha
    · exact fun _ _ _ _ _ _ ht hr ha hb hi hs =>
        DefEq.eta_sound (fun ρ hρ _ _ => (ht ρ hρ).2) hr ha hb hi hs
    · exact fun _ _ _ _ _ _ ht hr ha hb hi hs =>
        DefEq.eta_rev_sound (fun ρ hρ _ _ => (ht ρ hρ).2) hr ha hb hi hs
    · exact fun _ _ _ hz _ _ _ _ ht hu hr _ _ _ => DefEq.proofIrrel_sound ht hu hr hz
    · exact fun _ h => DefEq.lams_sound h
    · exact fun {_ _} => DefEqLams.refl_sound
    · exact fun _ _ _ _ _ ha hb ht hu hs => DefEqLams.inner_sound ha hb ht hu hs
    · exact fun _ _ ha hb => DefEqLams.outer_sound ha hb
    · exact fun _ h => DefEqIn.of_sound h
    · exact fun _ h => DefEqIn.symm_sound h
    · exact fun _ _ hr hb => DefEqIn.lam_sound hr hb
    · exact fun _ _ hr hb => DefEqIn.eta_sound hr hb
    · exact fun h => Infer.bvar_sound h
    · exact fun hlt hle => Infer.sort_sound hlt hle
    · exact fun hf hl hadm => Infer.const_sound hf hl (hadm φ)
    · exact fun _ _ _ _ hh ha hu hb hv => Infer.pi_sound ha hu hb hv hh
    · exact fun _ _ hl _ ha hu hb => Infer.lam_sound ha hu hl hb
    · exact fun _ _ _ _ hf hr ha hs => Infer.app_sound hf hr ha hs
    · exact fun _ _ _ _ _ ht hu hv hs hb => Infer.letE_sound ht hu hv hs hb
    · exact fun _ h => SubTy.of_sound h
    · exact fun h => SubTy.sort_sound h
    · exact fun _ _ hr hs => SubTy.redL_sound hr hs
    · exact fun _ _ hr hs => SubTy.redR_sound hr hs
    · exact fun _ _ ha hb => SubTy.pi_sound ha hb

/-- Installing one definition or theorem preserves the absence of recursors.
The checked value inhabits its declared type even if its name cannot be used. -/
theorem first_step {V : Type u} [TowerIndLib V] [LevelOracle] {adm : Name → List Nat → Prop}
    {E : Env} {d : Decl} (m : EnvModel V adm E) (hs : Env.Scoped E)
    (hn : ∀ c ci, E.find? c = some ci → ∀ p q r s rules, ci.kind ≠ .recursor p q r s rules)
    (hd : ∀ S, d ≠ .ind S) (hok : DeclOk (top (V := V)) adm E d) :
    Nonempty (EnvModel V adm (d.apply E)) ∧
    (∀ c ci, (d.apply E).find? c = some ci → ∀ p q r s rules, ci.kind ≠ .recursor p q r s rules) ∧
    ∀ c ci, (c, ci) ∈ d.stores → (d.apply E).find? c = some ci ∧
      ∃ x, x ∈ˢ interp m.M (fun _ => 0) base ci.type := by
  obtain ⟨c, ci, v, hstores, hkind, hdef⟩ :
      ∃ c ci v, d.stores = [(c, ci)] ∧ (ci.kind = .assumed ∨ ci.kind = .defn v) ∧
        DefOk (top (V := V)) adm E c { ci with kind := .defn v } := by
    cases d with
    | defn c ci =>
      obtain ⟨v, _, hk, _⟩ := hok.2.2.2.1
      refine ⟨c, ci, v, rfl, .inr hk, ?_⟩
      rw [← hk]
      exact hok
    | thm c ci v => exact ⟨c, ci, v, rfl, .inl hok.1, hok.2.1⟩
    | ind S => exact False.elim (hd S rfl)
    | hole _ _ _ => exact False.elim hok
  have happ : d.apply E = E.add c ci := by rw [Decl.apply_eq, hstores]; rfl
  rw [happ, hstores]
  obtain ⟨hf, hl, ⟨_, _, ht, hr⟩, ⟨w, _, hw, hv, hsub, hvp⟩, htp⟩ := hdef
  have hvw : v = w := ConstKind.defn.inj hw
  subst w
  have hsem (φ : Name → Nat) (ρ : Nat → V) :
      WellDenoted adm m.M φ ρ ci.type ∧ IsTy (interp m.M φ ρ ci.type) ∧
      WellDenoted adm m.M φ ρ v ∧ interp m.M φ ρ v ∈ˢ interp m.M φ ρ ci.type := by
    obtain ⟨red, inf, sub⟩ := first_sound m φ hn
    obtain ⟨htw, hmem⟩ := Infer.mem_typeU_of (inf ht) (red hr) (ρ := ρ) trivial
    have hty := IsTy_of_mem_typeU hmem
    obtain ⟨hvw, hTw, hTy, hx⟩ := inf hv ρ trivial
    exact ⟨htw, hty, hvw, sub hsub ρ trivial hTw htw hTy hty _ hx⟩
  obtain ⟨m', _⟩ := extend (ci := ci) hs m hf hl hkind ⟨ht.closedAt, ht.consts, htp⟩
    ⟨hv.closedAt, hv.consts, hvp⟩ hsem
  refine ⟨⟨m'⟩, ?_, ?_⟩
  · intro n info hfind p q r s rules
    rw [Env.find?_add] at hfind
    split at hfind
    · cases hfind
      rcases hkind with hk | hk <;> rw [hk] <;> exact nofun
    · exact hn n info hfind p q r s rules
  · intro n info hstore
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hstore)
    exact ⟨Env.find?_add_self .., _, (hsem (fun _ => 0) base).2.2.2⟩

/-- Run the checks starting at a model with no recursors. Each constant holds
in the final assignment, and its type is inhabited at the step where it is checked. -/
theorem first_file {V : Type u} [TowerIndLib V] [LevelOracle] {adm : Name → List Nat → Prop}
    {E : Env} {ds : List Decl} (h : Checks (top (V := V)) adm E ds)
    (hno : ∀ S, .ind S ∉ ds) (m : EnvModel V adm E) (hs : Env.Scoped E)
    (hn : ∀ c ci, E.find? c = some ci → ∀ p q r s rules, ci.kind ≠ .recursor p q r s rules) :
    ∃ M : Name → List Nat → V, Holds adm E M ∧ ∀ c ci, constantsOf ds c ci →
      ModelOf adm M c ci ∧ ∃ (M' : Name → List Nat → V) (x : V), x ∈ˢ interp M' (fun _ => 0) base ci.type := by
  induction h with
  | nil =>
    refine ⟨m.M, fun c ci hf => m.modelOf hf (hn c ci hf), ?_⟩
    rintro c ci ⟨d, hd, _⟩
    cases hd
  | @cons E d ds hok _ ih =>
    obtain ⟨⟨m'⟩, hn', hnew⟩ := first_step m hs hn
      (fun S he => hno S (he ▸ List.mem_cons_self ..)) hok
    obtain ⟨M, hh, hrest⟩ := ih (fun S hS => hno S (List.mem_cons_of_mem d hS))
      m' (scoped_apply hs hok) hn'
    refine ⟨M, fun c ci hf => hh c ci (stored_apply hok hf), ?_⟩
    rintro c ci ⟨d', hd', hstore⟩
    rcases List.mem_cons.mp hd' with he | ht
    · subst d'
      obtain ⟨hf, hx⟩ := hnew c ci hstore
      exact ⟨hh c ci hf, m.M, hx⟩
    · exact hrest c ci ⟨d', ht, hstore⟩

/-- **A file of definitions and theorems that is accepted within `top` levels has a model.** -/
theorem model_exists_first (V : Type u) [TowerIndLib V] [LevelOracle] {adm : Name → List Nat → Prop} {ds : List Decl} (hno : ∀ S, .ind S ∉ ds)
    (h : Checks (top (V := V)) adm Env.empty ds) : ∃ M : Name → List Nat → V, IsModel V adm M (constantsOf ds) := by
  let m := EnvModel.empty adm (fun _ _ => (pt : V))
  obtain ⟨M, _, hc⟩ := first_file h hno m Env.Scoped.empty (fun _ _ hf => by simp at hf)
  exact ⟨M, fun c ci hci => (hc c ci hci).1⟩

/-- **The same in the tower itself.** -/
theorem tower_model_first [LevelOracle] {N : Nat} (hN : N ≠ 0) {adm : Name → List Nat → Prop} {ds : List Decl} (hno : ∀ S, .ind S ∉ ds)
    (h : Checks N adm Env.empty ds) :
    letI := towerIndLib N hN
    ∃ M : Name → List Nat → Tower.V N, IsModel (Tower.V N) adm M (constantsOf ds) := by
  letI := towerIndLib N hN
  exact model_exists_first (Tower.V N) hno h

/-- **No such file proves every proposition**: none of its theorems states `∀ p : Prop, p`. -/
theorem not_every_proposition_first [LevelOracle] {N : Nat} (hN : N ≠ 0) {adm : Name → List Nat → Prop} {ds : List Decl} (hno : ∀ S, .ind S ∉ ds)
    (h : Checks N adm Env.empty ds) : ∀ c ci v, .thm c ci v ∈ ds → ci.type ≠ .pi (.sort .zero) (.bvar 0) := by
  letI := towerIndLib N hN
  intro c ci v hd hty
  let m := EnvModel.empty adm (fun _ _ => (pt : Tower.V N))
  obtain ⟨_, _, hc⟩ := first_file h hno m Env.Scoped.empty (fun _ _ hf => by simp at hf)
  have hci : constantsOf ds c ci := ⟨.thm c ci v, hd, List.mem_cons_self ..⟩
  obtain ⟨M, x, hx⟩ := (hc c ci hci).2
  rw [hty] at hx
  change x ∈ˢ piV (typeU 0) (fun p => p) at hx
  have hfalse : (truthVal False : Tower.V N) ∈ˢ typeU 0 :=
    mem_typeU_zero.mpr (truthVal_mem_univ_zero False)
  have happ := app_mem_piV hx hfalse
  exact of_mem_truthVal happ

end FiniteTower
