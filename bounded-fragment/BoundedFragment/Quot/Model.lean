/-
SPDX-License-Identifier: Apache-2.0
Part of bounded-fragment 0.3.0. New, but the last theorem and its proof restate con-leche's
`model_exists` (the file Main.lean of its proof fragment at 4d39834, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche) as
bounded-fragment has it; modified: three lists, with constants of our own between them.
-/
import BoundedFragment.Main
import BoundedFragment.Quot.Install
import BoundedFragment.Quot.Laws
import Fragment.Compare

/-!
# Quotients between lists that con-leche's judgments accept

con-leche's `Decl.Ok` accepts no quotient constant. Here they are added by a layer of our own; every other declaration is checked by the unchanged
`Checks`.

* `quot_step`: a model of an environment that has Lean's `Eq` extends by the quotient block (`addQuot`);
* `sound_step`: a model of an environment with the quotient block, whatever was checked after it, extends by `Quot.sound`;
* `lift_computes`: in every model of an environment with the quotient block `Quot.lift f h (Quot.mk r a) = f a`;
* `model_exists_quot`: what is accepted before the quotient block, the block, what is accepted after it, `Quot.sound`, and what is accepted after
  that have one model.

Every hypothesis is a check a program can run on the file, or a statement about the level values the model covers.
-/

namespace BoundedFragment
open Fragment
open BoundedFragment.SetLib

universe u

/-! ## Lean's `Eq` -/

/-- **`Eq`, `Eq.refl` and `Eq.rec` have Lean's types**, up to the names of level parameters. -/
structure EqPins (E : Env) : Prop where
  eq : ∃ p k, E.find? "Eq" = some ⟨[p], .pi (.sort (.param p)) (.pi (.bvar 0) (.pi (.bvar 1) (.sort .zero))), k⟩
  refl : ∃ p k, E.find? "Eq.refl" = some ⟨[p], .pi (.sort (.param p)) (.pi (.bvar 0)
    (eqTm (.param p) (.bvar 1) (.bvar 0) (.bvar 0))), k⟩
  elim : ∃ e p k, e ≠ p ∧ E.find? "Eq.rec" = some ⟨[e, p], .pi (.sort (.param p)) (.pi (.bvar 0)
    (.pi (.pi (.bvar 1) (.pi (eqTm (.param p) (.bvar 2) (.bvar 1) (.bvar 0)) (.sort (.param e))))
      (.pi (.app (.app (.bvar 0) (.bvar 1)) (.app (.app (.const "Eq.refl" [.param p]) (.bvar 2)) (.bvar 1)))
        (.pi (.bvar 3) (.pi (eqTm (.param p) (.bvar 4) (.bvar 3) (.bvar 0)) (.app (.app (.bvar 3) (.bvar 1)) (.bvar 0))))))), k⟩

/-- Wherever `Eq` is covered, `Eq.refl` is, and `Eq.rec` into propositions is. -/
def EqAdm (adm : Name → List Nat → Prop) : Prop := ∀ v, adm "Eq" [v] → adm "Eq.refl" [v] ∧ adm "Eq.rec" [0, v]

section Steps
variable {V : Type u} [IndLib V] {adm : Name → List Nat → Prop}

/-- **Lean's `Eq` is equality** in every model, read off the types of its three constants. -/
theorem eqSem_of_pins {E : Env} (m : EnvModel V adm E) (hp : EqPins E) (ha : EqAdm adm) {v : Nat} (hv : adm "Eq" [v]) :
    EqSem (m.M "Eq" [v]) v := by
  obtain ⟨⟨p, k, h₁⟩, ⟨p', k', h₂⟩, ⟨e, q, k'', hne, h₃⟩⟩ := hp
  obtain ⟨ha₂, ha₃⟩ := ha v hv
  have t₁ := (m.modelOf_mem h₁ [v] rfl hv).1
  have t₂ := (m.modelOf_mem h₂ [v] rfl ha₂).1
  have t₃ := (m.modelOf_mem h₃ [0, v] rfl ha₃).1
  have v₁ : ∀ p : Name, valOf [p] [v] p = v := fun p => by simp [valOf]
  have v₂ : valOf [e, q] [0, v] q = v := by simp [valOf, List.lookup, beq_eq_false_iff_ne.2 (Ne.symm hne)]
  have v₃ : valOf [e, q] [0, v] e = 0 := by simp [valOf]
  simp only [interp_pi, interp_app, interp_const, interp_sort, interp_bvar, cons, List.map_cons, List.map_nil, Level.eval_param,
    Level.eval_zero, v₁, v₂, v₃] at t₁ t₂ t₃
  have r : ∀ B, B ∈ˢ typeU v → ∀ x, x ∈ˢ B → app (app (m.M "Eq.refl" [v]) B) x ∈ˢ app (app (app (m.M "Eq" [v]) B) x) x := by
    intro B hB x hx
    have h := app_mem_piV (B := fun B => piV B fun x => app (app (app (m.M "Eq" [v]) B) x) x) t₂ hB
    exact app_mem_piV (B := fun x => app (app (app (m.M "Eq" [v]) B) x) x) h hx
  refine ⟨t₁, fun B hB x hx => ?_, fun B hB x hx y hy t ht => ?_⟩
  · have h1 := r B hB x hx
    have h2 : app (app (app (m.M "Eq" [v]) B) x) x ∈ˢ typeU 0 := by
      have e₁ := app_mem_piV t₁ hB
      have e₂ := app_mem_piV e₁ hx
      exact app_mem_piV e₂ hx
    rw [mem_typeU_zero] at h2
    rwa [eq_pt_of_mem_univ_zero h2 h1] at h1
  · -- `Eq.rec` at the motive "x = b"
    have hr : app (app (m.M "Eq.refl" [v]) B) x ∈ˢ app (app (app (m.M "Eq" [v]) B) x) x := r B hB x hx
    have hmot : lamV B (fun b => lamV (app (app (app (m.M "Eq" [v]) B) x) b) fun _ => truthVal (x = b)) ∈ˢ
        piV B fun b => piV (app (app (app (m.M "Eq" [v]) B) x) b) fun _ => (typeU 0 : V) :=
      lamV_mem (fun _ _ => lamV_mem (fun _ _ => mem_typeU_zero.2 (truthVal_mem_univ_zero _)) fun _ _ => IsTy_typeU 0 (Nat.zero_le _))
        fun _ _ => IsTy_piV
    have e₁ := app_mem_piV t₃ hB
    have e₂ := app_mem_piV e₁ hx
    have s₁ := app_mem_piV e₂ hmot
    have s₂ := app_mem_piV s₁ (a := pt) (by rw [app_lamV hx, app_lamV hr]; exact pt_mem_truthVal rfl)
    have e₃ := app_mem_piV s₂ hy
    have s₃ := app_mem_piV e₃ ht
    simp only [app_lamV hy, app_lamV ht] at s₃
    exact of_mem_truthVal s₃

/-! ## One constant more -/

/-- **One of our constants, stored**: the model, the scoping, and "every constant holds" go one step on. (That the environment stays within the bound is
`EnvBelow.add`.) -/
theorem step_const {E : Env} {c : Name} {ci : ConstInfo} (hs : Env.Scoped E) (m : BlockModel V adm E)
    (hh : Holds adm E m.M) (hfresh : E.find? c = none) (hT : Expr.Scoped E ci.lparams 0 ci.type)
    (hind : ∀ nP nI cs S, ci.kind ≠ .induct nP nI cs S)
    (hrule : ∀ nP nM nMin nI rules, ci.kind = .recursor nP nM nMin nI rules → ci.type.motivePos = none ∧ ∀ rl ∈ rules,
      Expr.Scoped E ci.lparams 0 rl.rhs ∧ (E.find? rl.ctor).isSome ∧ rl.inst = none ∧ rl.k = false)
    (hval : ∀ v, ci.value? = some v → Expr.Scoped E ci.lparams 0 v) (x : List Nat → V)
    (hx : ∀ (φ : Name → Nat) (ρ : Nat → V) (ls : List Level), ls.length = ci.lparams.length →
      adm c (ls.map (Level.eval φ)) →
      TyOk m.M φ ρ (ci.type.instL ci.lparams ls) ∧ x (ls.map (Level.eval φ)) ∈ˢ interp m.M φ ρ (ci.type.instL ci.lparams ls))
    (hu : ∀ v, ci.value? = some v → ∀ (φ : Name → Nat) (ρ : Nat → V) (ls : List Level),
      ls.length = ci.lparams.length → adm c (ls.map (Level.eval φ)) →
      WellDenoted m.M φ ρ (v.instL ci.lparams ls) ∧ interp m.M φ ρ (v.instL ci.lparams ls) = x (ls.map (Level.eval φ)))
    (hR : ∀ M' : Name → List Nat → V, AgreeOn E m.M M' → (∀ ls, M' c ls = x ls) →
      ∀ nP nM nMin nI rules, ci.kind = .recursor nP nM nMin nI rules → ∀ rl ∈ rules, ∀ cij, E.find? rl.ctor = some cij →
        RecRuleLaw adm M' c ci nP (nP + nM + nMin) (nP + nM + nMin + nI) rl cij ∧
        RecRuleSlotLaw adm M' c ci (nP + nM + nMin + nI) rl cij) :
    ∃ m' : BlockModel V adm (E.add c ci), AgreeOn E m.M m'.M ∧ (∀ ls, m'.M c ls = x ls) ∧ Env.Scoped (E.add c ci) ∧
      Holds adm (E.add c ci) m'.M := by
  obtain ⟨m', hag, hm⟩ := install_const hs m hfresh hT hind
    (fun nP nM nMin nI rules hk rl hrl => ((hrule nP nM nMin nI rules hk).2 rl hrl).2) hval x
    (fun φ ρ ls h1 h2 => ⟨(hx φ ρ ls h1 h2).1.1, (hx φ ρ ls h1 h2).1.2, (hx φ ρ ls h1 h2).2⟩) hu hR
  have hf : (E.add c ci).find? c = some ci := Env.find?_add_self E c ci
  refine ⟨m', hag, hm, hs.add hfresh hT hval fun nP nM nMin nI rules hk rl hrl => ?_, Holds.add hs hh hag ?_⟩
  · obtain ⟨h1, h2, -⟩ := (hrule nP nM nMin nI rules hk).2 rl hrl
    exact ⟨h1.add c ci, Env.isSome_find?_add h2 c ci⟩
  · intro vals hvals hadm
    refine ⟨(m'.modelOf_mem hf vals hvals hadm).1, ?_⟩
    obtain ⟨ps, T, k⟩ := ci
    cases k with
    | recursor nP nM nMin nI rules =>
      intro i rl _ mot q hmot
      rw [(hrule nP nM nMin nI rules rfl).1] at hmot
      cases hmot
    | defn v => exact (m'.modelOf_mem hf vals hvals hadm).2 v rfl
    | _ => trivial

/-- A closed term over stored constants, by computation. -/
theorem scoped_of {E : Env} {ps : List Name} {T : Expr} (L : List Name) (h : T.closedAt 0 = true ∧ T.lparamsIn ps = true ∧
    (T.consts.all fun c => L.contains c) = true) (hL : ∀ c ∈ L, (E.find? c).isSome) : Expr.Scoped E ps 0 T :=
  ⟨h.1, fun c hc => hL c (by simpa using List.all_eq_true.1 h.2.2 c hc), h.2.1⟩

/-! ## The quotient block -/

/-- The level values a covered use of `liftAux` has. -/
theorem liftLevels_of {N : Nat} (h : CIBelow adm N liftAux liftAuxCI) {v n : Nat} (ha : adm liftAux [v, n]) :
    v < N ∧ n < N ∧ adm "Eq" [v] := by
  have h1 := (h (fun _ => 0) [.ofNat v, .ofNat n] rfl (by simpa [Level.eval_ofNat] using ha)).1
  rw [show liftAuxCI.type.instL liftAuxCI.lparams [.ofNat v, .ofNat n] = liftAuxTy (.ofNat n) (.ofNat v) from rfl] at h1
  simp only [liftAuxTy, liftTyTo, liftH, below_pi, below_app, below_sort, below_const, List.map_cons, List.map_nil,
    Level.eval_ofNat] at h1
  exact ⟨h1.2.2.1, h1.1, h1.2.2.2.2.1.2.2.2.1.1.1⟩

/-- **The quotient block has a model.** A model of an environment that stores Lean's `Eq` and none of the block's names extends by the block. -/
theorem quot_step {E : Env} (hs : Env.Scoped E) (hp : EqPins E) (ha : EqAdm adm) (hfresh : ∀ p ∈ quotStores, E.find? p.1 = none)
    (hlev : ∀ p ∈ quotStores, CIBelow adm (SetLib.bound (V := V)) p.1 p.2) (m : BlockModel V adm E) (hh : Holds adm E m.M) :
    ∃ m' : BlockModel V adm (addQuot E), AgreeOn E m.M m'.M ∧ Env.Scoped (addQuot E) ∧ Holds adm (addQuot E) m'.M := by
  have hEq : (E.find? "Eq").isSome := by obtain ⟨p, k, h⟩ := hp.eq; rw [h]; rfl
  simp only [quotStores, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hfresh hlev
  obtain ⟨f₁, f₂, f₃, f₄, f₅, f₆⟩ := hfresh
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := hlev
  -- `Quot`
  obtain ⟨m₁, a₁, v₁, s₁, h₁⟩ := step_const (c := "Quot") (ci := quotCI) hs m hh f₁ (scoped_of [] ⟨rfl, rfl, rfl⟩ (by simp))
    (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) (fun _ h => by cases h) quotS
    (fun φ ρ ls hls hadm => by
      match ls, hls with
      | [l], _ => exact quot_ok (Nat.le_of_lt (b₁ φ [l] rfl hadm).1.1))
    (fun _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
  -- `Quot.mk`
  obtain ⟨m₂, a₂, v₂, s₂, h₂⟩ := step_const (c := "Quot.mk") (ci := mkCI) s₁ m₁ h₁ (by rw [Env.find?_add_of_ne _ _ (by decide)]; exact f₂)
    (scoped_of ["Quot"] ⟨rfl, rfl, rfl⟩ (by simp [Env.find?_add]))
    (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) (fun _ h => by cases h) mkS
    (fun φ ρ ls hls hadm => by
      match ls, hls with
      | [l], _ => exact mk_ok (fun n => v₁ [n]) (Nat.le_of_lt (b₂ φ [l] rfl hadm).1.1))
    (fun _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
  -- the auxiliary recursor
  have q₂ : ∀ n, m₂.M "Quot" [n] = quotS [n] := fun n => (a₂ _ (by simp [Env.find?_add]) _).symm.trans (v₁ [n])
  have e₂ : m.M "Eq" = m₂.M "Eq" := funext fun ls =>
    (a₁ _ hEq ls).trans (a₂ _ (by rw [Env.find?_add_of_ne _ _ (by decide)]; exact hEq) ls)
  have sem : ∀ v n, adm liftAux [v, n] → v ≤ bound (V := V) ∧ n ≤ bound (V := V) ∧ EqSem (m₂.M "Eq" [v]) v := fun v n h => by
    obtain ⟨h1, h2, h3⟩ := liftLevels_of b₃ h
    exact ⟨Nat.le_of_lt h1, Nat.le_of_lt h2, e₂ ▸ eqSem_of_pins m.toEnvModel hp ha h3⟩
  obtain ⟨m₃, a₃, v₃, s₃, h₃⟩ := step_const (c := liftAux) (ci := liftAuxCI) s₂ m₂ h₂
    (by rw [Env.find?_add_of_ne _ _ (by decide), Env.find?_add_of_ne _ _ (by decide)]; exact f₃)
    (scoped_of ["Quot", "Eq"] ⟨rfl, rfl, rfl⟩ (by simpa [Env.find?_add] using hEq))
    (fun _ _ _ _ h => by cases h)
    (fun _ _ _ _ _ h => by
      cases h
      refine ⟨rfl, fun rl hrl => ?_⟩
      cases List.mem_singleton.1 hrl
      exact ⟨scoped_of ["Eq"] ⟨rfl, rfl, rfl⟩ (by simpa [Env.find?_add] using hEq), by simp [Env.find?_add, liftRule], rfl, rfl⟩)
    (fun _ h => by cases h) (liftS (m₂.M "Eq"))
    (fun φ ρ ls hls hadm => by
      match ls, hls with
      | [k, l], _ => obtain ⟨h1, h2, h3⟩ := sem _ _ hadm; exact liftAux_ok q₂ h3 h2 h1)
    (fun _ h => by cases h)
    (fun M' hag hM' nP nM nMin nI rules h rl hrl cij hcij => by
      cases h
      cases List.mem_singleton.1 hrl
      obtain rfl : mkCI = cij := by simpa [liftRule, Env.find?_add] using hcij
      have hQ : ∀ n, M' "Quot" [n] = quotS [n] := fun n => (hag _ (by simp [Env.find?_add]) _).symm.trans (q₂ n)
      have hK : ∀ n, M' "Quot.mk" [n] = mkS [n] := fun n => (hag _ (by simp [Env.find?_add]) _).symm.trans (v₂ [n])
      have hE : m₂.M "Eq" = M' "Eq" := funext fun ls => hag _ (by simpa [Env.find?_add] using hEq) ls
      have hl : LiftLevels adm M' := fun v n h => hE ▸ sem v n h
      exact ⟨recRuleLaw_lift hQ hK (fun v n => by rw [hM', hE]) hl, recRuleSlotLaw_lift hQ hK hl⟩)
  -- `Quot.lift`
  have q₃ : ∀ n, m₃.M "Quot" [n] = quotS [n] := fun n => (a₃ _ (by simp [Env.find?_add]) _).symm.trans (q₂ n)
  have k₃ : ∀ n, m₃.M "Quot.mk" [n] = mkS [n] := fun n => (a₃ _ (by simp [Env.find?_add]) _).symm.trans (v₂ [n])
  have e₃ : m₂.M "Eq" = m₃.M "Eq" := funext fun ls => a₃ _ (by simpa [Env.find?_add, liftAux] using hEq) ls
  obtain ⟨m₄, a₄, -, s₄, h₄⟩ := step_const (c := "Quot.lift") (ci := liftCI) s₃ m₃ h₃
    (by rw [Env.find?_add_of_ne _ _ (by decide), Env.find?_add_of_ne _ _ (by decide), Env.find?_add_of_ne _ _ (by decide)]; exact f₄)
    (scoped_of ["Quot", "Eq"] ⟨rfl, rfl, rfl⟩ (by simpa [Env.find?_add, liftAux] using hEq))
    (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
    (fun v h => by cases h; exact scoped_of [liftAux] ⟨rfl, rfl, rfl⟩ (by simp [Env.find?_add, liftAux]))
    (fun ls => liftS (m₃.M "Eq") ls.reverse)
    (fun φ ρ ls hls hadm => by
      match ls, hls with
      | [l, k], _ =>
        obtain ⟨h1, h2, h3⟩ := sem _ _ ((b₄ φ [l, k] rfl hadm).2.1 _ rfl)
        exact lift_ok q₃ (e₃ ▸ h3) h2 h1)
    (fun v h φ ρ ls hls _ => by
      cases h
      match ls, hls with
      | [l, k], _ => exact ⟨trivial, (v₃ [k.eval φ, l.eval φ]).trans (by rw [e₃]; rfl)⟩)
    (fun _ _ _ _ _ _ _ _ h => by cases h)
  -- `Quot.ind`
  have q₄ : ∀ n, m₄.M "Quot" [n] = quotS [n] := fun n => (a₄ _ (by simp [Env.find?_add, liftAux]) _).symm.trans (q₃ n)
  have k₄ : ∀ n, m₄.M "Quot.mk" [n] = mkS [n] := fun n => (a₄ _ (by simp [Env.find?_add, liftAux]) _).symm.trans (k₃ n)
  have e₄ : m₃.M "Eq" = m₄.M "Eq" := funext fun ls => a₄ _ (by simpa [Env.find?_add, liftAux] using hEq) ls
  obtain ⟨m₅, a₅, -, s₅, h₅⟩ := step_const (c := "Quot.ind") (ci := indCI) s₄ m₄ h₄
    (by rw [Env.find?_add_of_ne _ _ (by decide), Env.find?_add_of_ne _ _ (by decide), Env.find?_add_of_ne _ _ (by decide),
      Env.find?_add_of_ne _ _ (by decide)]; exact f₅)
    (scoped_of ["Quot", "Quot.mk"] ⟨rfl, rfl, rfl⟩ (by simp [Env.find?_add, liftAux]))
    (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) (fun _ h => by cases h) (fun _ => pt)
    (fun φ ρ ls hls hadm => by
      match ls, hls with
      | [l], _ => exact ind_ok q₄ k₄ (Nat.le_of_lt (b₅ φ [l] rfl hadm).1.1))
    (fun _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
  -- the statement of `Quot.sound`
  have q₅ : ∀ n, m₅.M "Quot" [n] = quotS [n] := fun n => (a₅ _ (by simp [Env.find?_add, liftAux]) _).symm.trans (q₄ n)
  have k₅ : ∀ n, m₅.M "Quot.mk" [n] = mkS [n] := fun n => (a₅ _ (by simp [Env.find?_add, liftAux]) _).symm.trans (k₄ n)
  have e₅ : m₄.M "Eq" = m₅.M "Eq" := funext fun ls => a₅ _ (by simpa [Env.find?_add, liftAux] using hEq) ls
  obtain ⟨m₆, a₆, -, s₆, h₆⟩ := step_const (c := soundAux) (ci := soundCI) s₅ m₅ h₅
    (by rw [Env.find?_add_of_ne _ _ (by decide), Env.find?_add_of_ne _ _ (by decide), Env.find?_add_of_ne _ _ (by decide),
      Env.find?_add_of_ne _ _ (by decide), Env.find?_add_of_ne _ _ (by decide)]; exact f₆)
    (scoped_of ["Eq", "Quot", "Quot.mk"] ⟨rfl, rfl, rfl⟩ (by simpa [Env.find?_add, liftAux] using hEq))
    (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) (fun _ h => by cases h) (fun _ => pt)
    (fun φ ρ ls hls hadm => by
      match ls, hls with
      | [l], _ =>
        have hb := (b₆ φ [l] rfl hadm).1
        exact sound_ok q₅ k₅ (e₅ ▸ e₄ ▸ e₃ ▸ e₂ ▸ eqSem_of_pins m.toEnvModel hp ha hb.2.2.2.2.2.1.1.1) (Nat.le_of_lt hb.1))
    (fun _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
  refine ⟨m₆, fun c hc ls => ?_, s₆, h₆⟩
  have hc₁ := Env.isSome_find?_add hc "Quot" quotCI
  have hc₂ := Env.isSome_find?_add hc₁ "Quot.mk" mkCI
  have hc₃ := Env.isSome_find?_add hc₂ liftAux liftAuxCI
  have hc₄ := Env.isSome_find?_add hc₃ "Quot.lift" liftCI
  have hc₅ := Env.isSome_find?_add hc₄ "Quot.ind" indCI
  exact (a₁ c hc ls).trans ((a₂ c hc₁ ls).trans ((a₃ c hc₂ ls).trans ((a₄ c hc₃ ls).trans ((a₅ c hc₄ ls).trans (a₆ c hc₅ ls)))))

/-- What the block stores is found. -/
theorem find?_addQuot (E : Env) : ∀ p ∈ quotStores, (addQuot E).find? p.1 = some p.2 := by
  simp [quotStores, addQuot, Env.find?_add, liftAux, soundAux]

/-- **The block as entries of a list of declarations**: `.defn c ci` stores `ci` as `c`; con-leche's check accepts none of the ones that are no
definition, so a list with these in it is one of a layer of ours. -/
def quotDecls : List Decl := quotStores.map fun p => .defn p.1 p.2

theorem applyAll_quotDecls (E : Env) (ds : List Decl) : applyAll (quotDecls ++ ds) E = applyAll ds (addQuot E) := rfl

/-- The block is within the bound as declarations exactly if its constants are. -/
theorem declsBelow_quotDecls {N : Nat} : DeclsBelow adm N quotDecls ↔ ∀ p ∈ quotStores, CIBelow adm N p.1 p.2 := by
  refine ⟨fun h p hp => h (.defn p.1 p.2) (List.mem_map_of_mem hp), fun h d hd => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hd
  exact h p hp

/-- The environment with the quotient block is within the bound. -/
theorem envBelow_addQuot {N : Nat} {E : Env} (hE : EnvBelow adm N E) (hlev : ∀ p ∈ quotStores, CIBelow adm N p.1 p.2) :
    EnvBelow adm N (addQuot E) := by
  simp only [quotStores, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hlev
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := hlev
  exact (((((hE.add b₁).add b₂).add b₃).add b₄).add b₅).add b₆

/-- **`Quot.sound` has a model**: a model of an environment with the quotient block, whatever else it stores, extends by the axiom.
`hcov`: where the axiom is covered, its statement in the block is; the two have one type, so the largest set of covered pairs has this
(`declsBelow_adjoin`). -/
theorem sound_step {E : Env} (hs : Env.Scoped E) (hst : E.find? soundAux = some soundCI) (hfresh : E.find? "Quot.sound" = none)
    (hcov : ∀ n, adm "Quot.sound" [n] → adm soundAux [n]) (m : BlockModel V adm E) (hh : Holds adm E m.M) :
    ∃ m' : BlockModel V adm (E.add "Quot.sound" soundCI), AgreeOn E m.M m'.M ∧ Env.Scoped (E.add "Quot.sound" soundCI) ∧
      Holds adm (E.add "Quot.sound" soundCI) m'.M := by
  obtain ⟨m', h1, -, h2, h3⟩ := step_const (c := "Quot.sound") (ci := soundCI) hs m hh hfresh (hs _ _ hst).1
    (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) (fun _ h => by cases h) (m.M soundAux)
    (fun φ ρ ls hls hadm => by
      match ls, hls with
      | [l], _ =>
        obtain ⟨t1, t2, t3⟩ := m.type_ok _ _ hst φ ρ [l] rfl (hcov _ hadm)
        exact ⟨⟨t1, t2⟩, t3⟩)
    (fun _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
  exact ⟨m', h1, h2, h3⟩

/-- **Lean's quotient computation, as a statement about a model**: at all level values where both constants are covered, for all arguments that fit
`Quot.lift`'s type and every member `a` of the first, `Quot.lift f h (Quot.mk r a) = f a`. -/
def LiftComputes (adm : Name → List Nat → Prop) (M : Name → List Nat → V) : Prop :=
  ∀ (n v : Nat) (A r B f h a : V), adm "Quot.lift" [n, v] → adm "Quot.mk" [n] →
    TeleFitV M (valOf ["u", "v"] [n, v]) base liftCI.type [A, r, B, f, h] → a ∈ˢ A →
    appList (M "Quot.lift" [n, v]) [A, r, B, f, h, appList (M "Quot.mk" [n]) [A, r, a]] = app f a

/-- **It holds in every model of an environment with the quotient block**: read off con-leche's laws for the stored constants. -/
theorem lift_computes {E : Env} (m : EnvModel V adm E) (hst : ∀ p ∈ quotStores, E.find? p.1 = some p.2)
    (hlev : CIBelow adm (SetLib.bound (V := V)) "Quot.lift" liftCI) : LiftComputes adm m.M := by
  intro n v A r B f h a hadm hK hfit haA
  simp only [quotStores, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hst
  obtain ⟨-, fK, fX, fL, -, -⟩ := hst
  let φ := valOf ["u", "v"] [n, v]
  have hx : adm liftAux [v, n] := (hlev φ [.param "u", .param "v"] rfl hadm).2.1 _ rfl
  -- `Quot.lift` is the auxiliary recursor
  have hv : m.M "Quot.lift" [n, v] = m.M liftAux [v, n] := (m.unfold _ _ _ fL rfl φ base [.param "u", .param "v"] rfl hadm).2.symm
  have tK := (m.type_ok _ _ fK φ base [.param "u"] rfl hK).2.2
  have tX := (m.type_ok _ _ fX φ base [.param "v", .param "u"] rfl hx).2.2
  change m.M "Quot.mk" [n] ∈ˢ piV (typeU n) fun A => piV (relS A) fun r => piV A fun _ => app (app (m.M "Quot" [n]) A) r at tK
  change m.M liftAux [v, n] ∈ˢ piV (typeU n) fun A => piV (relS A) fun r => piV (typeU v) fun B => piV (piV A fun _ => B) fun f =>
    piV (hypS (m.M "Eq" [v]) A r B f) fun _ => piV (app (app (m.M "Quot" [n]) A) r) fun _ => app (lamV (typeU v) fun x => x) B at tX
  obtain ⟨hA, hr, hB, hf, hh, -⟩ := hfit
  change A ∈ˢ typeU n at hA
  change r ∈ˢ relS A at hr
  change B ∈ˢ typeU v at hB
  change f ∈ˢ piV A (fun _ => B) at hf
  change h ∈ˢ hypS (m.M "Eq" [v]) A r B f at hh
  have hy : appList (m.M "Quot.mk" [n]) [A, r, a] ∈ˢ app (app (m.M "Quot" [n]) A) r := by
    have e₁ := app_mem_piV tK hA
    have e₂ := app_mem_piV e₁ hr
    exact app_mem_piV e₂ haA
  have hmem : appList (m.M liftAux [v, n]) [A, r, B, f, h, appList (m.M "Quot.mk" [n]) [A, r, a]] ∈ˢ B := by
    have e₁ := app_mem_piV tX hA
    have e₂ := app_mem_piV e₁ hr
    have e₃ := app_mem_piV e₂ hB
    have e₄ := app_mem_piV e₃ hf
    have e₅ := app_mem_piV e₄ hh
    have e₆ := app_mem_piV e₅ hy
    rw [app_lamV hB] at e₆
    exact e₆
  have hfa : app f a ∈ˢ B := app_mem_piV hf haA
  rw [hv]
  -- where the value is the point both sides are; elsewhere con-leche's ι law
  refine (IsTy_of_mem_typeU hB).eq_of_ne_pt hmem hfa fun hne _ => ?_
  have law := (m.rec_rules _ _ 2 1 2 0 [liftRule] fX rfl liftRule (List.mem_singleton.2 rfl) rfl mkCI fK φ base
    [.param "v", .param "u"] [.param "u"] [A, r, B, f, h] [A, r, a] rfl rfl hx hK rfl rfl
    ⟨hA, hr, hB, hf, hh, hy, trivial⟩ ⟨hA, hr, haA, trivial⟩ rfl
    (fun p hp _ _ => by
      simp only [List.take, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> rfl)
    (fun B ρ' I lsI rps ridx _ _ _ p hp => by simp at hp) hne).1
  refine law.trans ?_
  exact (appList_lamV hA).trans ((appList_lamV hr).trans ((appList_lamV hB).trans ((appList_lamV hf).trans
    ((appList_lamV hh).trans (appList_lamV haA)))))

end Steps

/-! ## The layer between checked lists -/

section Main
variable (V : Type u) [IndLib V] [LevelOracle]

/-- **Quotients between lists con-leche's judgments accept: one model for all.** `ds₁` is what comes before the quotient block, `ds₂` what comes
between it and the axiom `Quot.sound`, `ds₃` what comes after. Nothing here stops `ds₂` and `ds₃` from using the names `liftAux` and `soundAux`, which the
model covers too; `ChecksGiven` (`BoundedFragment/Axioms/Given.lean`) does, and takes the axioms in any order. -/
theorem model_exists_quot {ds₁ ds₂ ds₃ : List Decl} (adm : Name → List Nat → Prop)
    (h₁ : Checks Env.empty ds₁) (hp : EqPins (applyAll ds₁ Env.empty))
    (hfresh : ∀ p ∈ quotStores, (applyAll ds₁ Env.empty).find? p.1 = none)
    (h₂ : Checks (addQuot (applyAll ds₁ Env.empty)) ds₂)
    (hfresh' : (applyAll ds₂ (addQuot (applyAll ds₁ Env.empty))).find? "Quot.sound" = none)
    (h₃ : Checks ((applyAll ds₂ (addQuot (applyAll ds₁ Env.empty))).add "Quot.sound" soundCI) ds₃)
    (ha : EqAdm adm) (hcov : ∀ n, adm "Quot.sound" [n] → adm soundAux [n]) (hlev₁ : DeclsBelow adm (SetLib.bound (V := V)) ds₁)
    (hlevq : ∀ p ∈ quotStores, CIBelow adm (SetLib.bound (V := V)) p.1 p.2)
    (hlev₂ : DeclsBelow adm (SetLib.bound (V := V)) ds₂)
    (hlevs : CIBelow adm (SetLib.bound (V := V)) "Quot.sound" soundCI)
    (hlev₃ : DeclsBelow adm (SetLib.bound (V := V)) ds₃)
    (hpl₁ : ∀ S, Decl.ind S ∈ ds₁ → S.nest = none) (hpl₂ : ∀ S, Decl.ind S ∈ ds₂ → S.nest = none)
    (hpl₃ : ∀ S, Decl.ind S ∈ ds₃ → S.nest = none) :
    ∃ M : Name → List Nat → V, LiftComputes adm M ∧ IsModel V adm M fun n ci =>
      constantsOf ds₁ n ci ∨ (n, ci) ∈ quotStores ∨ constantsOf ds₂ n ci ∨ (n = "Quot.sound" ∧ ci = soundCI) ∨ constantsOf ds₃ n ci := by
  -- up to the block
  obtain ⟨m₁, -, -, hh₁⟩ := Checks.blockModel h₁ Env.Scoped.empty envBelow_empty hlev₁ hpl₁
    (BlockModel.empty (V := V) adm fun _ _ => pt) (fun _ _ hf => by simp at hf) (Holds.empty _ _)
  have hE₁ := envBelow_applyAll_empty hlev₁
  have hs₁ := h₁.scoped Env.Scoped.empty
  generalize hEdef : applyAll ds₁ Env.empty = E at *
  -- the block
  obtain ⟨m₂, -, hs₂, hh₂⟩ := quot_step hs₁ hp ha hfresh hlevq m₁ hh₁
  have hE₂ := envBelow_addQuot hE₁ hlevq
  -- up to `Quot.sound`
  obtain ⟨m₃, -, -, hh₃⟩ := Checks.blockModel h₂ hs₂ hE₂ hlev₂ hpl₂ m₂ (proofsPt_of_model _) hh₂
  have hE₃ := envBelow_applyAll hE₂ hlev₂
  have hs₃ := h₂.scoped hs₂
  have st₃ : ∀ p ∈ quotStores, (applyAll ds₂ (addQuot E)).find? p.1 = some p.2 := fun p hp => h₂.find?_context (find?_addQuot E p hp)
  -- `Quot.sound`, and the rest
  obtain ⟨m₄, -, hs₄, hh₄⟩ := sound_step hs₃ (st₃ (soundAux, soundCI) (by simp [quotStores])) hfresh' hcov m₃ hh₃
  obtain ⟨m₅, -, -, hh₅⟩ := Checks.blockModel h₃ hs₄ (hE₃.add hlevs) hlev₃ hpl₃ m₄ (proofsPt_of_model _) hh₄
  -- what is stored before `Quot.sound` is stored at the end
  have later : ∀ n ci, (applyAll ds₂ (addQuot E)).find? n = some ci →
      (applyAll ds₃ ((applyAll ds₂ (addQuot E)).add "Quot.sound" soundCI)).find? n = some ci := fun n ci h =>
    h₃.find?_context (by
      rw [Env.find?_add_of_ne _ _ (fun hn => by subst hn; rw [hfresh'] at h; cases h)]; exact h)
  refine ⟨m₅.M, lift_computes m₅.toEnvModel (fun p hp => later _ _ (st₃ p hp)) (hlevq ("Quot.lift", liftCI) (by simp [quotStores])),
    fun n ci hc => hh₅ n ci ?_⟩
  rcases hc with ⟨d, hd, hm⟩ | hq | ⟨d, hd, hm⟩ | ⟨rfl, rfl⟩ | ⟨d, hd, hm⟩
  · refine later n ci (h₂.find?_context ?_)
    have h : E.find? n = some ci := by rw [← hEdef]; exact h₁.find?_of_stores hd hm
    have hne : ∀ p ∈ quotStores, n ≠ p.1 := fun p hp hn => by rw [hn, hfresh p hp] at h; cases h
    simp only [quotStores, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hne
    simpa [addQuot, Env.find?_add, hne] using h
  · exact later n ci (st₃ (n, ci) hq)
  · exact later n ci (h₂.find?_of_stores hd hm)
  · exact h₃.find?_context (Env.find?_add_self _ _ _)
  · exact h₃.find?_of_stores hd hm

end Main

end BoundedFragment
