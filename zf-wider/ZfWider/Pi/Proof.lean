/-
SPDX-License-Identifier: Apache-2.0
Part of zf-wider 0.1.0. The proof of Statement.lean beside it.
-/
import ZfWider.Pi.Statement
import ZfStages.Hygiene
import ZfStages.Tele

namespace ZfStages.Wider
open Fragment
open ZfStages.SetLib ZfStages.IndLib

universe u

variable {V : Type u} [IndLib V] {H : Heads} {env : Env} {m : EnvModel V env}
  {φ : Name → Nat} {Γ : List Expr} {A B : Expr} {u v : Level}

private theorem extend_sat (hA : TypeSem H m φ Γ A u) {ρ : Nat → V}
    (hs : Sat m.M φ Γ ρ) {x : V} (hx : x ∈ˢ interp m.M φ ρ A) :
    Sat m.M φ (A :: Γ) (cons x ρ) :=
  (Sat_cons m.M φ).mpr ⟨hs, hA.wd ρ hs, hA.ty ρ hs, hx⟩

private theorem avoids_eq {e : Expr} {D : List Bool} {ρ ρ' : Nat → V}
    (ha : avoids e D = true) (h : AgreeOff D ρ ρ') :
    interp m.M φ ρ e = interp m.M φ ρ' e := by
  apply interp_usesVar
  intro k hk
  apply h
  by_cases hi : k < D.length
  · have ht := List.all_eq_true.mp ha k (List.mem_range.mpr hi)
    simpa [hk] using ht
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hi)]
    rfl

private theorem bound_of_avoids {e : Expr} {D : List Bool} {n : Nat}
    (ha : avoids e D = true)
    (hm : ∀ ρ, Sat m.M φ Γ ρ → interp m.M φ ρ e ∈ˢ typeU n) :
    OneBound m φ Γ e D n := by
  intro ρ hs
  refine ⟨_, univ_mono (Nat.le_max_right 1 n) (mem_univ_of_mem_typeU (hm ρ hs)), ?_⟩
  intro ρ' _ hh
  rw [avoids_eq (m := m) (φ := φ) ha hh]
  exact SetLib.Sub.refl _

private theorem pi_mem (hp : isProp H A = true → Level.eval φ u = 0)
    (hA : TypeSem H m φ Γ A u) (hB : TypeSem H m φ (A :: Γ) B v)
    (hv : Val H (.pi A B)) (ρ : Nat → V) (hs : Sat m.M φ Γ ρ) :
    interp m.M φ ρ (.pi A B) ∈ˢ typeU (Level.eval φ (.imax u v)) := by
  change Val H A ∧ Val H B ∧ (isProp H A = true ∨ oneBound H B [true] = true) at hv
  obtain ⟨hvA, hvB, h⟩ := hv
  rw [interp_pi, Level.eval_imax]
  refine piV_mem_typeU_of_sub (hA.mem hvA ρ hs)
    (fun x hx => hB.mem hvB _ (extend_sat hA hs hx)) ?_
  rintro hb ⟨x₀, hx₀⟩
  have hs₀ := extend_sat hA hs hx₀
  rcases h with h | h
  · have hz := hA.zero (hp h) ρ hs
    refine ⟨_, univ_mono (Nat.le_max_right _ _) (mem_univ_of_mem_typeU (hB.mem hvB _ hs₀)), ?_⟩
    intro x hx
    have he := (eq_pt_of_mem_univ_zero hz hx).trans (eq_pt_of_mem_univ_zero hz hx₀).symm
    subst x
    exact SetLib.Sub.refl _
  · obtain ⟨C, hC, hsub⟩ := hB.one hvB [true] h _ hs₀
    refine ⟨C, univ_mono (by omega) hC, fun x hx => hsub _ (extend_sat hA hs hx) ?_⟩
    intro k hk
    cases k with
    | zero => contradiction
    | succ i => rfl

private theorem sub_one {T : V} (h : T ∈ˢ univ 0) : T ⊆ˢ one :=
  fun _ hx => mem_one.mpr (eq_pt_of_mem_univ_zero h hx)

/-- The hull covers both truth values and graphs from the fixed inhabited domain. -/
private theorem product_bound {n : Nat} {X C : V} (hn : n ≠ 0)
    (hX : X ∈ˢ univ n) (hC : C ∈ˢ univ n) :
    ∃ Y, Y ∈ˢ (univ n : V) ∧ ∀ (Z : V) (F : V → V),
      (∀ x, x ∈ˢ Z → Z = X) → Bdd Z F → (∀ x, x ∈ˢ Z → F x ⊆ˢ C) → piV Z F ⊆ˢ Y := by
  let P := piSet X fun _ => C
  have hP : P ∈ˢ univ n :=
    piSet_mem_univ hn hX hC fun _ _ => SetLib.Sub.refl _
  have hlist : ∀ T ∈ [one, P], T ∈ˢ univ n := by
    intro T hT
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl
    · exact one_mem_univ _
    · exact hP
  obtain ⟨Y, hY, hsub, -⟩ := hull [one, P] hn hlist
  refine ⟨Y, hY, ?_⟩
  intro Z F hZ hb hF
  rcases piV_cases Z F with ⟨-, hz⟩ | ⟨he, x, hx, -⟩
  · exact SetLib.Sub.trans (sub_one hz) (hsub one (by simp))
  · have hZX := hZ x hx
    subst Z
    rw [he]
    intro f hf
    apply hsub P (by simp)
    rw [← graph_app_eq hf]
    exact graph_mem_piSet (Bdd.const X C) fun y hy => hF y hy _ (app_mem_piSet hb hf hy)

private theorem bound_of_body {D : List Bool}
    (hp : isProp H A = true → Level.eval φ u = 0)
    (hA : TypeSem H m φ Γ A u) (hB : TypeSem H m φ (A :: Γ) B v)
    (hvA : Val H A) (hvB : Val H B)
    (hdom : isProp H A = true ∨ avoids A D = true)
    (hbody : oneBound H B ((!isProp H A) :: D) = true)
    (hb : Level.eval φ v ≠ 0) :
    OneBound m φ Γ (.pi A B) D (Level.eval φ (.imax u v)) := by
  rw [Level.eval_imax, Level.imaxNat_of_ne_zero hb]
  intro ρ _
  by_cases hex : ∃ ρ₁, Sat m.M φ Γ ρ₁ ∧ AgreeOff D ρ ρ₁ ∧ ∃ x₁, x₁ ∈ˢ interp m.M φ ρ₁ A
  · obtain ⟨ρ₁, hs₁, ha₁, x₁, hx₁⟩ := hex
    obtain ⟨C, hC, hsub⟩ := hB.one hvB _ hbody _ (extend_sat hA hs₁ hx₁)
    have hX := mem_univ_of_mem_typeU (hA.mem hvA ρ₁ hs₁)
    obtain ⟨Y, hY, hbound⟩ := product_bound (n := max 1 (max (Level.eval φ u) (Level.eval φ v)))
      (by omega) (univ_mono (by omega) hX) (univ_mono (by omega) hC)
    refine ⟨Y, hY, ?_⟩
    intro ρ' hs' ha'
    have hag : AgreeOff D ρ₁ ρ' := fun k hk => (ha₁ k hk).symm.trans (ha' k hk)
    rw [interp_pi]
    refine hbound _ _ ?_ (interp_bdd m.M φ ρ' _ B) ?_
    · intro x hx
      rcases hdom with h | h
      · exact (eq_one_of_mem_univ_zero (hA.zero (hp h) ρ' hs') hx).trans
          (eq_one_of_mem_univ_zero (hA.zero (hp h) ρ₁ hs₁) hx₁).symm
      · exact (avoids_eq (m := m) (φ := φ) h hag).symm
    · intro x hx
      apply hsub _ (extend_sat hA hs' hx)
      intro k hk
      cases k with
      | zero =>
        change (!isProp H A) = false at hk
        have hz := hp (by simpa using hk)
        exact (eq_pt_of_mem_univ_zero (hA.zero hz ρ₁ hs₁) hx₁).trans
          (eq_pt_of_mem_univ_zero (hA.zero hz ρ' hs') hx).symm
      | succ i => exact hag i hk
  · refine ⟨one, one_mem_univ _, ?_⟩
    intro ρ' hs' ha'
    rw [interp_pi, piV_of_empty (fun x hx => hex ⟨ρ', hs', ha', x, hx⟩)]
    exact SetLib.Sub.refl _

private theorem pi_sem
    (hp : isProp H A = true → Level.eval φ u = 0)
    (hq : isProp H B = true → Level.eval φ v = 0)
    (hA : TypeSem H m φ Γ A u) (hB : TypeSem H m φ (A :: Γ) B v) :
    InferSem H m φ Γ (.pi A B) (.sort (.imax u v)) where
  wd := fun ρ hs => by
    refine ⟨?_, trivial, IsTy_typeU _⟩
    rw [WellDenoted_pi]
    exact ⟨hA.wd ρ hs, hA.ty ρ hs, fun x hx => hB.wd _ (extend_sat hA hs hx),
      fun x hx => hB.ty _ (extend_sat hA hs hx)⟩
  mem := pi_mem hp hA hB
  sort := fun w hw ρ hs => by
    cases hw
    refine ⟨by rw [interp_pi]; exact IsTy_piV, fun h0 => ?_⟩
    rw [Level.eval_imax, Level.imaxNat_eq_zero_iff] at h0
    rw [interp_pi]
    exact piV_mem_univ_zero fun x hx => hB.zero h0 _ (extend_sat hA hs hx)
  one := fun hv w hw D h => by
    cases hw
    by_cases hb : Level.eval φ v = 0
    · intro ρ _
      refine ⟨one, one_mem_univ _, ?_⟩
      intro ρ' hs' _
      rw [interp_pi]
      exact sub_one (piV_mem_univ_zero fun x hx => hB.zero hb _ (extend_sat hA hs' hx))
    rw [oneBound] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (ha | hq') | ⟨hdom, hbody⟩
    · exact bound_of_avoids ha (pi_mem hp hA hB hv)
    · exact absurd (hq hq') hb
    · change Val H A ∧ Val H B ∧ _ at hv
      exact bound_of_body hp hA hB hv.1 hv.2.1 hdom hbody hb

/-- The next n arguments of T lead to exactly Sort w. -/
private def EndsIn (w : Level) : Nat → Expr → Prop :=
  Nat.rec (motive := fun _ => Expr → Prop)
    (fun T => T = .sort w)
    (fun _ rest T => ∃ A B, T = .pi A B ∧ rest B)

private theorem ends_levels (ps : List Name) (ls : List Level) {T : Expr} {w : Level}
    (hc : T.piConcl = .sort w) :
    EndsIn (w.subst ps ls) T.piCount (T.instL ps ls) := by
  induction T <;> simp only [Expr.piConcl] at hc <;> try contradiction
  case sort =>
    cases hc
    rfl
  case pi A B _ ih =>
    exact ⟨_, _, Expr.instL_pi ps ls A B, ih hc⟩

private theorem ends_inst {w : Level} {T : Expr} {n : Nat} (h : EndsIn w n T)
    (a : Expr) (k : Nat) : EndsIn w n (T.inst a k) := by
  induction n generalizing T k with
  | zero =>
    change T = .sort w at h
    rw [h]
    rfl
  | succ n ih =>
    obtain ⟨A, B, rfl, hB⟩ := h
    exact ⟨_, _, Expr.inst_pi a k A B, ih hB (k + 1)⟩

private def ListedTypes (env : Env) (p : Name → Nat → Bool) : Prop :=
  ∀ c ci n, env.find? c = some ci → p c n = true →
    ci.type.piCount = n ∧ ∃ w, ci.type.piConcl = .sort w

/-- Work back to the head, counting the arguments still to be applied.
Each application consumes a literal binder by inversion of reduction. -/
private theorem headed_inv [LevelOracle] {p : Name → Nat → Bool} (hok : ListedTypes env p)
    {e T : Expr} {n : Nat} (hi : Infer env Γ e T) (hh : headed p e n = true) :
    ∃ (c : Name) (ci : ConstInfo) (ls : List Level) (args : List Expr) (w : Level),
      e = Expr.mkAppN (.const c ls) args ∧ env.find? c = some ci ∧ ls.length = ci.lparams.length ∧
      p c (args.length + n) = true ∧ ci.type.piCount = args.length + n ∧ ci.type.piConcl = .sort w ∧
      EndsIn (w.subst ci.lparams ls) n T := by
  induction e generalizing n T <;> simp only [headed] at hh <;> try contradiction
  case const c ls =>
    cases hi with
    | const hf hl =>
      obtain ⟨hc, w, hw⟩ := hok c _ n hf hh
      refine ⟨c, _, ls, [], w, rfl, hf, hl, ?_, ?_, hw, ?_⟩
      · simpa using hh
      · simpa using hc
      · rw [← hc]
        exact ends_levels _ _ hw
  case app f a ih _ =>
    cases hi with
    | app hi hr _ _ =>
      obtain ⟨c, ci, ls, args, w, he, hf, hl, hp, hc, hw, ht⟩ := ih hi hh
      obtain ⟨A, B, rfl, hB⟩ := ht
      cases red_pi_inv hr
      refine ⟨c, ci, ls, args ++ [a], w, ?_, hf, hl, ?_, ?_, hw, ends_inst hB a 0⟩
      · rw [Expr.mkAppN_append, he]
        rfl
      · simpa [Nat.succ_add, Nat.add_assoc] using hp
      · simpa [Nat.succ_add, Nat.add_assoc] using hc

private theorem one_types (h : HeadsOk H env) : ListedTypes env H.one :=
  fun c ci n hf => (h c ci n hf).2

private theorem prop_types (h : HeadsOk H env) : ListedTypes env H.prop := by
  intro c ci n hf hp
  obtain ⟨hc, hw⟩ := (h c ci n hf).1 hp
  exact ⟨hc, .zero, hw⟩

private theorem spine_of_wd {ρ : Nat → V} {f : Expr} {args : List Expr}
    (h : WellDenoted m.M φ ρ (Expr.mkAppN f args)) :
    SpineOk (interp m.M φ ρ f) (args.map (interp m.M φ ρ)) := by
  induction args generalizing f with
  | nil => trivial
  | cons a args ih =>
    rw [Expr.mkAppN_cons] at h
    have hw := (WellDenoted_mkAppN m.M φ h).1
    rw [WellDenoted_app] at hw
    exact ⟨hw.2.2, ih h⟩

private theorem one_of_headed [LevelOracle] (hok : HeadsOk H env) {e : Expr}
    (hlaw : OneLaw H m) (hi : Infer env Γ e (.sort u)) (hh : headed H.one e 0 = true)
    (hw : ∀ ρ, Sat m.M φ Γ ρ → WellDenoted m.M φ ρ e) (D : List Bool) :
    OneBound m φ Γ e D (Level.eval φ u) := by
  obtain ⟨c, ci, ls, args, w, rfl, hf, hl, hp, hc, he, ht⟩ := headed_inv (one_types hok) hi hh
  change Expr.sort u = .sort (w.subst ci.lparams ls) at ht
  cases ht
  obtain ⟨C, hC, hsub⟩ := hlaw c ci args.length w hf hp hc he φ ls hl
  intro ρ _
  refine ⟨C, hC, ?_⟩
  intro ρ' hs' _
  rw [interp_mkAppN_appList, interp_const]
  exact hsub _ (List.length_map _) (spine_of_wd (hw ρ' hs'))

private theorem sort_of_headed [LevelOracle] {p : Name → Nat → Bool} (hok : ListedTypes env p)
    {S : Expr} (hi : Infer env Γ A S) (hh : headed p A 0 = true) : ∃ w, S = .sort w := by
  obtain ⟨_, ci, ls, _, w, -, -, -, -, -, -, ht⟩ := headed_inv hok hi hh
  exact ⟨w.subst ci.lparams ls, ht⟩

private theorem avoids_or_sort [LevelOracle] (hok : HeadsOk H env) {S : Expr}
    (hi : Infer env Γ A S) {D : List Bool} (h : oneBound H A D = true) :
    avoids A D = true ∨ ∃ w, S = .sort w := by
  by_cases hpi : ∃ X Y, A = .pi X Y
  · obtain ⟨X, Y, rfl⟩ := hpi
    obtain ⟨_, _, s, t, he, -⟩ := infer_pi_inv hi
    exact Or.inr ⟨.imax s t, he⟩
  have h' : (avoids A D || headed H.prop A 0 || headed H.one A 0) = true := by
    cases A <;> try exact h
    exact absurd ⟨_, _, rfl⟩ hpi
  simp only [Bool.or_eq_true] at h'
  rcases h' with (ha | hp) | ho
  · exact Or.inl ha
  · exact Or.inr (sort_of_headed (prop_types hok) hi hp)
  · exact Or.inr (sort_of_headed (one_types hok) hi ho)

private theorem typ_cases (h : Typ H A) : Val H A ∨ ∃ X Y, A = .pi X Y := by
  cases A <;> try exact Or.inl h
  exact Or.inr ⟨_, _, rfl⟩

private theorem type_of_infer [LevelOracle] (hok : HeadsOk H env) {S : Expr}
    (hA : Typ H A) (hi : Infer env Γ A S) (hr : Red env Γ S (.sort u))
    (hI : InferSem H m φ Γ A S) (hR : RedSem m φ Γ S (.sort u)) :
    TypeSem H m φ Γ A u := by
  have hmem : Val H A → ∀ ρ, Sat m.M φ Γ ρ → interp m.M φ ρ A ∈ˢ typeU (Level.eval φ u) := by
    intro hv ρ hs
    obtain ⟨-, hw, ht⟩ := hI.wd ρ hs
    have hm := hI.mem hv ρ hs
    rw [(hR ρ hs hw ht.ne_pt).2, interp_sort] at hm
    exact hm
  have hsort : ∀ ρ, Sat m.M φ Γ ρ →
      IsTy (interp m.M φ ρ A) ∧ (Level.eval φ u = 0 → interp m.M φ ρ A ∈ˢ univ 0) := by
    intro ρ hs
    rcases typ_cases hA with hv | ⟨X, Y, rfl⟩
    · exact IsTy_and_zero_of_mem_typeU (hmem hv ρ hs)
    · obtain ⟨_, _, _, _, rfl, -⟩ := infer_pi_inv hi
      exact hI.sort u (red_sort_inv hr).symm ρ hs
  refine ⟨fun ρ hs => (hI.wd ρ hs).1, fun ρ hs => (hsort ρ hs).1,
    fun hz ρ hs => (hsort ρ hs).2 hz, hmem, ?_⟩
  intro hv D h
  rcases avoids_or_sort hok hi h with ha | ⟨w, rfl⟩
  · exact bound_of_avoids ha (hmem hv)
  · exact hI.one hv u (red_sort_inv hr).symm D h

theorem pi_in_stage : PiStatement.{u} := by
  intro V inst H env m φ
  refine ⟨fun _ _ _ _ _ => pi_sem, ?_⟩
  intro oracle hE
  exact ⟨fun _ _ _ _ => type_of_infer hE.2, fun _ _ _ => one_of_headed hE.2⟩

end ZfStages.Wider
