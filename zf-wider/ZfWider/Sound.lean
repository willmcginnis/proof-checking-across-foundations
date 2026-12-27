/-
SPDX-License-Identifier: Apache-2.0
Part of zf-wider 0.2.0. The part of zf-stages' Sound.lean that speaks of the condition, for the wider one; that file is adapted from con-leche
(github.com/leanprover/con-leche), whitepaper/Fragment/Sound.lean at 4d39834, Apache License 2.0, a copy in zf-stages/LICENSE-con-leche.
CHANGED: every claim is over the wider `Val`; the rule that forms a `∀` is `pi_in_stage` (Pi/Proof.lean); a claim about a term carries the clause `one`
(`InferSem.of_val`), for which the model has to keep `OneLaw`. The lemmas about the rules of `Red` and `DefEq` are zf-stages', unchanged.
-/
import ZfWider.Shape
import ZfWider.Pi.Proof
import ZfStages.Sound

/-!
# Soundness for the wider condition

`infer_sound`, `red_sound`, `defeq_sound`: one induction over the checker's rules, as in zf-stages.
-/

namespace ZfStages.Wider
open Fragment
open ZfStages ZfStages.SetLib ZfStages.IndLib

universe u

variable {V : Type u} [IndLib V] {H : Heads} {env : Env} {m : EnvModel V env} {φ : Name → Nat}

/-! ## The claims -/

/-- con-leche's claim, in its own shape, for a value. -/
theorem InferSem.val {Γ : List Expr} {e T : Expr} (h : InferSem H m φ Γ e T) (hv : Val H e) : InferVal m φ Γ e T :=
  fun ρ hs => ⟨(h.wd ρ hs).1, (h.wd ρ hs).2.1, (h.wd ρ hs).2.2, h.mem hv ρ hs⟩

/-- zf-stages' reading of a type, which its lemmas about the rules take, from this one. -/
theorem TypeSem.old {Γ : List Expr} {A : Expr} {u : Level} (h : TypeSem H m φ Γ A u) : ZfStages.TypeSem m φ Γ A u :=
  ⟨h.wd, h.ty, h.zero, fun hv => h.mem (val_of_old hv)⟩

/-- A satisfying environment extends under a binder whose type is a type. -/
theorem TypeSem.sat_cons {Γ : List Expr} {A : Expr} {u : Level} (h : TypeSem H m φ Γ A u) {ρ : Nat → V}
    (hs : Sat m.M φ Γ ρ) {x : V} (hx : x ∈ˢ interp m.M φ ρ A) : Sat m.M φ (A :: Γ) (cons x ρ) := h.old.sat_cons hs hx

/-- A term that mentions nothing marked has one value while the marked variables vary, and so one bound. -/
theorem oneBound_of_avoids {Γ : List Expr} {e : Expr} {D : List Bool} {n : Nat} (ha : avoids e D = true)
    (hm : ∀ ρ : Nat → V, Sat m.M φ Γ ρ → interp m.M φ ρ e ∈ˢ typeU n) : OneBound m φ Γ e D n := by
  intro ρ hs
  refine ⟨_, univ_mono (Nat.le_max_right 1 n) (mem_univ_of_mem_typeU (hm ρ hs)), fun ρ' _ hh => ?_⟩
  rw [show interp m.M φ ρ' e = interp m.M φ ρ e from (interp_usesVar fun k hk => ?_).symm]
  · exact SetLib.Sub.refl _
  · apply hh
    by_cases hi : k < D.length
    · have := List.all_eq_true.mp ha k (List.mem_range.mpr hi)
      simpa [hk] using this
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hi)]
      rfl

/-- **From con-leche's claim**: how every rule but the one that forms a `∀` proves its case. The clause `one` is read off the head of the term. -/
theorem InferSem.of_val [LevelOracle] (hE : EnvShape H env) (hO : OneLaw H m) {Γ : List Expr} {e T : Expr} (hd : Infer env Γ e T)
    (hp : ∀ A B, e ≠ .pi A B) (h : InferVal m φ Γ e T) : InferSem H m φ Γ e T := by
  have hsort : ∀ u, T = .sort u → ∀ ρ : Nat → V, Sat m.M φ Γ ρ →
      IsTy (interp m.M φ ρ e) ∧ (Level.eval φ u = 0 → interp m.M φ ρ e ∈ˢ univ 0) := by
    intro u hT ρ hs
    subst hT
    exact IsTy_and_zero_of_mem_typeU (h ρ hs).2.2.2
  refine ⟨fun ρ hs => ⟨(h ρ hs).1, (h ρ hs).2.1, (h ρ hs).2.2.1⟩, fun _ ρ hs => (h ρ hs).2.2.2, hsort, ?_⟩
  intro _ u hT D ho
  have ho' : (avoids e D || headed H.prop e 0 || headed H.one e 0) = true := by
    cases e <;> first | exact ho | exact absurd rfl (hp _ _)
  have hprop : headed H.prop e 0 = true → isProp H e = true := by
    intro h1
    cases e <;> first | exact h1 | exact absurd rfl (hp _ _)
  simp only [Bool.or_eq_true] at ho'
  rcases ho' with (ha | hpr) | h1
  · refine oneBound_of_avoids ha fun ρ hs => ?_
    have := (h ρ hs).2.2.2
    rw [hT, interp_sort] at this
    exact this
  · obtain ⟨w, hw, hz⟩ := ((syntax_kept H).2.2.2 env hE).2.2 Γ e T hd (hprop hpr)
    intro ρ _
    refine ⟨SetLib.one, one_mem_univ _, fun ρ' hs' _ x hx => ?_⟩
    exact mem_one.mpr (eq_pt_of_mem_univ_zero ((hsort w hw ρ' hs').2 (hz φ)) hx)
  · subst hT
    exact ((pi_in_stage V H env m φ).2 hE).2 Γ e u hO hd h1 (fun ρ hs => (h ρ hs).1) D

/-- The two premises with which every rule says "`A` is a type", read in the model: `pi_in_stage`. -/
theorem typeSem_of_infer [LevelOracle] (hE : EnvShape H env) {Γ : List Expr} {A S : Expr} {u : Level} (hA : Typ H A)
    (hd : Infer env Γ A S) (hr : Red env Γ S (.sort u))
    (hI : InferSem H m φ Γ A S) (hR : RedSem m φ Γ S (.sort u)) : TypeSem H m φ Γ A u :=
  ((pi_in_stage V H env m φ).2 hE).1 Γ A S u hA hd hr hI hR

/-! ## Inference: the rules -/

namespace Infer

theorem bvar_sound {Γ : List Expr} {i : Nat} {A : Expr} (h : Γ[i]? = some A) :
    InferVal m φ Γ (.bvar i) (A.liftN (i + 1)) := by
  refine fun ρ hs => ?_
  obtain ⟨hw, hT, hmem⟩ := Sat_get m.M φ hs h
  refine ⟨trivial, ?_, ?_, ?_⟩
  · rw [WellDenoted_liftN]; exact hw
  · rw [interp_liftN]; exact hT
  · rw [interp_bvar, interp_liftN]; exact hmem

theorem sort_sound {Γ : List Expr} {u : Level} : InferVal m φ Γ (.sort u) (.sort (.succ u)) :=
  fun _ _ => ⟨trivial, trivial, IsTy_typeU _, by
    simp only [interp_sort, Level.eval_succ]; exact typeU_mem_typeU_succ _⟩

theorem const_sound {Γ : List Expr} {c : Name} {ls : List Level} {ci : ConstInfo}
    (hfind : env.find? c = some ci) (hls : ls.length = ci.lparams.length) :
    InferVal m φ Γ (.const c ls) (ci.type.instL ci.lparams ls) := by
  refine fun ρ _ => ?_
  obtain ⟨hw, hT, hmem⟩ := m.type_ok c ci hfind φ ρ ls hls
  exact ⟨trivial, hw, hT, hmem⟩

/-- **Lambda**: Lean's rule.  The body's type is a type, which
is all `lamV_mem` asks of the fibres beside their stage. -/
theorem lam_sound {Γ : List Expr} {A b bt : Expr} {u : Level}
    (hA : TypeSem H m φ Γ A u) (hb : InferVal m φ (A :: Γ) b bt) :
    InferVal m φ Γ (.lam A b) (.pi A bt) := by
  refine fun ρ hs => ?_
  have hbody := fun x hx => hb (cons x ρ) (hA.sat_cons hs hx)
  refine ⟨?_, ?_, by rw [interp_pi]; exact IsTy_piV, ?_⟩
  · rw [WellDenoted_lam]
    exact ⟨hA.wd ρ hs, hA.ty ρ hs, fun x hx => (hbody x hx).1⟩
  · rw [WellDenoted_pi]
    exact ⟨hA.wd ρ hs, hA.ty ρ hs, fun x hx => (hbody x hx).2.1, fun x hx => (hbody x hx).2.2.1⟩
  · rw [interp_lam, interp_pi]
    exact lamV_mem (interp_bdd ..) (fun x hx => (hbody x hx).2.2.2) fun x hx => (hbody x hx).2.2.1

/-- **Application**: the head and the argument may stand as values, so both are members of their types; the
result type is a fibre of the head's, which `WellDenoted` records to be a type. -/
theorem app_sound {Γ : List Expr} {f a tf A B ta : Expr}
    (hf : InferVal m φ Γ f tf) (hr : RedSem m φ Γ tf (.pi A B))
    (ha : InferVal m φ Γ a ta) (hd : DefEqSem m φ Γ ta A) :
    InferVal m φ Γ (.app f a) (B.inst a) := by
  refine fun ρ hs => ?_
  obtain ⟨hwf, hwtf, hTtf, hmemf⟩ := hf ρ hs
  obtain ⟨hwpi, hepi⟩ := hr ρ hs hwtf hTtf.ne_pt
  rw [hepi, interp_pi] at hmemf
  have hwpi' := hwpi
  rw [WellDenoted_pi] at hwpi'
  obtain ⟨hwA, hTA, hwB, hfib⟩ := hwpi'
  obtain ⟨hwa, hwta, hTta, hmema⟩ := ha ρ hs
  rw [hd ρ hs hwta hwA hTta.ne_pt hTA.ne_pt] at hmema
  refine ⟨?_, (WellDenoted_inst0 m.M φ hwa).mpr (hwB _ hmema), ?_, ?_⟩
  · rw [WellDenoted_app]
    exact ⟨hwf, hwa, appliesTo_of_mem_piR hmemf hTA hmema⟩
  · rw [interp_inst0]; exact hfib _ hmema
  · rw [interp_app, interp_inst0]
    exact app_mem_piV (interp_bdd ..) hmemf hmema

/-- **`let`, by substitution**: the body with the value
substituted carries the claim, and the `let` denotes what it denotes
(`interp_zeta`); its invariant is the `let`'s (`WellDenoted_letE`
against `WellDenoted_inst0`).  The type checks on the value are not
used: `interp` reads no type, and the body
is inferred at the value itself, not at a variable of the type. -/
theorem letE_sound {Γ : List Expr} {T v b tv B : Expr}
    (hv : InferVal m φ Γ v tv) (hb : InferVal m φ Γ (b.inst v) B) :
    InferVal m φ Γ (.letE T v b) B := by
  refine fun ρ hs => ?_
  obtain ⟨hwv, -⟩ := hv ρ hs
  obtain ⟨hwb, hwB, hTB, hmem⟩ := hb ρ hs
  refine ⟨?_, hwB, hTB, ?_⟩
  · rw [WellDenoted_letE]; exact ⟨hwv, (WellDenoted_inst0 m.M φ hwv).mp hwb⟩
  · rw [interp_zeta]; exact hmem

end Infer

/-! ## The induction -/

mutual

theorem red_sound [LevelOracle] (hE : EnvShape H env) (hO : OneLaw H m) :
    ∀ {Γ : List Expr} {e e' : Expr}, Red env Γ e e' → CtxTyp H Γ → Typ H e → RedSem m φ Γ e e'
  | _, _, _, .refl, _, _ => Red.refl_sound
  | _, _, _, .trans h₁ h₂, hΓ, hb =>
    Red.trans_sound (red_sound hE hO h₁ hΓ hb) (red_sound hE hO h₂ hΓ (red_typ hE h₁ hb))
  | _, _, _, .appFn h, hΓ, hb => Red.appFn_sound (red_sound hE hO h hΓ (typ_of_val (typ_app.1 hb).1))
  | _, _, _, .beta, _, _ => Red.beta_sound
  | _, _, _, .zeta, _, _ => Red.zeta_sound
  | _, _, _, .delta hfind hv hls, _, _ => Red.delta_sound hfind hv hls
  | _, _, _, .iota hfind hkind hus hlen hpis hmaj hmeq hrl hctor hinst hcij husj hmlen hpis' hresM
      hIM hDM hdoms' htys' hI' hD' hlv hP hres hshape hrps hX, hΓ, hb =>
    have hB := val_of_typ_spine hb
    have hargs := args_val_of_spine hb
    have hmaj0 := argD_val_of_spine hB _
    have hmajB := red_val hE hmaj hmaj0
    have hmargs := margs_val_of_major hmeq hmajB
    have hridx := ridx_val_of_residual hE hcij hmargs hres hshape
    have hdoms := doms_typ hE hcij hmargs hdoms'
    have htys := tys_typ hE hΓ hdoms' htys' hmargs hI'
    Red.iota_sound rfl rfl hfind hkind hus hlen hpis
      (red_sound hE hO hmaj hΓ (typ_of_val hmaj0)) hmeq hrl hctor hinst hcij husj hmlen
      hpis' hresM ((infer_sound hE hO hIM hΓ (typ_of_val hmajB)).val hmajB)
      (defeq_sound hE hO hDM hΓ (infer_typ hE hIM hΓ (typ_of_val hmajB))
        (dom_typ_of_residual hE hfind hB hresM))
      hdoms' htys' (fun p hp => (infer_sound hE hO (hI' p hp) hΓ
        (typ_of_val (forall_mem_zip_left hmargs p hp))).val (forall_mem_zip_left hmargs p hp))
      (fun p hp => defeq_sound hE hO (hD' p hp) hΓ (forall_mem_zip_left htys p hp)
        (forall_mem_zip_right hdoms p hp))
      hlv (fun p hp => defeq_sound hE hO (hP p hp) hΓ
        (typ_of_val (forall_mem_zip_left (forall_mem_take hmargs _) p hp))
        (typ_of_val (forall_mem_zip_right (forall_mem_take hargs _) p hp)))
      hres hshape hrps
      (fun p hp => defeq_sound hE hO (hX p hp) hΓ (typ_of_val (forall_mem_zip_left hridx p hp))
        (typ_of_val (forall_mem_zip_right (forall_mem_drop (forall_mem_take hargs _) _) p hp)))
  | _, _, _, .iotaProp hfind hkind hus hlen hpis hmaj hmeq hrl hctor hinst hcij husj hmlen hpis' hresM
      hdoms' htys' hI' hD' hlv hP hres hshape hrps hX hI hlsI hpisI hsort hu, hΓ, hb =>
    have hB := val_of_typ_spine hb
    have hargs := args_val_of_spine hb
    have hmaj0 := argD_val_of_spine hB _
    have hmargs := margs_val_of_major hmeq (red_val hE hmaj hmaj0)
    have hridx := ridx_val_of_residual hE hcij hmargs hres hshape
    have hdoms := doms_typ hE hcij hmargs hdoms'
    have htys := tys_typ hE hΓ hdoms' htys' hmargs hI'
    Red.iotaProp_sound rfl rfl hfind hkind hus hlen hpis
      (red_sound hE hO hmaj hΓ (typ_of_val hmaj0)) hmeq hrl hctor hinst hcij husj hmlen
      hpis' hresM hdoms' htys' (fun p hp => (infer_sound hE hO (hI' p hp) hΓ
        (typ_of_val (forall_mem_zip_left hmargs p hp))).val (forall_mem_zip_left hmargs p hp))
      (fun p hp => defeq_sound hE hO (hD' p hp) hΓ (forall_mem_zip_left htys p hp)
        (forall_mem_zip_right hdoms p hp))
      hlv (fun p hp => defeq_sound hE hO (hP p hp) hΓ
        (typ_of_val (forall_mem_zip_left (forall_mem_take hmargs _) p hp))
        (typ_of_val (forall_mem_zip_right (forall_mem_take hargs _) p hp)))
      hres hshape hrps
      (fun p hp => defeq_sound hE hO (hX p hp) hΓ (typ_of_val (forall_mem_zip_left hridx p hp))
        (typ_of_val (forall_mem_zip_right (forall_mem_drop (forall_mem_take hargs _) _) p hp)))
      hI hlsI hpisI hsort hu
  | _, _, _, .iotaSlot hfind hkind hus hlen hpis hmaj hmeq hrl hctor hinst hcij husj hmlen hpis' hresM
      hdoms' htys' hI' hD' hlv hP hres hshape hrps hX, hΓ, hb =>
    have hB := val_of_typ_spine hb
    have hargs := args_val_of_spine hb
    have hmaj0 := argD_val_of_spine hB _
    have hmargs := margs_val_of_major hmeq (red_val hE hmaj hmaj0)
    have hridx := ridx_val_of_residual hE hcij hmargs hres hshape
    have hdoms := doms_typ hE hcij hmargs hdoms'
    have htys := tys_typ hE hΓ hdoms' htys' hmargs hI'
    Red.iotaSlot_sound rfl rfl hfind hkind hus hlen hpis
      (red_sound hE hO hmaj hΓ (typ_of_val hmaj0)) hmeq hrl hctor hinst hcij husj hmlen
      hpis' hresM hdoms' htys' (fun p hp => (infer_sound hE hO (hI' p hp) hΓ
        (typ_of_val (forall_mem_zip_left hmargs p hp))).val (forall_mem_zip_left hmargs p hp))
      (fun p hp => defeq_sound hE hO (hD' p hp) hΓ (forall_mem_zip_left htys p hp)
        (forall_mem_zip_right hdoms p hp))
      hlv (fun p hp => defeq_sound hE hO (hP p hp) hΓ
        (typ_of_val (forall_mem_zip_left (forall_mem_take hmargs _) p hp))
        (typ_of_val (forall_mem_zip_right (forall_mem_take hargs _) p hp)))
      hres hshape hrps
      (fun p hp => defeq_sound hE hO (hX p hp) hΓ (typ_of_val (forall_mem_zip_left hridx p hp))
        (typ_of_val (forall_mem_zip_right (forall_mem_drop (forall_mem_take hargs _) _) p hp)))
  | _, _, _, .iotaStrict hfind hkind hus hlen hpis hmaj hmeq hrl hctor hinst hcij husj hmlen hpis'
      hresM hdM hI₀ hk₀ hls₀ hd₀ hpis₀ hlvl hlv hP hres hshape hrps hX, hΓ, hb =>
    have hB := val_of_typ_spine hb
    have hargs := args_val_of_spine hb
    have hmaj0 := argD_val_of_spine hB _
    have hmargs := margs_val_of_major hmeq (red_val hE hmaj hmaj0)
    have hridx := ridx_val_of_residual hE hcij hmargs hres hshape
    Red.iotaStrict_sound rfl rfl hfind hkind hus hlen hpis
      (red_sound hE hO hmaj hΓ (typ_of_val hmaj0)) hmeq hrl hctor hinst hcij husj hmlen
      hpis' hresM hdM hI₀ hk₀ hls₀ hd₀ hpis₀ hlvl hlv
      (fun p hp => defeq_sound hE hO (hP p hp) hΓ
        (typ_of_val (forall_mem_zip_left (forall_mem_take hmargs _) p hp))
        (typ_of_val (forall_mem_zip_right (forall_mem_take hargs _) p hp)))
      hres hshape hrps
      (fun p hp => defeq_sound hE hO (hX p hp) hΓ (typ_of_val (forall_mem_zip_left hridx p hp))
        (typ_of_val (forall_mem_zip_right (forall_mem_drop (forall_mem_take hargs _) _) p hp)))
  | _, _, _, .iotaK hfind hkind hus hlen hpis hrl hk _ _ _ _, _, _ =>
    Red.iotaK_sound hfind hkind hus hlen hpis hrl hk
  | _, _, _, .iotaNested hfind hkind _ _ _ _ _ hrl _ hinst .., _, _ =>
    (no_nested_rule hE hfind hkind hrl hinst).elim
  | _, _, _, .iotaNestedSlot hfind hkind _ _ _ _ _ hrl _ hinst .., _, _ =>
    (no_nested_rule hE hfind hkind hrl hinst).elim
  | _, _, _, .iotaNestedStrict hfind hkind _ _ _ _ _ hrl _ hinst .., _, _ =>
    (no_nested_rule hE hfind hkind hrl hinst).elim

theorem defeq_sound [LevelOracle] (hE : EnvShape H env) (hO : OneLaw H m) :
    ∀ {Γ : List Expr} {a b : Expr}, DefEq env Γ a b → CtxTyp H Γ → Typ H a → Typ H b → DefEqSem m φ Γ a b
  | _, _, _, .refl, _, _, _ => DefEq.refl_sound
  | _, _, _, .symm h, hΓ, ha, hb => DefEq.symm_sound (defeq_sound hE hO h hΓ hb ha)
  | _, _, _, .redL hr h, hΓ, ha, hb =>
    DefEq.redL_sound (red_sound hE hO hr hΓ ha) (defeq_sound hE hO h hΓ (red_typ hE hr ha) hb)
  | _, _, _, .sort h, _, _, _ => DefEq.sort_sound h
  | _, _, _, .const h, _, _, _ => DefEq.const_sound h
  | _, _, _, .pi hA hB, hΓ, h₁, h₂ =>
    DefEq.pi_sound (defeq_sound hE hO hA hΓ (typ_pi.1 h₁).1 (typ_pi.1 h₂).1)
      (defeq_sound hE hO hB (ctxTyp_cons.2 ⟨(typ_pi.1 h₂).1, hΓ⟩) (typ_pi.1 h₁).2 (typ_pi.1 h₂).2)
  | _, _, _, .lam hA hb ht₁ ht₂ ht, hΓ, h₁, h₂ =>
    have h₁' := typ_lam.1 h₁
    have h₂' := typ_lam.1 h₂
    have hΓ' := ctxTyp_cons.2 ⟨h₂'.1, hΓ⟩
    have hb₁ := typ_of_val h₁'.2
    have hb₂ := typ_of_val h₂'.2
    DefEq.lam_sound (defeq_sound hE hO hA hΓ h₁'.1 h₂'.1) (defeq_sound hE hO hb hΓ' hb₁ hb₂)
      ((infer_sound hE hO ht₁ hΓ' hb₁).val h₁'.2) ((infer_sound hE hO ht₂ hΓ' hb₂).val h₂'.2)
      (defeq_sound hE hO ht hΓ' (infer_typ hE ht₁ hΓ' hb₁) (infer_typ hE ht₂ hΓ' hb₂))
  | _, _, _, .lamProp hA hb hs hu hu0, hΓ, h₁, h₂ =>
    have h₁' := typ_lam.1 h₁
    have h₂' := typ_lam.1 h₂
    DefEq.lamProp_sound (defeq_sound hE hO hA hΓ h₁'.1 h₂'.1)
      (defeq_sound hE hO hb (ctxTyp_cons.2 ⟨h₂'.1, hΓ⟩) (typ_of_val h₁'.2) (typ_of_val h₂'.2))
      (typeSem_of_infer hE h₂'.1 hs hu (infer_sound hE hO hs hΓ h₂'.1)
        (red_sound hE hO hu hΓ (infer_typ hE hs hΓ h₂'.1))).old hu0
  | _, _, _, .etaProp htb hr hA hbody hs hu hu0, hΓ, h₁, h₂ =>
    have h₁' := typ_lam.1 h₁
    have hbB := val_of_type_red_pi h₂ htb hr
    have htbT := infer_typ hE htb hΓ h₂
    have hpi := typ_pi.1 (red_typ hE hr htbT)
    DefEq.etaProp_sound ((infer_sound hE hO htb hΓ h₂).val hbB) (red_sound hE hO hr hΓ htbT)
      (defeq_sound hE hO hA hΓ hpi.1 h₁'.1)
      (defeq_sound hE hO hbody (ctxTyp_cons.2 ⟨h₁'.1, hΓ⟩) (typ_of_val h₁'.2) (typ_of_val (val_etaApp hbB)))
      (typeSem_of_infer hE h₁'.1 hs hu (infer_sound hE hO hs hΓ h₁'.1)
        (red_sound hE hO hu hΓ (infer_typ hE hs hΓ h₁'.1))).old hu0
  | _, _, _, .lamConst hA hb hc₁ hc₂, hΓ, h₁, h₂ =>
    have h₁' := typ_lam.1 h₁
    have h₂' := typ_lam.1 h₂
    DefEq.lamConst_sound (defeq_sound hE hO hA hΓ h₁'.1 h₂'.1)
      (defeq_sound hE hO hb (ctxTyp_cons.2 ⟨h₂'.1, hΓ⟩) (typ_of_val h₁'.2) (typ_of_val h₂'.2)) hc₁ hc₂
  | _, _, _, .appIn hf hI hr ha, hΓ, h₁, h₂ =>
    have h₁' := typ_app.1 h₁
    have h₂' := typ_app.1 h₂
    have hf₁ := typ_of_val h₁'.1
    have htf := infer_typ hE hI hΓ hf₁
    DefEq.appIn_sound (defeq_sound hE hO hf hΓ hf₁ (typ_of_val h₂'.1))
      ((infer_sound hE hO hI hΓ hf₁).val h₁'.1) (red_sound hE hO hr hΓ htf)
      (defeqIn_sound hE hO ha hΓ (typ_pi.1 (red_typ hE hr htf)).1 h₁'.2 h₂'.2)
  | _, _, _, .app hf ha, hΓ, h₁, h₂ =>
    have h₁' := typ_app.1 h₁
    have h₂' := typ_app.1 h₂
    DefEq.app_sound (defeq_sound hE hO hf hΓ (typ_of_val h₁'.1) (typ_of_val h₂'.1))
      (defeq_sound hE hO ha hΓ (typ_of_val h₁'.2) (typ_of_val h₂'.2))
  | _, _, _, .eta htb hr hA hbody ht₁ htB, hΓ, h₁, h₂ =>
    have h₁' := typ_lam.1 h₁
    have hb₁ := typ_of_val h₁'.2
    have hbB := val_of_type_red_pi h₂ htb hr
    have htbT := infer_typ hE htb hΓ h₂
    have hpi := typ_pi.1 (red_typ hE hr htbT)
    have hΓ' := ctxTyp_cons.2 ⟨h₁'.1, hΓ⟩
    DefEq.eta_sound (fun ρ hs _ _ => ((infer_sound hE hO htb hΓ h₂).val hbB ρ hs).2)
      (red_sound hE hO hr hΓ htbT) (defeq_sound hE hO hA hΓ hpi.1 h₁'.1)
      (defeq_sound hE hO hbody hΓ' hb₁ (typ_of_val (val_etaApp hbB)))
      ((infer_sound hE hO ht₁ hΓ' hb₁).val h₁'.2)
      (defeq_sound hE hO htB hΓ' (infer_typ hE ht₁ hΓ' hb₁) hpi.2)
  | _, _, _, .proofIrrel hta htta hu hu0 _ _ _ _, hΓ, ha, _ =>
    have hta' := infer_typ hE hta hΓ ha
    DefEq.proofIrrel_sound ((infer_sound hE hO hta hΓ ha).val (val_of_proofIrrel ha hta htta hu hu0))
      (typeSem_of_infer hE hta' htta hu (infer_sound hE hO htta hΓ hta')
        (red_sound hE hO hu hΓ (infer_typ hE htta hΓ hta'))).old hu0
  | _, _, _, .lams h, hΓ, ha, hb => DefEq.lams_sound (defeqLams_sound hE hO h hΓ ha hb)

theorem defeqLams_sound [LevelOracle] (hE : EnvShape H env) (hO : OneLaw H m) :
    ∀ {Γ : List Expr} {a b : Expr}, DefEqLams env Γ a b → CtxTyp H Γ → Typ H a → Typ H b → LamsSem m φ Γ a b
  | _, _, _, .refl, _, _, _ => DefEqLams.refl_sound
  | _, _, _, .inner hA hb ht₁ ht₂ ht, hΓ, h₁, h₂ =>
    have h₁' := typ_lam.1 h₁
    have h₂' := typ_lam.1 h₂
    have hΓ' := ctxTyp_cons.2 ⟨h₂'.1, hΓ⟩
    have hb₁ := typ_of_val h₁'.2
    have hb₂ := typ_of_val h₂'.2
    DefEqLams.inner_sound (defeq_sound hE hO hA hΓ h₁'.1 h₂'.1) (defeq_sound hE hO hb hΓ' hb₁ hb₂)
      ((infer_sound hE hO ht₁ hΓ' hb₁).val h₁'.2) ((infer_sound hE hO ht₂ hΓ' hb₂).val h₂'.2)
      (defeq_sound hE hO ht hΓ' (infer_typ hE ht₁ hΓ' hb₁) (infer_typ hE ht₂ hΓ' hb₂))
  | _, _, _, .outer hA hb, hΓ, h₁, h₂ =>
    have h₁' := typ_lam.1 h₁
    have h₂' := typ_lam.1 h₂
    DefEqLams.outer_sound (defeq_sound hE hO hA hΓ h₁'.1 h₂'.1)
      (defeqLams_sound hE hO hb (ctxTyp_cons.2 ⟨h₂'.1, hΓ⟩) (typ_of_val h₁'.2) (typ_of_val h₂'.2))

theorem defeqIn_sound [LevelOracle] (hE : EnvShape H env) (hO : OneLaw H m) :
    ∀ {Γ : List Expr} {T a b : Expr}, DefEqIn env Γ T a b → CtxTyp H Γ → Typ H T → Val H a → Val H b →
      DefEqInSem m φ Γ T a b
  | _, _, _, _, .of h, hΓ, _, ha, hb =>
    DefEqIn.of_sound (defeq_sound hE hO h hΓ (typ_of_val ha) (typ_of_val hb))
  | _, _, _, _, .symm h, hΓ, hT, ha, hb => DefEqIn.symm_sound (defeqIn_sound hE hO h hΓ hT hb ha)
  | _, _, _, _, .lam hr hb, hΓ, hT, h₁, h₂ =>
    DefEqIn.lam_sound (red_sound hE hO hr hΓ hT)
      (defeqIn_sound hE hO hb (ctxTyp_cons.2 ⟨(val_lam.1 h₂).1, hΓ⟩)
        (typ_pi.1 (red_typ hE hr hT)).2 (val_lam.1 h₁).2 (val_lam.1 h₂).2)
  | _, _, _, _, .eta hr hb, hΓ, hT, h₁, h₂ =>
    DefEqIn.eta_sound (red_sound hE hO hr hΓ hT)
      (defeqIn_sound hE hO hb (ctxTyp_cons.2 ⟨(val_lam.1 h₁).1, hΓ⟩)
        (typ_pi.1 (red_typ hE hr hT)).2 (val_lam.1 h₁).2 (val_etaApp h₂))

theorem infer_sound [LevelOracle] (hE : EnvShape H env) (hO : OneLaw H m) :
    ∀ {Γ : List Expr} {e T : Expr}, Infer env Γ e T → CtxTyp H Γ → Typ H e → InferSem H m φ Γ e T
  | _, _, _, .bvar h, _, _ => .of_val hE hO (.bvar h) (by simp) (Infer.bvar_sound h)
  | _, _, _, .sort, _, _ => .of_val hE hO .sort (by simp) Infer.sort_sound
  | _, _, _, .const hfind hls, _, _ => .of_val hE hO (.const hfind hls) (by simp) (Infer.const_sound hfind hls)
  | _, _, _, .pi hA hu hB hv, hΓ, hb =>
    have hA' := (typ_pi.1 hb).1
    have hB' := (typ_pi.1 hb).2
    have hΓ' := ctxTyp_cons.2 ⟨hA', hΓ⟩
    (pi_in_stage V H env m φ).1 _ _ _ _ _ (fun h => zero_of_isProp hE hA hu h φ) (fun h => zero_of_isProp hE hB hv h φ)
      (typeSem_of_infer hE hA' hA hu (infer_sound hE hO hA hΓ hA') (red_sound hE hO hu hΓ (infer_typ hE hA hΓ hA')))
      (typeSem_of_infer hE hB' hB hv (infer_sound hE hO hB hΓ' hB')
        (red_sound hE hO hv hΓ' (infer_typ hE hB hΓ' hB')))
  | _, _, _, .lam hA hu hb, hΓ, h => .of_val hE hO (.lam hA hu hb) (by simp) <|
    have hA' := (typ_lam.1 h).1
    have hb' := (typ_lam.1 h).2
    Infer.lam_sound
      (typeSem_of_infer hE hA' hA hu (infer_sound hE hO hA hΓ hA') (red_sound hE hO hu hΓ (infer_typ hE hA hΓ hA')))
      ((infer_sound hE hO hb (ctxTyp_cons.2 ⟨hA', hΓ⟩) (typ_of_val hb')).val hb')
  | _, _, _, .app hf hr ha hd, hΓ, h => .of_val hE hO (.app hf hr ha hd) (by simp) <|
    have hf' := typ_of_val (typ_app.1 h).1
    have ha' := typ_of_val (typ_app.1 h).2
    have htf := infer_typ hE hf hΓ hf'
    Infer.app_sound ((infer_sound hE hO hf hΓ hf').val (typ_app.1 h).1) (red_sound hE hO hr hΓ htf)
      ((infer_sound hE hO ha hΓ ha').val (typ_app.1 h).2)
      (defeq_sound hE hO hd hΓ (infer_typ hE ha hΓ ha') (typ_pi.1 (red_typ hE hr htf)).1)
  | _, _, _, .letE h₁ h₂ hv h₃ hb, hΓ, h => .of_val hE hO (.letE h₁ h₂ hv h₃ hb) (by simp) <|
    have hv' := (typ_letE.1 h).2.1
    have hb' := val_inst hv' _ 0 (typ_letE.1 h).2.2
    Infer.letE_sound ((infer_sound hE hO hv hΓ (typ_of_val hv')).val hv')
      ((infer_sound hE hO hb hΓ (typ_of_val hb')).val hb')

end

/-! ## The theorem -/

/-- **The closed corollary**: a closed term that may stand as a value and that the checker types is a member of its
type, under every model and every variable environment. -/
theorem closed_infer [LevelOracle] (m : EnvModel V env) (φ : Name → Nat) (hE : EnvShape H env) (hO : OneLaw H m) {e T : Expr}
    (h : Infer env [] e T) (hv : Val H e) (ρ : Nat → V) :
    interp m.M φ ρ e ∈ˢ interp m.M φ ρ T :=
  (infer_sound (m := m) (φ := φ) hE hO h ctxTyp_nil (typ_of_val hv)).mem hv ρ (Sat_nil m.M φ ρ)

/-- **"The checker gives `A` a sort"**, for a subject in type position, in the form an installation reads: `A` is a
well-denoted type, a truth value where the sort is zero, and a member of the sort's set if it is a value. -/
theorem type_sound [LevelOracle] (m : EnvModel V env) (φ : Name → Nat) (hE : EnvShape H env) (hO : OneLaw H m) {Γ : List Expr}
    {A S : Expr} {u : Level} (hΓ : CtxTyp H Γ) (hA : Typ H A) (hd : Infer env Γ A S) (hr : Red env Γ S (.sort u)) :
    TypeSem H m φ Γ A u :=
  typeSem_of_infer hE hA hd hr (infer_sound hE hO hd hΓ hA) (red_sound hE hO hr hΓ (infer_typ hE hd hΓ hA))

end ZfStages.Wider
