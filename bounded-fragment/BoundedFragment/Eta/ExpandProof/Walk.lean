/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: some of these lemmas may restate con-leche's, so the tag is the narrower one.)
New in bounded-fragment. Helper lemmas of the proof of `ExpandStatement`: telescopes walked along terms and along values, and the list of projectors. No structure's model here.
-/
import BoundedFragment.ProjField
import BoundedFragment.Eta.ExpandStatement

/-!
# Telescopes along terms and along values

`walkV` is the value a telescope leaves after a list of values. The lemmas say that a telescope with a list of terms substituted into it (`Expr.instChain`) reads, fits and is well denoted as the telescope itself does under the terms' values.
-/

namespace BoundedFragment.ExpandProof
open Fragment BoundedFragment
open BoundedFragment.SetLib

universe u
variable {V : Type u} [SetLib V] {M : Name → List Nat → V} {φ : Name → Nat}

/-- The value of what a telescope leaves after a list of values. -/
noncomputable def walkV (M : Name → List Nat → V) (φ : Name → Nat) : (Nat → V) → Expr → List V → V
  | ρ, e, [] => interp M φ ρ e
  | ρ, .pi _ B, v :: vs => walkV M φ (cons v ρ) B vs
  | _, _, _ :: _ => pt

theorem walkV_nil (ρ : Nat → V) (e : Expr) : walkV M φ ρ e [] = interp M φ ρ e := by cases e <;> rfl

theorem walkV_of_piBodyV : ∀ {vs : List V} {T B : Expr} {ρ ρ' : Nat → V}, piBodyV ρ T vs = some (B, ρ') → walkV M φ ρ T vs = interp M φ ρ' B
  | [], T, B, ρ, ρ', h => by
    simp only [piBodyV_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact walkV_nil _ _
  | v :: vs, .pi A B₀, B, ρ, ρ', h => by
    simp only [piBodyV] at h
    exact walkV_of_piBodyV (vs := vs) h
  | _ :: _, .bvar _, _, _, _, h => by simp [piBodyV] at h
  | _ :: _, .sort _, _, _, _, h => by simp [piBodyV] at h
  | _ :: _, .const _ _, _, _, _, h => by simp [piBodyV] at h
  | _ :: _, .app _ _, _, _, _, h => by simp [piBodyV] at h
  | _ :: _, .lam _ _, _, _, _, h => by simp [piBodyV] at h
  | _ :: _, .letE _ _ _, _, _, _, h => by simp [piBodyV] at h

theorem walkV_mkPis {Γ : List Expr} {vs : List V} {b : Expr} {ρ : Nat → V} (h : vs.length = Γ.length) :
    walkV M φ ρ (Expr.mkPis Γ b) vs = interp M φ (consList vs.reverse ρ) b :=
  walkV_of_piBodyV (piBodyV_mkPis h)

theorem walkV_inst (a : Expr) : ∀ (vs : List V) (e : Expr) (k : Nat) (ρ : Nat → V), e.hasPis vs.length = true →
    walkV M φ ρ (e.inst a k) vs = walkV M φ (instE k (interp M φ (shiftE k 0 ρ) a) ρ) e vs
  | [], e, k, ρ, _ => by rw [walkV_nil, walkV_nil, interp_inst]
  | v :: vs, .pi A B, k, ρ, h => by
    have := walkV_inst a vs B (k + 1) (cons v ρ) (by simpa using h)
    rw [shiftE_succ_cons, ← cons_instE] at this
    exact this
  | _ :: _, .bvar _, _, _, h => by simp [Expr.hasPis] at h
  | _ :: _, .sort _, _, _, h => by simp [Expr.hasPis] at h
  | _ :: _, .const _ _, _, _, h => by simp [Expr.hasPis] at h
  | _ :: _, .app _ _, _, _, h => by simp [Expr.hasPis] at h
  | _ :: _, .lam _ _, _, _, h => by simp [Expr.hasPis] at h
  | _ :: _, .letE _ _ _, _, _, h => by simp [Expr.hasPis] at h

theorem walkV_instL (ps : List Name) (ls : List Level) : ∀ (vs : List V) (e : Expr) (ρ : Nat → V),
    walkV M φ ρ (e.instL ps ls) vs = walkV M (Level.substVal φ ps ls) ρ e vs
  | [], e, ρ => by rw [walkV_nil, walkV_nil, interp_instL]
  | v :: vs, .pi A B, ρ => walkV_instL ps ls vs B (cons v ρ)
  | _ :: _, .bvar _, _ => rfl
  | _ :: _, .sort _, _ => rfl
  | _ :: _, .const _ _, _ => rfl
  | _ :: _, .app _ _, _ => rfl
  | _ :: _, .lam _ _, _ => rfl
  | _ :: _, .letE _ _ _, _ => rfl

/-- The environment of a substitution under the arguments that follow it. -/
theorem instE_args (ρ : Nat → V) (a : Expr) (as : List Expr) :
    instE as.length (interp M φ (shiftE as.length 0 (consList (as.map (interp M φ ρ)).reverse ρ)) a) (consList (as.map (interp M φ ρ)).reverse ρ) =
      consList ((a :: as).map (interp M φ ρ)).reverse ρ := by
  have hlen : (as.map (interp M φ ρ)).reverse.length = as.length := by simp
  rw [← hlen, shiftE_consList, instE_consList]
  simp [consList_append]

theorem hasPis_instChain (N : Nat) : ∀ (as : List Expr) (e : Expr), e.hasPis N = true → (Expr.instChain e as).hasPis N = true
  | [], _, h => h
  | a :: as, e, h => by rw [Expr.instChain_cons]; exact hasPis_instChain N as _ (Expr.hasPis_inst a e _ _ h)

theorem teleFitV_instChain (ρ : Nat → V) (vs : List V) : ∀ (as : List Expr) (e : Expr), e.hasPis vs.length = true →
    (TeleFitV M φ ρ (Expr.instChain e as) vs ↔ TeleFitV M φ (consList (as.map (interp M φ ρ)).reverse ρ) e vs)
  | [], _, _ => Iff.rfl
  | a :: as, e, h => by
    rw [Expr.instChain_cons, teleFitV_instChain ρ vs as _ (Expr.hasPis_inst a e _ _ h), teleFitV_inst M φ a vs e _ _ h, instE_args]

theorem walkV_instChain (ρ : Nat → V) (vs : List V) : ∀ (as : List Expr) (e : Expr), e.hasPis vs.length = true →
    walkV M φ ρ (Expr.instChain e as) vs = walkV M φ (consList (as.map (interp M φ ρ)).reverse ρ) e vs
  | [], _, _ => rfl
  | a :: as, e, h => by
    rw [Expr.instChain_cons, walkV_instChain ρ vs as _ (Expr.hasPis_inst a e _ _ h), walkV_inst a vs e _ _ h, instE_args]

theorem wd_instChain (ρ : Nat → V) : ∀ (as : List Expr) (e : Expr), (∀ a ∈ as, WellDenoted M φ ρ a) →
    (WellDenoted M φ ρ (Expr.instChain e as) ↔ WellDenoted M φ (consList (as.map (interp M φ ρ)).reverse ρ) e)
  | [], _, _ => Iff.rfl
  | a :: as, e, h => by
    have hlen : (as.map (interp M φ ρ)).reverse.length = as.length := by simp
    rw [Expr.instChain_cons, wd_instChain ρ as _ (fun b hb => h b (List.mem_cons_of_mem a hb)),
      WellDenoted_inst M φ e a _ _ (by rw [← hlen, shiftE_consList]; exact h a List.mem_cons_self), instE_args]

/-- A shorter list of values fits where a longer one does. -/
theorem teleFitV_prefix : ∀ {vs ws : List V} {T : Expr} {ρ : Nat → V}, TeleFitV M φ ρ T (vs ++ ws) → TeleFitV M φ ρ T vs
  | [], _, _, _, _ => TeleFitV_nil _ _ _ _
  | _ :: _, _, .pi _ _, _, h => ⟨h.1, teleFitV_prefix h.2⟩
  | _ :: _, _, .bvar _, _, h => h.elim
  | _ :: _, _, .sort _, _, h => h.elim
  | _ :: _, _, .const _ _, _, h => h.elim
  | _ :: _, _, .app _ _, _, h => h.elim
  | _ :: _, _, .lam _ _, _, h => h.elim
  | _ :: _, _, .letE _ _ _, _, h => h.elim

/-- A telescope in scope reads alike under valuations that agree on its level parameters, in environments that agree on its variables. -/
theorem teleFitV_scoped {φ' : Name → Nat} {ps : List Name} (hφ : ∀ n ∈ ps, φ n = φ' n) :
    ∀ (vs : List V) (T : Expr) (k : Nat) (ρ ρ' : Nat → V), T.closedAt k = true → T.lparamsIn ps = true →
      (∀ i, i < k → ρ i = ρ' i) → (TeleFitV M φ ρ T vs ↔ TeleFitV M φ' ρ' T vs)
  | [], _, _, _, _, _, _, _ => ⟨fun _ => TeleFitV_nil _ _ _ _, fun _ => TeleFitV_nil _ _ _ _⟩
  | v :: vs, .pi A B, k, ρ, ρ', hc, hl, hρ => by
    simp only [Expr.closedAt_pi, Bool.and_eq_true] at hc
    simp only [Expr.lparamsIn_pi, Bool.and_eq_true] at hl
    rw [TeleFitV_pi_cons, TeleFitV_pi_cons, BoundedFragment.interp_closedAt hc.1 hρ, BoundedFragment.interp_lparams hl.1 hφ]
    refine and_congr Iff.rfl (teleFitV_scoped hφ vs B (k + 1) _ _ hc.2 hl.2 fun i hi => ?_)
    cases i with
    | zero => rfl
    | succ i => exact hρ i (by omega)
  | _ :: _, .bvar _, _, _, _, _, _, _ => Iff.rfl
  | _ :: _, .sort _, _, _, _, _, _, _ => Iff.rfl
  | _ :: _, .const _ _, _, _, _, _, _, _ => Iff.rfl
  | _ :: _, .app _ _, _, _, _, _, _, _ => Iff.rfl
  | _ :: _, .lam _ _, _, _, _, _, _, _ => Iff.rfl
  | _ :: _, .letE _ _ _, _, _, _, _, _, _ => Iff.rfl

/-! ## Residuals and first domains -/

theorem hasPis_le : ∀ (n k : Nat) (e : Expr), e.hasPis (n + k) = true → e.hasPis n = true
  | 0, _, e, _ => Expr.hasPis_zero e
  | n + 1, k, e, h => by
    rw [Nat.add_right_comm] at h
    cases e with
    | pi A B => exact hasPis_le n k B h
    | _ => simp [Expr.hasPis] at h

theorem piResidual_isSome : ∀ (as : List Expr) (T : Expr), T.hasPis as.length = true → ∃ R, Expr.piResidual T as = some R
  | [], T, _ => ⟨T, rfl⟩
  | a :: as, .pi A B, h => piResidual_isSome as (B.inst a) (Expr.hasPis_inst a B 0 _ (by simpa using h))
  | _ :: _, .bvar _, h => by simp [Expr.hasPis] at h
  | _ :: _, .sort _, h => by simp [Expr.hasPis] at h
  | _ :: _, .const _ _, h => by simp [Expr.hasPis] at h
  | _ :: _, .app _ _, h => by simp [Expr.hasPis] at h
  | _ :: _, .lam _ _, h => by simp [Expr.hasPis] at h
  | _ :: _, .letE _ _ _, h => by simp [Expr.hasPis] at h

theorem domOf_instChain : ∀ (as : List Expr) (A B : Expr), Struct.domOf (some (Expr.instChain (.pi A B) as)) = Expr.instChain A as
  | [], _, _ => rfl
  | a :: as, A, B => by rw [Expr.instChain_cons, Expr.inst_pi, domOf_instChain as, Expr.instChain_cons]

/-- What a telescope leaves after values, on terms: its first domain is the body's, with the terms put in. -/
theorem domOf_piResidual {T A B : Expr} {as : List Expr} {ρ ρ' : Nat → V} (hp : T.hasPis as.length = true)
    (h : piBodyV ρ T (as.map (interp M φ ρ)) = some (.pi A B, ρ')) : Struct.domOf (Expr.piResidual T as) = Expr.instChain A as := by
  obtain ⟨R, hR⟩ := piResidual_isSome as T hp
  rw [hR, piResidual_of_piBodyV M φ ρ hR h, domOf_instChain]

/-- **The value that fits next lies in the first domain of what is left.** -/
theorem mem_domOf {T : Expr} {as : List Expr} {ρ : Nat → V} {v : V} (hp : T.hasPis as.length = true)
    (h : TeleFitV M φ ρ T (as.map (interp M φ ρ) ++ [v])) : v ∈ˢ interp M φ ρ (Struct.domOf (Expr.piResidual T as)) := by
  obtain ⟨A, B, ρ', hb, -, hv⟩ := teleFitV_snoc M φ h
  rw [domOf_piResidual hp hb, interp_instChain, ← piBodyV_env hb]
  exact hv

theorem mkPis_doms : ∀ (N : Nat) (e : Expr), e.hasPis N = true → (Struct.doms N e).length = N ∧ ∃ b, e = Expr.mkPis (Struct.doms N e).reverse b
  | 0, e, _ => ⟨rfl, e, rfl⟩
  | N + 1, .pi A B, h => by
    obtain ⟨hl, b, hb⟩ := mkPis_doms N B (by simpa using h)
    refine ⟨by simp [Struct.doms, hl], b, ?_⟩
    rw [Struct.doms, List.reverse_cons, Expr.mkPis_append, ← hb]
    rfl
  | _ + 1, .bvar _, h => by simp [Expr.hasPis] at h
  | _ + 1, .sort _, h => by simp [Expr.hasPis] at h
  | _ + 1, .const _ _, h => by simp [Expr.hasPis] at h
  | _ + 1, .app _ _, h => by simp [Expr.hasPis] at h
  | _ + 1, .lam _ _, h => by simp [Expr.hasPis] at h
  | _ + 1, .letE _ _ _, h => by simp [Expr.hasPis] at h

/-! ## Lifting a projector -/

theorem liftN_mkAppN (n k : Nat) : ∀ (as : List Expr) (f : Expr), (Expr.mkAppN f as).liftN n k = Expr.mkAppN (f.liftN n k) (as.map (Expr.liftN n · k))
  | [], _ => rfl
  | a :: as, f => by rw [Expr.mkAppN_cons, liftN_mkAppN n k as, List.map_cons, Expr.mkAppN_cons, Expr.liftN_app]

theorem liftN_pick (n i : Nat) : ∀ (bs : List Expr) (k : Nat), i < bs.length + k →
    ∃ bs' : List Expr, bs'.length = bs.length ∧ (bs.foldr Expr.lam (.bvar i)).liftN n k = bs'.foldr Expr.lam (.bvar i)
  | [], k, h => ⟨[], rfl, by simp at h; simp [h]⟩
  | b :: bs, k, h => by
    obtain ⟨bs', hl, he⟩ := liftN_pick n i bs (k + 1) (by simp at h; omega)
    exact ⟨b.liftN n k :: bs', by simp [hl], by rw [List.foldr_cons, Expr.liftN_lam, he, List.foldr_cons]⟩

/-! ## The list of projectors -/

section Projectors
variable (S : IndSpec) (c : CtorSpec) (ls : List Level) (ps : List Expr)

theorem projectorsFrom_length : ∀ (us : List Level) (done : List Expr), (Struct.projectorsFrom S c ls ps us done).length = done.length + us.length
  | [], _ => rfl
  | u :: us, done => by rw [Struct.projectorsFrom, projectorsFrom_length us]; simp; omega

theorem projectorsFrom_prefix : ∀ (us : List Level) (done : List Expr), ∃ rest, Struct.projectorsFrom S c ls ps us done = done ++ rest
  | [], done => ⟨[], by simp [Struct.projectorsFrom]⟩
  | u :: us, done => by
    obtain ⟨rest, h⟩ := projectorsFrom_prefix us (done ++ [Struct.projector S c ls ps u done])
    exact ⟨Struct.projector S c ls ps u done :: rest, by rw [Struct.projectorsFrom, h]; simp⟩

/-- Entry `k` is the projector at the first `k` entries. -/
theorem projectorsFrom_get : ∀ (us : List Level) (done : List Expr) (k : Nat) (u : Level), us[k]? = some u →
    (Struct.projectorsFrom S c ls ps us done)[done.length + k]? =
      some (Struct.projector S c ls ps u ((Struct.projectorsFrom S c ls ps us done).take (done.length + k)))
  | [], _, _, _, h => by simp at h
  | u :: us, done, 0, u', h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    obtain ⟨rest, hr⟩ := projectorsFrom_prefix S c ls ps us (done ++ [Struct.projector S c ls ps u done])
    rw [Struct.projectorsFrom, hr]
    simp
  | u :: us, done, k + 1, u', h => by
    have := projectorsFrom_get us (done ++ [Struct.projector S c ls ps u done]) k u' (by simpa using h)
    rw [List.length_append, List.length_singleton, show done.length + 1 + k = done.length + (k + 1) by omega] at this
    exact this

theorem projectors_length (us : List Level) : (Struct.projectors S c ls ps us).length = us.length := by
  rw [Struct.projectors, projectorsFrom_length]; simp

theorem projectors_get {us : List Level} {k : Nat} {u : Level} (h : us[k]? = some u) :
    (Struct.projectors S c ls ps us)[k]? = some (Struct.projector S c ls ps u ((Struct.projectors S c ls ps us).take k)) := by
  have := projectorsFrom_get S c ls ps us [] k u h
  simpa [Struct.projectors] using this

end Projectors

end BoundedFragment.ExpandProof
