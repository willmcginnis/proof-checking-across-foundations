/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only.) Adapted from bounded-fragment's own BoundedFragment/Below.lean (section "Inversions, preservation and the kill lemmas") and from the section `BelowAtRules` of BoundedFragment/Sound.lean, a file copied from
con-leche (github.com/leanprover/con-leche), Sound.lean of its proof fragment at commit 4d3983423b57b7aa127118e1677517e5b40b959e, Apache License 2.0, a copy in bounded-fragment/LICENSE-con-leche. MODIFIED: about the relations with
structure eta (Eta/Rules.lean); the case `etaStruct` is new, and so is the section before the inversions; `red_below` asks for a context within the bound and is proved together with `infer_belowTy`.
Parts of this file restate con-leche's text.
New in bounded-fragment. No model occurs in this file.
-/
import BoundedFragment.Eta.SoundStatement

/-!
# The rules with structure eta stay within the bound

For an environment within the bound (`EnvBelow`) whose covered level values hold a structure's constructor and recursor where they hold the structure (`BlocksCovered`), and given `ProjectorsBelowStatement`:

* **`red_below`**, **`red_belowTy`**: reduction by the rules with structure eta keeps `Below` and `BelowTy`, in a context within the bound;
* **`infer_belowTy`**: the type inferred for a `Below` term, in a context within the bound, is `BelowTy`.

(con-leche's rules need no condition on the context for the first; `etaStruct` does, since the type that it names comes from `t`'s inferred type.)

Beside them the inversions (`red_sort_inv`, `red_pi_inv`, `infer_sort_inv`, `infer_pi_inv`): a sort or a `Π` still does not reduce. `etaStruct` cannot start at one, since its type is a sort, and a sort does not reduce to `S.{ls} ps`.
-/

namespace BoundedFragment.Eta
open Fragment
open BoundedFragment.Struct (typeAt fieldTypes fieldOfVar projector projectors projectorsFrom expand)

/-! ## The new rule's terms -/

section Terms

variable {env : Env} {adm : Name → List Nat → Prop} {N : Nat} {φ : Name → Nat}
  {S : IndSpec} {c : CtorSpec} {ls : List Level} {ps : List Expr} {us : List Level}

/-- The end of a `Below` telescope is `Below`. -/
theorem below_of_mkPis : ∀ (Γ : List Expr) (b : Expr), Below adm N φ (Expr.mkPis Γ b) → Below adm N φ b
  | [], _, h => h
  | A :: Γ, b, h => (below_pi.1 (below_of_mkPis Γ (.pi A b) h)).2

/-- Where `S.{ls} ps` is within the bound, `S`'s own sort is below it. -/
theorem sort_lt_of_typeAt (hE : EnvBelow adm N env) (hS : IsStructure env S c) (hls : ls.length = S.lparams.length)
    (h : Below adm N φ (typeAt S ls ps)) : Level.eval φ (S.sort.subst S.lparams ls) < N := by
  have h1 : Below adm N φ (S.indType.instL S.lparams ls) := type_below_of_find hE hS.type hls (adm_of_spine h)
  have h2 := below_sort.1 (below_of_mkPis _ _ ((below_instL _ _ _).1 h1))
  rwa [← Level.eval_subst] at h2

/-- The list of projectors begins with the ones already there, and each later one is `projector` at the ones before it. -/
theorem projectorsFrom_spec : ∀ (us : List Level) (done : List Expr), (projectorsFrom S c ls ps us done).take done.length = done ∧
    ∀ (k : Nat) (u : Level), us[k]? = some u →
      projector S c ls ps u ((projectorsFrom S c ls ps us done).take (done.length + k)) ∈ projectorsFrom S c ls ps us done
  | [], done => ⟨by simp [projectorsFrom], fun k u h => by simp at h⟩
  | v :: us, done => by
    obtain ⟨h1, h2⟩ := projectorsFrom_spec us (done ++ [projector S c ls ps v done])
    have h0 : (projectorsFrom S c ls ps (v :: us) done).take done.length = done := by
      have := congrArg (List.take done.length) h1
      rw [List.take_take] at this
      simpa [projectorsFrom] using this
    refine ⟨h0, fun k u h => ?_⟩
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      rw [Nat.add_zero, h0]
      have hm : projector S c ls ps v done ∈
          (projectorsFrom S c ls ps us (done ++ [projector S c ls ps v done])).take (done ++ [projector S c ls ps v done]).length := by
        rw [h1]; simp
      exact List.mem_of_mem_take hm
    | succ k =>
      have := h2 k u (by simpa using h)
      simpa [projectorsFrom, Nat.add_assoc, Nat.add_comm 1 k] using this

/-- The type of a field stands in its projector's motive. -/
theorem fieldType_below (h : ∀ q ∈ projectors S c ls ps us, Below adm N φ q) :
    ∀ F ∈ fieldTypes S c ls ps us, Below adm N φ F := by
  intro F hF
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hF
  have hk' : us[k]? = some (us[k]'(List.mem_range.1 hk)) := List.getElem?_eq_getElem _
  have hm := (projectorsFrom_spec (S := S) (c := c) (ls := ls) (ps := ps) us []).2 k _ hk'
  rw [List.length_nil, Nat.zero_add] at hm
  have := h _ hm
  exact (below_lam.1 (((below_mkAppN _ _).1 this).2 _ (List.mem_append_right _ (List.mem_cons_self ..)))).2

/-- The tests on the levels, at `φ`: each field's sort is at most the structure's. -/
theorem levels_le [LevelOracle] (h : ∀ u ∈ us, LevelOracle.le u (S.sort.subst S.lparams ls) = true) :
    ∀ u ∈ us, Level.eval φ u ≤ Level.eval φ (S.sort.subst S.lparams ls) := fun u hu => (LevelOracle.le_iff _ _).1 (h u hu) φ

/-- The tests on the levels, at `φ`: the recursor goes into every sort, or every field is a proposition. -/
theorem levels_large [LevelOracle] (h : S.large = true ∨ ∀ u ∈ us, LevelOracle.eq u .zero = true) :
    S.large = true ∨ ∀ u ∈ us, Level.eval φ u = 0 := h.imp_right fun h u hu => (LevelOracle.eq_iff _ _).1 (h u hu) φ

/-- **The projectors that `etaStruct` names are within the bound** where the type is: `ProjectorsBelowStatement` at the rule's own tests. -/
theorem projectors_below [LevelOracle] (hP : ProjectorsBelowStatement) (hE : EnvBelow adm N env) (hC : BlocksCovered adm N env)
    (hS : IsStructure env S c) (hls : ls.length = S.lparams.length) (hps : ps.length = S.nP) (hus : us.length = c.fields.length)
    (hle : ∀ u ∈ us, LevelOracle.le u (S.sort.subst S.lparams ls) = true) (hlarge : S.large = true ∨ ∀ u ∈ us, LevelOracle.eq u .zero = true)
    (hT : Below adm N φ (typeAt S ls ps)) : ∀ q ∈ projectors S c ls ps us, Below adm N φ q :=
  hP adm N env hE hC S c hS φ ls ps us hls hps hus hT (levels_le hle) (levels_large hlarge)

/-- **The term that `etaStruct` gives is within the bound** where `t`, its type and the projectors are. -/
theorem expand_below (hC : BlocksCovered adm N env) (hS : IsStructure env S c) (hT : Below adm N φ (typeAt S ls ps))
    (hq : ∀ q ∈ projectors S c ls ps us, Below adm N φ q) {t : Expr} (ht : Below adm N φ t) :
    Below adm N φ (expand S c ls ps us t) := by
  refine (below_mkAppN _ _).2 ⟨below_const.2 ((hC S hS.type _ (adm_of_spine hT)).1 c (by simp [hS.ctors])),
    forall_mem_append (args_below_of_spine hT) fun a ha => ?_⟩
  obtain ⟨q, hq', rfl⟩ := List.mem_map.1 ha
  exact below_app.2 ⟨hq q hq', ht⟩

end Terms

/-! ## Inversions -/

section Judgments

variable [LevelOracle] {env : Env} {adm : Name → List Nat → Prop} {N : Nat} {φ : Name → Nat}

/-- The type inferred for a sort is the next sort. -/
theorem infer_sort_inv {Γ : List Expr} {u : Level} {T : Expr} (h : Infer env Γ (.sort u) T) :
    T = .sort (.succ u) := by
  cases h
  rfl

/-- The full inversion of `Infer.pi`. -/
theorem infer_pi_inv {Γ : List Expr} {A B T : Expr} (h : Infer env Γ (.pi A B) T) :
    ∃ s t u v, T = .sort (.imax u v) ∧ Infer env Γ A s ∧ Red env Γ s (.sort u) ∧
      Infer env (A :: Γ) B t ∧ Red env (A :: Γ) t (.sort v) := by
  cases h with
  | pi hA hu hB hv => exact ⟨_, _, _, _, rfl, hA, hu, hB, hv⟩

/-- A reduction from a sort stays at that sort (general form). In the new case the sort's type is a sort, which by induction does not reduce to `S.{ls} ps`. -/
theorem red_sort_inv_aux : ∀ {Γ : List Expr} {e e' : Expr}, Red env Γ e e' →
    ∀ u, e = .sort u → e' = .sort u
  | _, _, _, .refl => fun _ h => h
  | _, _, _, .trans h₁ h₂ => fun u h => red_sort_inv_aux h₂ u (red_sort_inv_aux h₁ u h)
  | _, _, _, .appFn _ => fun _ h => by cases h
  | _, _, _, .beta => fun _ h => by cases h
  | _, _, _, .zeta => fun _ h => by cases h
  | _, _, _, .delta .. => fun _ h => by cases h
  | _, _, _, .iota .. => fun u h => (mkAppN_const_ne_sort _ _ _ u h).elim
  | _, _, _, .iotaProp .. => fun u h => (mkAppN_const_ne_sort _ _ _ u h).elim
  | _, _, _, .iotaNested .. => fun u h => (mkAppN_const_ne_sort _ _ _ u h).elim
  | _, _, _, .iotaSlot .. => fun u h => (mkAppN_const_ne_sort _ _ _ u h).elim
  | _, _, _, .iotaNestedSlot .. => fun u h => (mkAppN_const_ne_sort _ _ _ u h).elim
  | _, _, _, .iotaStrict .. => fun u h => (mkAppN_const_ne_sort _ _ _ u h).elim
  | _, _, _, .iotaNestedStrict .. => fun u h => (mkAppN_const_ne_sort _ _ _ u h).elim
  | _, _, _, .iotaK .. => fun u h => (mkAppN_const_ne_sort _ _ _ u h).elim
  | _, _, _, .etaStruct _ _ _ _ _ _ _ _ hI hR _ _ _ => fun u h =>
    (mkAppN_const_ne_sort _ _ _ _ (red_sort_inv_aux hR (.succ u) (infer_sort_inv (h ▸ hI)))).elim

/-- **A sort does not reduce.** -/
theorem red_sort_inv {Γ : List Expr} {u : Level} {e : Expr} (h : Red env Γ (.sort u) e) :
    e = .sort u :=
  red_sort_inv_aux h u rfl

/-- A type that is a sort does not reduce to `S.{ls} ps`, so `etaStruct` does not start at a term of such a type. -/
theorem not_typeAt_of_sort {Γ : List Expr} {tt : Expr} {S : IndSpec} {ls : List Level} {ps : List Expr} (hT : ∃ w, tt = .sort w)
    (hR : Red env Γ tt (typeAt S ls ps)) : False := by
  obtain ⟨w, rfl⟩ := hT
  exact mkAppN_const_ne_sort _ _ _ _ (red_sort_inv hR)

/-- A reduction from a `Π` stays at that `Π` (general form). -/
theorem red_pi_inv_aux : ∀ {Γ : List Expr} {e e' : Expr}, Red env Γ e e' →
    ∀ A B, e = .pi A B → e' = .pi A B
  | _, _, _, .refl => fun _ _ h => h
  | _, _, _, .trans h₁ h₂ => fun A B h => red_pi_inv_aux h₂ A B (red_pi_inv_aux h₁ A B h)
  | _, _, _, .appFn _ => fun _ _ h => by cases h
  | _, _, _, .beta => fun _ _ h => by cases h
  | _, _, _, .zeta => fun _ _ h => by cases h
  | _, _, _, .delta .. => fun _ _ h => by cases h
  | _, _, _, .iota .. => fun A B h => (mkAppN_const_ne_pi _ _ _ A B h).elim
  | _, _, _, .iotaProp .. => fun A B h => (mkAppN_const_ne_pi _ _ _ A B h).elim
  | _, _, _, .iotaNested .. => fun A B h => (mkAppN_const_ne_pi _ _ _ A B h).elim
  | _, _, _, .iotaSlot .. => fun A B h => (mkAppN_const_ne_pi _ _ _ A B h).elim
  | _, _, _, .iotaNestedSlot .. => fun A B h => (mkAppN_const_ne_pi _ _ _ A B h).elim
  | _, _, _, .iotaStrict .. => fun A B h => (mkAppN_const_ne_pi _ _ _ A B h).elim
  | _, _, _, .iotaNestedStrict .. => fun A B h => (mkAppN_const_ne_pi _ _ _ A B h).elim
  | _, _, _, .iotaK .. => fun A B h => (mkAppN_const_ne_pi _ _ _ A B h).elim
  | _, _, _, .etaStruct _ _ _ _ _ _ _ _ hI hR _ _ _ => fun A B h => by
    subst h
    obtain ⟨_, _, _, _, hT, -⟩ := infer_pi_inv hI
    exact (not_typeAt_of_sort ⟨_, hT⟩ hR).elim

/-- **A `Π` does not reduce.** -/
theorem red_pi_inv {Γ : List Expr} {A B e : Expr} (h : Red env Γ (.pi A B) e) : e = .pi A B :=
  red_pi_inv_aux h A B rfl

/-! ## Reduction and inference stay within the bound -/

/-- A step that keeps `Below` keeps `BelowTy`: a sort or a `Π` does not reduce, anything else is `Below`. -/
theorem belowTy_of_step {Γ : List Expr} {e e' : Expr} (h : Red env Γ e e') (hk : Below adm N φ e → Below adm N φ e')
    (hb : BelowTy adm N φ e) : BelowTy adm N φ e' := by
  cases e with
  | sort u => rw [red_sort_inv h]; exact hb
  | pi A B => rw [red_pi_inv h]; exact hb
  | bvar _ => exact belowTy_of_below (hk hb)
  | const _ _ => exact belowTy_of_below (hk hb)
  | app _ _ => exact belowTy_of_below (hk hb)
  | lam _ _ => exact belowTy_of_below (hk hb)
  | letE _ _ _ => exact belowTy_of_below (hk hb)

mutual

/-- **Reduction by the rules with structure eta stays within the bound**: in a context within it, a `Below` term reduces to `Below` terms alone. -/
theorem red_below (hP : ProjectorsBelowStatement) (hE : EnvBelow adm N env) (hC : BlocksCovered adm N env) :
    ∀ {Γ : List Expr} {e e' : Expr}, Red env Γ e e' → CtxBelow adm N φ Γ → Below adm N φ e → Below adm N φ e'
  | _, _, _, .refl => fun _ h => h
  | _, _, _, .trans h₁ h₂ => fun hΓ h => red_below hP hE hC h₂ hΓ (red_below hP hE hC h₁ hΓ h)
  | _, _, _, .appFn h => fun hΓ hb =>
    below_app.2 ⟨red_below hP hE hC h hΓ (below_app.1 hb).1, (below_app.1 hb).2⟩
  | _, _, _, .beta => fun _ hb =>
    below_inst (below_app.1 hb).2 _ 0 (below_lam.1 (below_app.1 hb).1).2
  | _, _, _, .zeta => fun _ hb =>
    below_inst (below_letE.1 hb).2.1 _ 0 (below_letE.1 hb).2.2
  | _, _, _, .delta hfind hv hls => fun _ hb => value_below_of_find hE hfind hv hls (below_const.1 hb)
  | _, _, _, .iota hfind hkind hus _ _ hmaj hmeq hrl .. => fun hΓ hb =>
    iota_reduct_below hE hfind hkind hus hrl hb (margs_below_of_major hmeq (red_below hP hE hC hmaj hΓ
      (getD_of_forall (P := Below adm N φ) ((below_mkAppN _ _).1 hb).2 (below_bvar.2 trivial) _))) _ _
  | _, _, _, .iotaProp hfind hkind hus _ _ hmaj hmeq hrl .. => fun hΓ hb =>
    iota_reduct_below hE hfind hkind hus hrl hb (margs_below_of_major hmeq (red_below hP hE hC hmaj hΓ
      (getD_of_forall (P := Below adm N φ) ((below_mkAppN _ _).1 hb).2 (below_bvar.2 trivial) _))) _ _
  | _, _, _, .iotaNested hfind hkind hus _ _ hmaj hmeq hrl .. => fun hΓ hb =>
    iota_reduct_below hE hfind hkind hus hrl hb (margs_below_of_major hmeq (red_below hP hE hC hmaj hΓ
      (getD_of_forall (P := Below adm N φ) ((below_mkAppN _ _).1 hb).2 (below_bvar.2 trivial) _))) _ _
  | _, _, _, .iotaSlot hfind hkind hus _ _ hmaj hmeq hrl .. => fun hΓ hb =>
    iota_reduct_below hE hfind hkind hus hrl hb (margs_below_of_major hmeq (red_below hP hE hC hmaj hΓ
      (getD_of_forall (P := Below adm N φ) ((below_mkAppN _ _).1 hb).2 (below_bvar.2 trivial) _))) _ _
  | _, _, _, .iotaNestedSlot hfind hkind hus _ _ hmaj hmeq hrl .. => fun hΓ hb =>
    iota_reduct_below hE hfind hkind hus hrl hb (margs_below_of_major hmeq (red_below hP hE hC hmaj hΓ
      (getD_of_forall (P := Below adm N φ) ((below_mkAppN _ _).1 hb).2 (below_bvar.2 trivial) _))) _ _
  | _, _, _, .iotaStrict hfind hkind hus _ _ hmaj hmeq hrl .. => fun hΓ hb =>
    iota_reduct_below hE hfind hkind hus hrl hb (margs_below_of_major hmeq (red_below hP hE hC hmaj hΓ
      (getD_of_forall (P := Below adm N φ) ((below_mkAppN _ _).1 hb).2 (below_bvar.2 trivial) _))) _ _
  | _, _, _, .iotaNestedStrict hfind hkind hus _ _ hmaj hmeq hrl .. => fun hΓ hb =>
    iota_reduct_below hE hfind hkind hus hrl hb (margs_below_of_major hmeq (red_below hP hE hC hmaj hΓ
      (getD_of_forall (P := Below adm N φ) ((below_mkAppN _ _).1 hb).2 (below_bvar.2 trivial) _))) _ _
  | _, _, _, .iotaK hfind hkind hus _ _ hrl .. => fun _ hb =>
    iotaK_reduct_below hE hfind hkind hus hrl hb _
  | _, _, _, .etaStruct hS _ hls hps hus _ hle hlarge hI hR _ _ _ => fun hΓ hb =>
    have hT := below_of_belowTy_spine (belowTy_of_step hR (red_below hP hE hC hR hΓ) (infer_belowTy hP hE hC hI hΓ hb))
    expand_below hC hS hT (projectors_below hP hE hC hS hls hps hus hle hlarge hT) hb

/-- **Inference by the rules with structure eta stays within the bound**: from a `Below` term in a context within it comes a `BelowTy` type. -/
theorem infer_belowTy (hP : ProjectorsBelowStatement) (hE : EnvBelow adm N env) (hC : BlocksCovered adm N env) :
    ∀ {Γ : List Expr} {e T : Expr}, Infer env Γ e T → CtxBelow adm N φ Γ → Below adm N φ e → BelowTy adm N φ T
  | _, _, _, .bvar h => fun hΓ _ =>
    belowTy_of_below ((below_liftN _ _ 0).2 (below_of_ctxBelow hΓ h))
  | _, _, _, .sort => fun _ hb => by
    rw [belowTy_sort, Level.eval_succ]
    exact below_sort.1 hb
  | _, _, _, .const hfind hls => fun _ hb =>
    belowTy_of_below (type_below_of_find hE hfind hls (below_const.1 hb))
  | _, _, _, .pi hA hu hB hv => fun hΓ hb => by
    have hΓ' := ctxBelow_cons.2 ⟨(below_pi.1 hb).1, hΓ⟩
    have hs := infer_belowTy hP hE hC hA hΓ (below_pi.1 hb).1
    have hu' := belowTy_sort.1 (belowTy_of_step hu (red_below hP hE hC hu hΓ) hs)
    have ht := infer_belowTy hP hE hC hB hΓ' (below_pi.1 hb).2
    have hv' := belowTy_sort.1 (belowTy_of_step hv (red_below hP hE hC hv hΓ') ht)
    rw [belowTy_sort, Level.eval_imax]
    exact imaxNat_le hu' hv'
  | _, _, _, .lam _ _ hb => fun hΓ h =>
    belowTy_pi.2 ⟨(below_lam.1 h).1,
      infer_belowTy hP hE hC hb (ctxBelow_cons.2 ⟨(below_lam.1 h).1, hΓ⟩) (below_lam.1 h).2⟩
  | _, _, _, .app hf hr _ _ => fun hΓ hb =>
    belowTy_inst (below_app.1 hb).2 _ 0
      (belowTy_pi.1 (belowTy_of_step hr (red_below hP hE hC hr hΓ) (infer_belowTy hP hE hC hf hΓ (below_app.1 hb).1))).2
  | _, _, _, .letE _ _ _ _ hb => fun hΓ h =>
    infer_belowTy hP hE hC hb hΓ (below_inst (below_letE.1 h).2.1 _ 0 (below_letE.1 h).2.2)

end

/-- **Reduction by the rules with structure eta keeps `BelowTy`**, in a context within the bound. -/
theorem red_belowTy (hP : ProjectorsBelowStatement) (hE : EnvBelow adm N env) (hC : BlocksCovered adm N env)
    {Γ : List Expr} {e e' : Expr} (h : Red env Γ e e') (hΓ : CtxBelow adm N φ Γ) (hb : BelowTy adm N φ e) : BelowTy adm N φ e' :=
  belowTy_of_step h (red_below hP hE hC h hΓ) hb

/-- **Where `etaStruct` applies to a `Below` term, the type that it names is `Below`.** -/
theorem typeAt_below (hP : ProjectorsBelowStatement) (hE : EnvBelow adm N env) (hC : BlocksCovered adm N env)
    {Γ : List Expr} {t tt : Expr} {S : IndSpec} {ls : List Level} {ps : List Expr} (hI : Infer env Γ t tt)
    (hR : Red env Γ tt (typeAt S ls ps)) (hΓ : CtxBelow adm N φ Γ) (hb : Below adm N φ t) : Below adm N φ (typeAt S ls ps) :=
  below_of_belowTy_spine (red_belowTy hP hE hC hR hΓ (infer_belowTy hP hE hC hI hΓ hb))

/-! ## The kill lemmas -/

/-- A term that is `BelowTy` but not `Below` has a sort for its type. -/
theorem infer_sort_of_not_below {Γ : List Expr} {b tb : Expr} (hT : BelowTy adm N φ b)
    (hn : ¬ Below adm N φ b) (hI : Infer env Γ b tb) : ∃ w, tb = .sort w := by
  rcases sort_or_pi_of_belowTy_not_below hT hn with ⟨u, rfl⟩ | ⟨A, B, rfl⟩
  · exact ⟨_, infer_sort_inv hI⟩
  · obtain ⟨_, _, _, _, h, -⟩ := infer_pi_inv hI
    exact ⟨_, h⟩

/-- A `BelowTy` term that `etaStruct` starts at is `Below`. -/
theorem below_of_type_red_typeAt {Γ : List Expr} {t tt : Expr} {S : IndSpec} {ls : List Level} {ps : List Expr} (hb : BelowTy adm N φ t)
    (hI : Infer env Γ t tt) (hR : Red env Γ tt (typeAt S ls ps)) : Below adm N φ t :=
  Classical.byContradiction fun hn => not_typeAt_of_sort (infer_sort_of_not_below hb hn hI) hR

/-- A term that is `BelowTy` but not `Below` has no type that reduces to a `Π`. -/
theorem not_pi_of_not_below {Γ : List Expr} {b tb A B : Expr} (hT : BelowTy adm N φ b)
    (hn : ¬ Below adm N φ b) (hI : Infer env Γ b tb) (hR : Red env Γ tb (.pi A B)) : False := by
  obtain ⟨w, rfl⟩ := infer_sort_of_not_below hT hn hI
  have h := red_sort_inv hR
  cases h

/-- The sort of the type of a term that is `BelowTy` but not `Below` is not zero at `φ`
(induction along the `Π` spine). -/
theorem eval_ne_zero_of_not_below : ∀ (T : Expr) {Γ : List Expr} {t : Expr} {u : Level},
    BelowTy adm N φ T → ¬ Below adm N φ T → Infer env Γ T t → Red env Γ t (.sort u) →
      Level.eval φ u ≠ 0
  | .sort w, _, _, _, _, _, hI, hR => by
    rw [infer_sort_inv hI] at hR
    have h := red_sort_inv hR
    cases h
    simp
  | .pi A B, _, _, _, hT, hn, hI, hR => by
    obtain ⟨_, _, _, v, rfl, -, -, hB, hv⟩ := infer_pi_inv hI
    have h := red_sort_inv hR
    cases h
    have hnB : ¬ Below adm N φ B := fun hB' => hn (below_pi.2 ⟨(belowTy_pi.1 hT).1, hB'⟩)
    have hne := eval_ne_zero_of_not_below B (belowTy_pi.1 hT).2 hnB hB hv
    simp [Level.imaxNat_eq_zero_iff, hne]
  | .bvar _, _, _, _, hT, hn, _, _ => (hn hT).elim
  | .const _ _, _, _, _, hT, hn, _, _ => (hn hT).elim
  | .app _ _, _, _, _, hT, hn, _, _ => (hn hT).elim
  | .lam _ _, _, _, _, hT, hn, _, _ => (hn hT).elim
  | .letE _ _ _, _, _, _, hT, hn, _, _ => (hn hT).elim

/-- "Not a proposition": a term that is `BelowTy` but not `Below` has a type whose sort the oracle
does not call zero. -/
theorem not_prop_of_not_below {Γ : List Expr} {T t : Expr} {u : Level} (hT : BelowTy adm N φ T)
    (hn : ¬ Below adm N φ T) (hI : Infer env Γ T t) (hR : Red env Γ t (.sort u)) :
    LevelOracle.eq u .zero = false :=
  oracle_eq_zero_false_of_eval_ne (eval_ne_zero_of_not_below T hT hn hI hR)

/-- `proofIrrel`'s first premise on a term that is `BelowTy` but not `Below`: its type's type reduces
to a sort the oracle does not call zero. -/
theorem proofIrrel_first_of_not_below {Γ : List Expr} {a ta tta : Expr} {u : Level}
    (hn : ¬ Below adm N φ a) (hT : BelowTy adm N φ a) (hI : Infer env Γ a ta)
    (hI₂ : Infer env Γ ta tta) (hR : Red env Γ tta (.sort u)) : LevelOracle.eq u .zero = false := by
  obtain ⟨w, rfl⟩ := infer_sort_of_not_below hT hn hI
  rw [infer_sort_inv hI₂] at hR
  have h := red_sort_inv hR
  cases h
  exact oracle_eq_zero_false_of_eval_ne (φ := φ) (by simp)

/-! ## The bound at each rule -/

/-- The types inferred for `Below` arguments, one per domain, are `BelowTy`. -/
theorem tys_belowTy (hP : ProjectorsBelowStatement) (hE : EnvBelow adm N env) (hC : BlocksCovered adm N env) {Γ : List Expr}
    (hΓ : CtxBelow adm N φ Γ) {T : Expr} {as ts doms : List Expr}
    (hdoms : Expr.piDomains T as = some doms) (htys : ts.length = doms.length)
    (has : ∀ a ∈ as, Below adm N φ a) (hI : ∀ p ∈ as.zip ts, Infer env Γ p.1 p.2) :
    ∀ t ∈ ts, BelowTy adm N φ t := by
  intro t ht
  have hl : as.length = ts.length := by rw [htys, Expr.length_of_piDomains hdoms]
  obtain ⟨a, hat⟩ := exists_mem_zip_right hl t ht
  exact infer_belowTy hP hE hC (hI (a, t) hat) hΓ (has a (List.of_mem_zip hat).1)

/-- The types that `etaStruct` infers for the fields' types are `BelowTy`. -/
theorem fieldSorts_belowTy (hP : ProjectorsBelowStatement) (hE : EnvBelow adm N env) (hC : BlocksCovered adm N env)
    {Γ : List Expr} (hΓ : CtxBelow adm N φ Γ) {S : IndSpec} {c : CtorSpec} {ls : List Level} {ps : List Expr} {us : List Level} {ss : List Expr}
    (hss : ss.length = us.length) (hFB : ∀ F ∈ fieldTypes S c ls ps us, Below adm N φ F)
    (hF : ∀ p ∈ (fieldTypes S c ls ps us).zip ss, Infer env Γ p.1 p.2) : ∀ s ∈ ss, BelowTy adm N φ s := by
  intro s hs
  obtain ⟨F, hm⟩ := exists_mem_zip_right (as := fieldTypes S c ls ps us) (by simp [fieldTypes, hss]) s hs
  exact infer_belowTy hP hE hC (hF (F, s) hm) hΓ (hFB F (List.of_mem_zip hm).1)

/-- η's `b` (a `DefEq` side, so `BelowTy`) whose type reduces to a `Π` is `Below`. -/
theorem below_of_type_red_pi {Γ : List Expr} {b tb A B : Expr}
    (hb : BelowTy adm N φ b) (htb : Infer env Γ b tb) (hr : Red env Γ tb (.pi A B)) :
    Below adm N φ b :=
  Classical.byContradiction fun hn => not_pi_of_not_below hb hn htb hr

/-- `proofIrrel`'s first side (a `DefEq` side, so `BelowTy`) and its type are `Below`. -/
theorem proofIrrel_below (hP : ProjectorsBelowStatement) (hE : EnvBelow adm N env) (hC : BlocksCovered adm N env) {Γ : List Expr}
    {a ta tta : Expr} {u : Level} (hΓ : CtxBelow adm N φ Γ) (ha : BelowTy adm N φ a)
    (hta : Infer env Γ a ta) (htta : Infer env Γ ta tta) (hu : Red env Γ tta (.sort u))
    (hu0 : LevelOracle.eq u .zero = true) : Below adm N φ a ∧ Below adm N φ ta := by
  have haB : Below adm N φ a := Classical.byContradiction fun hn =>
    absurd (hu0.symm.trans (proofIrrel_first_of_not_below hn ha hta htta hu)) (by decide)
  exact ⟨haB, Classical.byContradiction fun hn =>
    absurd (hu0.symm.trans (not_prop_of_not_below (infer_belowTy hP hE hC hta hΓ haB) hn htta hu))
      (by decide)⟩

end Judgments

end BoundedFragment.Eta
