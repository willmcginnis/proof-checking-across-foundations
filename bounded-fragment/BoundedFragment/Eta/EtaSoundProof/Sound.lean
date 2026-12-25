/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only.) The mutual block is adapted from con-leche (github.com/leanprover/con-leche), Sound.lean of its proof fragment at commit 4d3983423b57b7aa127118e1677517e5b40b959e, Apache License 2.0, a copy in
bounded-fragment/LICENSE-con-leche, by way of its bounded form in BoundedFragment/Sound.lean. MODIFIED: about the relations with structure eta (Eta/Rules.lean) and a `BlockModel`; the hypotheses are `ExpandStatement`, `ProjectorsBelowStatement`, `EnvBelow`,
`Env.Scoped` and `BlocksCovered`; the case `etaStruct` and the lemma before the block are new. The lemmas for con-leche's rules (`Red.beta_sound` and the others) are used as they are.
Parts of this file restate con-leche's text.
New in bounded-fragment.
-/
import BoundedFragment.Eta.EtaSoundProof.Within

/-!
# The rules with structure eta are sound in every model

`etaStruct_sound` is the new rule: `ExpandStatement`, with its hypotheses read off the claims for the rule's premises. After it comes the induction over the five relations, `red_sound` to `infer_sound`.
-/

namespace BoundedFragment.Eta
open Fragment BoundedFragment.SetLib
open BoundedFragment.Struct (typeAt fieldTypes expand)

universe u

variable {V : Type u} [IndLib V] {adm : Name → List Nat → Prop} {env : Env} {m : BlockModel V adm env} {φ : Name → Nat}

/-- **The new rule is sound.** `S.{ls} ps` is a type that holds `t`'s value, by the claims for `t`'s type and its reduction; each field's type is in the sort given for it, at every `x : S.{ls} ps`, by the claims at the
longer context. The rest is `ExpandStatement`. -/
theorem etaStruct_sound [LevelOracle] (hS₉ : ExpandStatement.{u}) (hE : EnvBelow adm (bound (V := V)) env) (hsc : Env.Scoped env)
    (hC : BlocksCovered adm (bound (V := V)) env) {Γ : List Expr} {S : IndSpec} {c : CtorSpec} {ls : List Level} {ps : List Expr} {us : List Level}
    {t tt : Expr} {ss : List Expr} (hS : IsStructure env S c) (hls : ls.length = S.lparams.length) (hps : ps.length = S.nP)
    (hus : us.length = c.fields.length) (hle : ∀ u ∈ us, LevelOracle.le u (S.sort.subst S.lparams ls) = true)
    (hlarge : S.large = true ∨ ∀ u ∈ us, LevelOracle.eq u .zero = true) (hT : Below adm (bound (V := V)) φ (typeAt S ls ps))
    (hI : InferSem m.toEnvModel φ Γ t tt) (hR : RedSem m.toEnvModel φ Γ tt (typeAt S ls ps)) (hss : ss.length = us.length)
    (hF : ∀ p ∈ (fieldTypes S c ls ps us).zip ss, InferSem m.toEnvModel φ (typeAt S ls ps :: Γ) p.1 p.2)
    (hU : ∀ p ∈ ss.zip us, RedSem m.toEnvModel φ (typeAt S ls ps :: Γ) p.1 (.sort p.2)) :
    RedSem m.toEnvModel φ Γ t (expand S c ls ps us t) := by
  intro ρ hs hw hn
  obtain ⟨-, hwtt, hTtt, hmem⟩ := hI ρ hs
  obtain ⟨hwS, he⟩ := hR ρ hs hwtt hTtt.ne_pt
  rw [he] at hmem hTtt
  have hlt := sort_lt_of_typeAt hE hS hls hT
  refine hS₉ V adm env m hE hsc hC S c hS φ ρ ls ps us t hls hps hus (fun u hu => Nat.lt_of_le_of_lt (levels_le hle u hu) hlt)
    (levels_large hlarge) hT hwS hTtt (fun k F u hk hu x hx => ?_) hw hmem hn
  have hk' : k < ss.length := hss ▸ (List.getElem?_eq_some_iff.1 hu).1
  have hsk := List.getElem?_eq_getElem hk'
  exact Infer.mem_typeU_of (hF (F, ss[k]) (List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨hk, hsk⟩)))
    (hU (ss[k], u) (List.mem_of_getElem? (List.getElem?_zip_eq_some.2 ⟨hsk, hu⟩)))
    ((Sat_cons m.M φ).mpr ⟨hs, hwS, hTtt, hx⟩)

/-! ## The master induction

As in BoundedFragment/Sound.lean: `Red`'s and `DefEq`'s subjects are `BelowTy`, `Infer`'s subject is `Below`, the context is `CtxBelow`. -/

mutual

/-- **Reduction with structure eta is sound**: the claim `RedSem`, for a `BelowTy` subject in a context within the bound. -/
theorem red_sound [LevelOracle] (hS₉ : ExpandStatement.{u}) (hP₁₃ : ProjectorsBelowStatement) (hE : EnvBelow adm (bound (V := V)) env)
    (hsc : Env.Scoped env) (hC : BlocksCovered adm (bound (V := V)) env) :
    ∀ {Γ : List Expr} {e e' : Expr}, Red env Γ e e' → CtxBelow adm (bound (V := V)) φ Γ →
      BelowTy adm (bound (V := V)) φ e → RedSem m.toEnvModel φ Γ e e'
  | _, _, _, .refl, _, _ => Red.refl_sound
  | _, _, _, .trans h₁ h₂, hΓ, hb =>
    Red.trans_sound (red_sound hS₉ hP₁₃ hE hsc hC h₁ hΓ hb)
      (red_sound hS₉ hP₁₃ hE hsc hC h₂ hΓ (red_belowTy hP₁₃ hE hC h₁ hΓ hb))
  | _, _, _, .appFn h, hΓ, hb =>
    Red.appFn_sound (red_sound hS₉ hP₁₃ hE hsc hC h hΓ (belowTy_of_below (below_app.1 (belowTy_app.1 hb)).1))
  | _, _, _, .beta, _, _ => Red.beta_sound
  | _, _, _, .zeta, _, _ => Red.zeta_sound
  | _, _, _, .delta hfind hv hls, _, hb =>
    Red.delta_sound hfind hv hls (below_const.1 (belowTy_const.1 hb))
  | _, _, _, .iota hfind hkind hus hlen hpis hmaj hmeq hrl hctor hinst hcij husj hmlen hpis' hresM
      hIM hDM hdoms' htys' hI' hD' hlv hP hres hshape hrps hX, hΓ, hb =>
    have hB := below_of_belowTy_spine hb
    have hargs := args_below_of_spine hB
    have hmaj0 := argD_below_of_spine hB _
    have hmajB := red_below hP₁₃ hE hC hmaj hΓ hmaj0
    have hmargs := margs_below_of_major hmeq hmajB
    have hadmj := adm_of_below_eq_spine hmeq hmajB
    have hRI := residual_below hE hcij husj hadmj hmargs hres hshape
    have hdoms := doms_below hE hcij husj hadmj hmargs hdoms'
    have htys := tys_belowTy hP₁₃ hE hC hΓ hdoms' htys' hmargs hI'
    Red.iota_sound rfl rfl hfind hkind hus (adm_of_spine hB) hlen hpis
      (red_sound hS₉ hP₁₃ hE hsc hC hmaj hΓ (belowTy_of_below hmaj0)) hmeq hrl hctor hinst hcij husj hadmj hmlen
      hpis' hresM (infer_sound hS₉ hP₁₃ hE hsc hC hIM hΓ hmajB)
      (defeq_sound hS₉ hP₁₃ hE hsc hC hDM hΓ (infer_belowTy hP₁₃ hE hC hIM hΓ hmajB)
        (belowTy_of_below (dom_below_of_residual hE hfind hus hB hresM)))
      hdoms' htys' (fun p hp => infer_sound hS₉ hP₁₃ hE hsc hC (hI' p hp) hΓ (forall_mem_zip_left hmargs p hp))
      (fun p hp => defeq_sound hS₉ hP₁₃ hE hsc hC (hD' p hp) hΓ (forall_mem_zip_left htys p hp)
        (belowTy_of_below (forall_mem_zip_right hdoms p hp)))
      hlv (fun p hp => defeq_sound hS₉ hP₁₃ hE hsc hC (hP p hp) hΓ
        (belowTy_of_below (forall_mem_zip_left (forall_mem_take hmargs _) p hp))
        (belowTy_of_below (forall_mem_zip_right (forall_mem_take hargs _) p hp)))
      hres hshape hrps
      (fun p hp => defeq_sound hS₉ hP₁₃ hE hsc hC (hX p hp) hΓ (belowTy_of_below (forall_mem_zip_left hRI.2 p hp))
        (belowTy_of_below (forall_mem_zip_right (forall_mem_drop (forall_mem_take hargs _) _) p hp)))
  | _, _, _, .iotaProp hfind hkind hus hlen hpis hmaj hmeq hrl hctor hinst hcij husj hmlen hpis' hresM
      hdoms' htys' hI' hD' hlv hP hres hshape hrps hX hI hlsI hpisI hsort hu, hΓ, hb =>
    have hB := below_of_belowTy_spine hb
    have hargs := args_below_of_spine hB
    have hmaj0 := argD_below_of_spine hB _
    have hmajB := red_below hP₁₃ hE hC hmaj hΓ hmaj0
    have hmargs := margs_below_of_major hmeq hmajB
    have hadmj := adm_of_below_eq_spine hmeq hmajB
    have hRI := residual_below hE hcij husj hadmj hmargs hres hshape
    have hdoms := doms_below hE hcij husj hadmj hmargs hdoms'
    have htys := tys_belowTy hP₁₃ hE hC hΓ hdoms' htys' hmargs hI'
    Red.iotaProp_sound rfl rfl hfind hkind hus (adm_of_spine hB) hlen hpis
      (red_sound hS₉ hP₁₃ hE hsc hC hmaj hΓ (belowTy_of_below hmaj0)) hmeq hrl hctor hinst hcij husj hadmj hmlen
      hpis' hresM hdoms' htys'
      (fun p hp => infer_sound hS₉ hP₁₃ hE hsc hC (hI' p hp) hΓ (forall_mem_zip_left hmargs p hp))
      (fun p hp => defeq_sound hS₉ hP₁₃ hE hsc hC (hD' p hp) hΓ (forall_mem_zip_left htys p hp)
        (belowTy_of_below (forall_mem_zip_right hdoms p hp)))
      hlv (fun p hp => defeq_sound hS₉ hP₁₃ hE hsc hC (hP p hp) hΓ
        (belowTy_of_below (forall_mem_zip_left (forall_mem_take hmargs _) p hp))
        (belowTy_of_below (forall_mem_zip_right (forall_mem_take hargs _) p hp)))
      hres hshape hrps
      (fun p hp => defeq_sound hS₉ hP₁₃ hE hsc hC (hX p hp) hΓ (belowTy_of_below (forall_mem_zip_left hRI.2 p hp))
        (belowTy_of_below (forall_mem_zip_right (forall_mem_drop (forall_mem_take hargs _) _) p hp)))
      hI hlsI hRI.1 hpisI hsort hu
  | _, _, _, .iotaNested hfind hkind hus hlen hpis hmaj hmeq hrl hctor hinst hcij hcijk husj hmlen
      hpis' hresM hIM hDM hdoms' htys' hI' hD' _ _ _ hres hshape hrps hX, hΓ, hb =>
    have hB := below_of_belowTy_spine hb
    have hargs := args_below_of_spine hB
    have hmaj0 := argD_below_of_spine hB _
    have hmajB := red_below hP₁₃ hE hC hmaj hΓ hmaj0
    have hmargs := margs_below_of_major hmeq hmajB
    have hadmj := adm_of_below_eq_spine hmeq hmajB
    have hRI := residual_below hE hcij husj hadmj hmargs hres hshape
    have hdoms := doms_below hE hcij husj hadmj hmargs hdoms'
    have htys := tys_belowTy hP₁₃ hE hC hΓ hdoms' htys' hmargs hI'
    Red.iotaNested_sound rfl rfl hfind hkind hus (adm_of_spine hB) hlen hpis
      (red_sound hS₉ hP₁₃ hE hsc hC hmaj hΓ (belowTy_of_below hmaj0)) hmeq hrl hctor hinst hcij hcijk husj hadmj
      hmlen hpis' hresM (infer_sound hS₉ hP₁₃ hE hsc hC hIM hΓ hmajB)
      (defeq_sound hS₉ hP₁₃ hE hsc hC hDM hΓ (infer_belowTy hP₁₃ hE hC hIM hΓ hmajB)
        (belowTy_of_below (dom_below_of_residual hE hfind hus hB hresM)))
      hdoms' htys' (fun p hp => infer_sound hS₉ hP₁₃ hE hsc hC (hI' p hp) hΓ (forall_mem_zip_left hmargs p hp))
      (fun p hp => defeq_sound hS₉ hP₁₃ hE hsc hC (hD' p hp) hΓ (forall_mem_zip_left htys p hp)
        (belowTy_of_below (forall_mem_zip_right hdoms p hp)))
      hres hshape hrps
      (fun p hp => defeq_sound hS₉ hP₁₃ hE hsc hC (hX p hp) hΓ (belowTy_of_below (forall_mem_zip_left hRI.2 p hp))
        (belowTy_of_below (forall_mem_zip_right (forall_mem_drop (forall_mem_take hargs _) _) p hp)))
  | _, _, _, .iotaSlot hfind hkind hus hlen hpis hmaj hmeq hrl hctor hinst hcij husj hmlen hpis' hresM
      hdoms' htys' hI' hD' hlv hP hres hshape hrps hX, hΓ, hb =>
    have hB := below_of_belowTy_spine hb
    have hargs := args_below_of_spine hB
    have hmaj0 := argD_below_of_spine hB _
    have hmajB := red_below hP₁₃ hE hC hmaj hΓ hmaj0
    have hmargs := margs_below_of_major hmeq hmajB
    have hadmj := adm_of_below_eq_spine hmeq hmajB
    have hRI := residual_below hE hcij husj hadmj hmargs hres hshape
    have hdoms := doms_below hE hcij husj hadmj hmargs hdoms'
    have htys := tys_belowTy hP₁₃ hE hC hΓ hdoms' htys' hmargs hI'
    Red.iotaSlot_sound rfl rfl hfind hkind hus (adm_of_spine hB) hlen hpis
      (red_sound hS₉ hP₁₃ hE hsc hC hmaj hΓ (belowTy_of_below hmaj0)) hmeq hrl hctor hinst hcij husj hadmj hmlen
      hpis' hresM hdoms' htys'
      (fun p hp => infer_sound hS₉ hP₁₃ hE hsc hC (hI' p hp) hΓ (forall_mem_zip_left hmargs p hp))
      (fun p hp => defeq_sound hS₉ hP₁₃ hE hsc hC (hD' p hp) hΓ (forall_mem_zip_left htys p hp)
        (belowTy_of_below (forall_mem_zip_right hdoms p hp)))
      hlv (fun p hp => defeq_sound hS₉ hP₁₃ hE hsc hC (hP p hp) hΓ
        (belowTy_of_below (forall_mem_zip_left (forall_mem_take hmargs _) p hp))
        (belowTy_of_below (forall_mem_zip_right (forall_mem_take hargs _) p hp)))
      hres hshape hrps
      (fun p hp => defeq_sound hS₉ hP₁₃ hE hsc hC (hX p hp) hΓ (belowTy_of_below (forall_mem_zip_left hRI.2 p hp))
        (belowTy_of_below (forall_mem_zip_right (forall_mem_drop (forall_mem_take hargs _) _) p hp)))
  | _, _, _, .iotaNestedSlot hfind hkind hus hlen hpis hmaj hmeq hrl hctor hinst hcij hcijk husj hmlen
      hpis' hresM hdoms' htys' hI' hD' _ _ _ hres hshape hrps hX, hΓ, hb =>
    have hB := below_of_belowTy_spine hb
    have hargs := args_below_of_spine hB
    have hmaj0 := argD_below_of_spine hB _
    have hmajB := red_below hP₁₃ hE hC hmaj hΓ hmaj0
    have hmargs := margs_below_of_major hmeq hmajB
    have hadmj := adm_of_below_eq_spine hmeq hmajB
    have hRI := residual_below hE hcij husj hadmj hmargs hres hshape
    have hdoms := doms_below hE hcij husj hadmj hmargs hdoms'
    have htys := tys_belowTy hP₁₃ hE hC hΓ hdoms' htys' hmargs hI'
    Red.iotaNestedSlot_sound rfl rfl hfind hkind hus (adm_of_spine hB) hlen hpis
      (red_sound hS₉ hP₁₃ hE hsc hC hmaj hΓ (belowTy_of_below hmaj0)) hmeq hrl hctor hinst hcij hcijk husj hadmj
      hmlen hpis' hresM hdoms' htys'
      (fun p hp => infer_sound hS₉ hP₁₃ hE hsc hC (hI' p hp) hΓ (forall_mem_zip_left hmargs p hp))
      (fun p hp => defeq_sound hS₉ hP₁₃ hE hsc hC (hD' p hp) hΓ (forall_mem_zip_left htys p hp)
        (belowTy_of_below (forall_mem_zip_right hdoms p hp)))
      hres hshape hrps
      (fun p hp => defeq_sound hS₉ hP₁₃ hE hsc hC (hX p hp) hΓ (belowTy_of_below (forall_mem_zip_left hRI.2 p hp))
        (belowTy_of_below (forall_mem_zip_right (forall_mem_drop (forall_mem_take hargs _) _) p hp)))
  | _, _, _, .iotaStrict hfind hkind hus hlen hpis hmaj hmeq hrl hctor hinst hcij husj hmlen hpis'
      hresM hdM hI₀ hk₀ hls₀ hd₀ hpis₀ hlvl hlv hP hres hshape hrps hX, hΓ, hb =>
    have hB := below_of_belowTy_spine hb
    have hargs := args_below_of_spine hB
    have hmaj0 := argD_below_of_spine hB _
    have hmajB := red_below hP₁₃ hE hC hmaj hΓ hmaj0
    have hmargs := margs_below_of_major hmeq hmajB
    have hadmj := adm_of_below_eq_spine hmeq hmajB
    have hRI := residual_below hE hcij husj hadmj hmargs hres hshape
    Red.iotaStrict_sound rfl rfl hfind hkind hus (adm_of_spine hB) hlen hpis
      (red_sound hS₉ hP₁₃ hE hsc hC hmaj hΓ (belowTy_of_below hmaj0)) hmeq hrl hctor hinst hcij husj hadmj hmlen
      hpis' hresM hdM hI₀ hk₀ hls₀
      (adm_of_below_eq_spine hdM (dom_below_of_residual hE hfind hus hB hresM)) hd₀ hpis₀ hlvl hlv
      (fun p hp => defeq_sound hS₉ hP₁₃ hE hsc hC (hP p hp) hΓ
        (belowTy_of_below (forall_mem_zip_left (forall_mem_take hmargs _) p hp))
        (belowTy_of_below (forall_mem_zip_right (forall_mem_take hargs _) p hp)))
      hres hshape hrps
      (fun p hp => defeq_sound hS₉ hP₁₃ hE hsc hC (hX p hp) hΓ (belowTy_of_below (forall_mem_zip_left hRI.2 p hp))
        (belowTy_of_below (forall_mem_zip_right (forall_mem_drop (forall_mem_take hargs _) _) p hp)))
  | _, _, _, .iotaNestedStrict hfind hkind hus hlen hpis hmaj hmeq hrl hctor hinst hcij hcijk husj
      hmlen hpis' hresM hdM hI₀ hk₀ hls₀ hd₀ hpis₀ hlvl _ _ _ hres hshape hrps hX, hΓ, hb =>
    have hB := below_of_belowTy_spine hb
    have hargs := args_below_of_spine hB
    have hmaj0 := argD_below_of_spine hB _
    have hmajB := red_below hP₁₃ hE hC hmaj hΓ hmaj0
    have hmargs := margs_below_of_major hmeq hmajB
    have hadmj := adm_of_below_eq_spine hmeq hmajB
    have hRI := residual_below hE hcij husj hadmj hmargs hres hshape
    Red.iotaNestedStrict_sound rfl rfl hfind hkind hus (adm_of_spine hB) hlen hpis
      (red_sound hS₉ hP₁₃ hE hsc hC hmaj hΓ (belowTy_of_below hmaj0)) hmeq hrl hctor hinst hcij hcijk husj hadmj
      hmlen hpis' hresM hdM hI₀ hk₀ hls₀
      (adm_of_below_eq_spine hdM (dom_below_of_residual hE hfind hus hB hresM)) hd₀ hpis₀ hlvl
      hres hshape hrps
      (fun p hp => defeq_sound hS₉ hP₁₃ hE hsc hC (hX p hp) hΓ (belowTy_of_below (forall_mem_zip_left hRI.2 p hp))
        (belowTy_of_below (forall_mem_zip_right (forall_mem_drop (forall_mem_take hargs _) _) p hp)))
  | _, _, _, .iotaK hfind hkind hus hlen hpis hrl hk _ _ _ _, _, hb =>
    Red.iotaK_sound hfind hkind hus (adm_of_spine (below_of_belowTy_spine hb)) hlen hpis hrl hk
  -- NEW, not con-leche's
  | _, _, _, .etaStruct hS _ hls hps hus _ hle hlarge hI hR hss hF hU, hΓ, hb =>
    have hbB := below_of_type_red_typeAt hb hI hR
    have hT := typeAt_below hP₁₃ hE hC hI hR hΓ hbB
    have hΓ' := ctxBelow_cons.2 ⟨hT, hΓ⟩
    have hFB := fieldType_below (projectors_below hP₁₃ hE hC hS hls hps hus hle hlarge hT)
    have hsB := fieldSorts_belowTy hP₁₃ hE hC hΓ' hss hFB hF
    etaStruct_sound hS₉ hE hsc hC hS hls hps hus hle hlarge hT (infer_sound hS₉ hP₁₃ hE hsc hC hI hΓ hbB)
      (red_sound hS₉ hP₁₃ hE hsc hC hR hΓ (infer_belowTy hP₁₃ hE hC hI hΓ hbB)) hss
      (fun p hp => infer_sound hS₉ hP₁₃ hE hsc hC (hF p hp) hΓ' (forall_mem_zip_left hFB p hp))
      (fun p hp => red_sound hS₉ hP₁₃ hE hsc hC (hU p hp) hΓ' (hsB p.1 (List.of_mem_zip hp).1))

/-- **Definitional equality with structure eta is sound**: the claim `DefEqSem`. -/
theorem defeq_sound [LevelOracle] (hS₉ : ExpandStatement.{u}) (hP₁₃ : ProjectorsBelowStatement) (hE : EnvBelow adm (bound (V := V)) env)
    (hsc : Env.Scoped env) (hC : BlocksCovered adm (bound (V := V)) env) :
    ∀ {Γ : List Expr} {a b : Expr}, DefEq env Γ a b → CtxBelow adm (bound (V := V)) φ Γ →
      BelowTy adm (bound (V := V)) φ a → BelowTy adm (bound (V := V)) φ b → DefEqSem m.toEnvModel φ Γ a b
  | _, _, _, .refl, _, _, _ => DefEq.refl_sound
  | _, _, _, .symm h, hΓ, ha, hb => DefEq.symm_sound (defeq_sound hS₉ hP₁₃ hE hsc hC h hΓ hb ha)
  | _, _, _, .redL hr h, hΓ, ha, hb =>
    DefEq.redL_sound (red_sound hS₉ hP₁₃ hE hsc hC hr hΓ ha)
      (defeq_sound hS₉ hP₁₃ hE hsc hC h hΓ (red_belowTy hP₁₃ hE hC hr hΓ ha) hb)
  | _, _, _, .sort h, _, _, _ => DefEq.sort_sound h
  | _, _, _, .const h, _, _, _ => DefEq.const_sound h
  | _, _, _, .pi hA hB, hΓ, h₁, h₂ =>
    DefEq.pi_sound
      (defeq_sound hS₉ hP₁₃ hE hsc hC hA hΓ (belowTy_of_below (belowTy_pi.1 h₁).1)
        (belowTy_of_below (belowTy_pi.1 h₂).1))
      (defeq_sound hS₉ hP₁₃ hE hsc hC hB (ctxBelow_cons.2 ⟨(belowTy_pi.1 h₂).1, hΓ⟩) (belowTy_pi.1 h₁).2
        (belowTy_pi.1 h₂).2)
  | _, _, _, .lam hA hb ht₁ ht₂ ht, hΓ, h₁, h₂ =>
    have h₁' := below_lam.1 (belowTy_lam.1 h₁)
    have h₂' := below_lam.1 (belowTy_lam.1 h₂)
    have hΓ' := ctxBelow_cons.2 ⟨h₂'.1, hΓ⟩
    DefEq.lam_sound (defeq_sound hS₉ hP₁₃ hE hsc hC hA hΓ (belowTy_of_below h₁'.1) (belowTy_of_below h₂'.1))
      (defeq_sound hS₉ hP₁₃ hE hsc hC hb hΓ' (belowTy_of_below h₁'.2) (belowTy_of_below h₂'.2))
      (infer_sound hS₉ hP₁₃ hE hsc hC ht₁ hΓ' h₁'.2) (infer_sound hS₉ hP₁₃ hE hsc hC ht₂ hΓ' h₂'.2)
      (defeq_sound hS₉ hP₁₃ hE hsc hC ht hΓ' (infer_belowTy hP₁₃ hE hC ht₁ hΓ' h₁'.2) (infer_belowTy hP₁₃ hE hC ht₂ hΓ' h₂'.2))
  | _, _, _, .lamProp hA hb hs hu hu0, hΓ, h₁, h₂ =>
    have h₁' := below_lam.1 (belowTy_lam.1 h₁)
    have h₂' := below_lam.1 (belowTy_lam.1 h₂)
    DefEq.lamProp_sound (defeq_sound hS₉ hP₁₃ hE hsc hC hA hΓ (belowTy_of_below h₁'.1) (belowTy_of_below h₂'.1))
      (defeq_sound hS₉ hP₁₃ hE hsc hC hb (ctxBelow_cons.2 ⟨h₂'.1, hΓ⟩) (belowTy_of_below h₁'.2)
        (belowTy_of_below h₂'.2))
      (infer_sound hS₉ hP₁₃ hE hsc hC hs hΓ h₂'.1)
      (red_sound hS₉ hP₁₃ hE hsc hC hu hΓ (infer_belowTy hP₁₃ hE hC hs hΓ h₂'.1)) hu0
  | _, _, _, .etaProp htb hr hA hbody hs hu hu0, hΓ, h₁, h₂ =>
    have h₁' := below_lam.1 (belowTy_lam.1 h₁)
    have hbB := below_of_type_red_pi h₂ htb hr
    have htbT := infer_belowTy hP₁₃ hE hC htb hΓ hbB
    have hpi := red_belowTy hP₁₃ hE hC hr hΓ htbT
    DefEq.etaProp_sound (infer_sound hS₉ hP₁₃ hE hsc hC htb hΓ hbB) (red_sound hS₉ hP₁₃ hE hsc hC hr hΓ htbT)
      (defeq_sound hS₉ hP₁₃ hE hsc hC hA hΓ (belowTy_of_below (belowTy_pi.1 hpi).1) (belowTy_of_below h₁'.1))
      (defeq_sound hS₉ hP₁₃ hE hsc hC hbody (ctxBelow_cons.2 ⟨h₁'.1, hΓ⟩) (belowTy_of_below h₁'.2)
        (belowTy_of_below (below_etaApp hbB)))
      (infer_sound hS₉ hP₁₃ hE hsc hC hs hΓ h₁'.1)
      (red_sound hS₉ hP₁₃ hE hsc hC hu hΓ (infer_belowTy hP₁₃ hE hC hs hΓ h₁'.1)) hu0
  | _, _, _, .lamConst hA hb hc₁ hc₂, hΓ, h₁, h₂ =>
    have h₁' := below_lam.1 (belowTy_lam.1 h₁)
    have h₂' := below_lam.1 (belowTy_lam.1 h₂)
    DefEq.lamConst_sound (defeq_sound hS₉ hP₁₃ hE hsc hC hA hΓ (belowTy_of_below h₁'.1) (belowTy_of_below h₂'.1))
      (defeq_sound hS₉ hP₁₃ hE hsc hC hb (ctxBelow_cons.2 ⟨h₂'.1, hΓ⟩) (belowTy_of_below h₁'.2)
        (belowTy_of_below h₂'.2)) hc₁ hc₂
  | _, _, _, .appIn hf hI hr ha, hΓ, h₁, h₂ =>
    have h₁' := below_app.1 (belowTy_app.1 h₁)
    have h₂' := below_app.1 (belowTy_app.1 h₂)
    have htf := infer_belowTy hP₁₃ hE hC hI hΓ h₁'.1
    have hpi := red_belowTy hP₁₃ hE hC hr hΓ htf
    DefEq.appIn_sound (defeq_sound hS₉ hP₁₃ hE hsc hC hf hΓ (belowTy_of_below h₁'.1) (belowTy_of_below h₂'.1))
      (infer_sound hS₉ hP₁₃ hE hsc hC hI hΓ h₁'.1) (red_sound hS₉ hP₁₃ hE hsc hC hr hΓ htf)
      (defeqIn_sound hS₉ hP₁₃ hE hsc hC ha hΓ (belowTy_of_below (belowTy_pi.1 hpi).1) h₁'.2 h₂'.2)
  | _, _, _, .app hf ha, hΓ, h₁, h₂ =>
    have h₁' := below_app.1 (belowTy_app.1 h₁)
    have h₂' := below_app.1 (belowTy_app.1 h₂)
    DefEq.app_sound (defeq_sound hS₉ hP₁₃ hE hsc hC hf hΓ (belowTy_of_below h₁'.1) (belowTy_of_below h₂'.1))
      (defeq_sound hS₉ hP₁₃ hE hsc hC ha hΓ (belowTy_of_below h₁'.2) (belowTy_of_below h₂'.2))
  | _, _, _, .eta htb hr hA hbody ht₁ htB, hΓ, h₁, h₂ =>
    have h₁' := below_lam.1 (belowTy_lam.1 h₁)
    have hbB := below_of_type_red_pi h₂ htb hr
    have htbT := infer_belowTy hP₁₃ hE hC htb hΓ hbB
    have hpi := red_belowTy hP₁₃ hE hC hr hΓ htbT
    have hΓ' := ctxBelow_cons.2 ⟨h₁'.1, hΓ⟩
    DefEq.eta_sound (fun ρ hs _ _ => (infer_sound hS₉ hP₁₃ hE hsc hC htb hΓ hbB ρ hs).2)
      (red_sound hS₉ hP₁₃ hE hsc hC hr hΓ htbT)
      (defeq_sound hS₉ hP₁₃ hE hsc hC hA hΓ (belowTy_of_below (belowTy_pi.1 hpi).1) (belowTy_of_below h₁'.1))
      (defeq_sound hS₉ hP₁₃ hE hsc hC hbody hΓ' (belowTy_of_below h₁'.2) (belowTy_of_below (below_etaApp hbB)))
      (infer_sound hS₉ hP₁₃ hE hsc hC ht₁ hΓ' h₁'.2)
      (defeq_sound hS₉ hP₁₃ hE hsc hC htB hΓ' (infer_belowTy hP₁₃ hE hC ht₁ hΓ' h₁'.2) (belowTy_pi.1 hpi).2)
  | _, _, _, .proofIrrel hta htta hu hu0 _ _ _ _, hΓ, ha, _ =>
    have hb := proofIrrel_below hP₁₃ hE hC hΓ ha hta htta hu hu0
    DefEq.proofIrrel_sound (infer_sound hS₉ hP₁₃ hE hsc hC hta hΓ hb.1) (infer_sound hS₉ hP₁₃ hE hsc hC htta hΓ hb.2)
      (red_sound hS₉ hP₁₃ hE hsc hC hu hΓ (infer_belowTy hP₁₃ hE hC htta hΓ hb.2)) hu0
  | _, _, _, .lams h, hΓ, ha, hb => DefEq.lams_sound (defeqLams_sound hS₉ hP₁₃ hE hsc hC h hΓ ha hb)

/-- The same for the comparison of λ-telescopes: `LamsSem`. -/
theorem defeqLams_sound [LevelOracle] (hS₉ : ExpandStatement.{u}) (hP₁₃ : ProjectorsBelowStatement) (hE : EnvBelow adm (bound (V := V)) env)
    (hsc : Env.Scoped env) (hC : BlocksCovered adm (bound (V := V)) env) :
    ∀ {Γ : List Expr} {a b : Expr}, DefEqLams env Γ a b → CtxBelow adm (bound (V := V)) φ Γ →
      BelowTy adm (bound (V := V)) φ a → BelowTy adm (bound (V := V)) φ b → LamsSem m.toEnvModel φ Γ a b
  | _, _, _, .refl, _, _, _ => DefEqLams.refl_sound
  | _, _, _, .inner hA hb ht₁ ht₂ ht, hΓ, h₁, h₂ =>
    have h₁' := below_lam.1 (belowTy_lam.1 h₁)
    have h₂' := below_lam.1 (belowTy_lam.1 h₂)
    have hΓ' := ctxBelow_cons.2 ⟨h₂'.1, hΓ⟩
    DefEqLams.inner_sound (defeq_sound hS₉ hP₁₃ hE hsc hC hA hΓ (belowTy_of_below h₁'.1) (belowTy_of_below h₂'.1))
      (defeq_sound hS₉ hP₁₃ hE hsc hC hb hΓ' (belowTy_of_below h₁'.2) (belowTy_of_below h₂'.2))
      (infer_sound hS₉ hP₁₃ hE hsc hC ht₁ hΓ' h₁'.2) (infer_sound hS₉ hP₁₃ hE hsc hC ht₂ hΓ' h₂'.2)
      (defeq_sound hS₉ hP₁₃ hE hsc hC ht hΓ' (infer_belowTy hP₁₃ hE hC ht₁ hΓ' h₁'.2) (infer_belowTy hP₁₃ hE hC ht₂ hΓ' h₂'.2))
  | _, _, _, .outer hA hb, hΓ, h₁, h₂ =>
    have h₁' := below_lam.1 (belowTy_lam.1 h₁)
    have h₂' := below_lam.1 (belowTy_lam.1 h₂)
    DefEqLams.outer_sound
      (defeq_sound hS₉ hP₁₃ hE hsc hC hA hΓ (belowTy_of_below h₁'.1) (belowTy_of_below h₂'.1))
      (defeqLams_sound hS₉ hP₁₃ hE hsc hC hb (ctxBelow_cons.2 ⟨h₂'.1, hΓ⟩) (belowTy_of_below h₁'.2)
        (belowTy_of_below h₂'.2))

/-- The same for the comparison at a known type: `DefEqInSem`. -/
theorem defeqIn_sound [LevelOracle] (hS₉ : ExpandStatement.{u}) (hP₁₃ : ProjectorsBelowStatement) (hE : EnvBelow adm (bound (V := V)) env)
    (hsc : Env.Scoped env) (hC : BlocksCovered adm (bound (V := V)) env) :
    ∀ {Γ : List Expr} {T a b : Expr}, DefEqIn env Γ T a b → CtxBelow adm (bound (V := V)) φ Γ →
      BelowTy adm (bound (V := V)) φ T → Below adm (bound (V := V)) φ a →
      Below adm (bound (V := V)) φ b → DefEqInSem m.toEnvModel φ Γ T a b
  | _, _, _, _, .of h, hΓ, _, ha, hb =>
    DefEqIn.of_sound (defeq_sound hS₉ hP₁₃ hE hsc hC h hΓ (belowTy_of_below ha) (belowTy_of_below hb))
  | _, _, _, _, .symm h, hΓ, hT, ha, hb => DefEqIn.symm_sound (defeqIn_sound hS₉ hP₁₃ hE hsc hC h hΓ hT hb ha)
  | _, _, _, _, .lam hr hb, hΓ, hT, h₁, h₂ =>
    DefEqIn.lam_sound (red_sound hS₉ hP₁₃ hE hsc hC hr hΓ hT)
      (defeqIn_sound hS₉ hP₁₃ hE hsc hC hb (ctxBelow_cons.2 ⟨(below_lam.1 h₂).1, hΓ⟩)
        (belowTy_pi.1 (red_belowTy hP₁₃ hE hC hr hΓ hT)).2 (below_lam.1 h₁).2 (below_lam.1 h₂).2)
  | _, _, _, _, .eta hr hb, hΓ, hT, h₁, h₂ =>
    DefEqIn.eta_sound (red_sound hS₉ hP₁₃ hE hsc hC hr hΓ hT)
      (defeqIn_sound hS₉ hP₁₃ hE hsc hC hb (ctxBelow_cons.2 ⟨(below_lam.1 h₁).1, hΓ⟩)
        (belowTy_pi.1 (red_belowTy hP₁₃ hE hC hr hΓ hT)).2 (below_lam.1 h₁).2 (below_etaApp h₂))

/-- **Inference with structure eta is sound**: the claim `InferSem`, for a `Below` subject in a context within the bound. -/
theorem infer_sound [LevelOracle] (hS₉ : ExpandStatement.{u}) (hP₁₃ : ProjectorsBelowStatement) (hE : EnvBelow adm (bound (V := V)) env)
    (hsc : Env.Scoped env) (hC : BlocksCovered adm (bound (V := V)) env) :
    ∀ {Γ : List Expr} {e T : Expr}, Infer env Γ e T → CtxBelow adm (bound (V := V)) φ Γ →
      Below adm (bound (V := V)) φ e → InferSem m.toEnvModel φ Γ e T
  | _, _, _, .bvar h, _, _ => Infer.bvar_sound h
  | _, _, _, .sort, _, hb => Infer.sort_sound (below_sort.1 hb)
  | _, _, _, .const hfind hls, _, hb => Infer.const_sound hfind hls (below_const.1 hb)
  | _, _, _, .pi hA hu hB hv, hΓ, hb =>
    have hA' := (below_pi.1 hb).1
    have hB' := (below_pi.1 hb).2
    have hΓ' := ctxBelow_cons.2 ⟨hA', hΓ⟩
    have hs := infer_belowTy hP₁₃ hE hC hA hΓ hA'
    have ht := infer_belowTy hP₁₃ hE hC hB hΓ' hB'
    Infer.pi_sound (infer_sound hS₉ hP₁₃ hE hsc hC hA hΓ hA') (red_sound hS₉ hP₁₃ hE hsc hC hu hΓ hs)
      (infer_sound hS₉ hP₁₃ hE hsc hC hB hΓ' hB') (red_sound hS₉ hP₁₃ hE hsc hC hv hΓ' ht)
      (belowTy_sort.1 (red_belowTy hP₁₃ hE hC hu hΓ hs)) (belowTy_sort.1 (red_belowTy hP₁₃ hE hC hv hΓ' ht))
  | _, _, _, .lam hA hu hb, hΓ, h =>
    have hA' := (below_lam.1 h).1
    Infer.lam_sound (infer_sound hS₉ hP₁₃ hE hsc hC hA hΓ hA')
      (red_sound hS₉ hP₁₃ hE hsc hC hu hΓ (infer_belowTy hP₁₃ hE hC hA hΓ hA'))
      (infer_sound hS₉ hP₁₃ hE hsc hC hb (ctxBelow_cons.2 ⟨hA', hΓ⟩) (below_lam.1 h).2)
  | _, _, _, .app hf hr ha hd, hΓ, h =>
    have hf' := (below_app.1 h).1
    have ha' := (below_app.1 h).2
    have htf := infer_belowTy hP₁₃ hE hC hf hΓ hf'
    Infer.app_sound (infer_sound hS₉ hP₁₃ hE hsc hC hf hΓ hf') (red_sound hS₉ hP₁₃ hE hsc hC hr hΓ htf)
      (infer_sound hS₉ hP₁₃ hE hsc hC ha hΓ ha')
      (defeq_sound hS₉ hP₁₃ hE hsc hC hd hΓ (infer_belowTy hP₁₃ hE hC ha hΓ ha')
        (belowTy_of_below (belowTy_pi.1 (red_belowTy hP₁₃ hE hC hr hΓ htf)).1))
  | _, _, _, .letE hT hu hv hd hb, hΓ, h =>
    have hT' := (below_letE.1 h).1
    have hv' := (below_letE.1 h).2.1
    Infer.letE_sound (infer_sound hS₉ hP₁₃ hE hsc hC hT hΓ hT')
      (red_sound hS₉ hP₁₃ hE hsc hC hu hΓ (infer_belowTy hP₁₃ hE hC hT hΓ hT'))
      (infer_sound hS₉ hP₁₃ hE hsc hC hv hΓ hv')
      (defeq_sound hS₉ hP₁₃ hE hsc hC hd hΓ (infer_belowTy hP₁₃ hE hC hv hΓ hv') (belowTy_of_below hT'))
      (infer_sound hS₉ hP₁₃ hE hsc hC hb hΓ (below_inst hv' _ 0 (below_letE.1 h).2.2))

end

/-- **The rules with structure eta are sound in every model**, given `ExpandStatement` and `ProjectorsBelowStatement`. -/
theorem soundClaims (hS₉ : ExpandStatement.{u}) (hP₁₃ : ProjectorsBelowStatement) : SoundClaims.{u} :=
  fun _ _ _ _ _ _ hE hsc hC =>
    ⟨red_sound hS₉ hP₁₃ hE hsc hC, defeq_sound hS₉ hP₁₃ hE hsc hC, infer_sound hS₉ hP₁₃ hE hsc hC⟩

end BoundedFragment.Eta
