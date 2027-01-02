/-
SPDX-License-Identifier: Apache-2.0
Changed copy, by way of Fragment/Sound.lean, of con-leche's whitepaper/Fragment/Sound.lean (github.com/leanprover/con-leche at 4d39834,
Apache License 2.0). Part of finite-tower 0.4.0.
-/
import FiniteTower.Model.SoundIota

/-!
# Soundness: a derivation gives its claim

One mutual induction over the six relations, a lemma for each rule (`SoundBase`, `SoundIota`).
-/

namespace FiniteTower
open Fragment
open TowerLib TowerIndLib

universe u

variable {V : Type u} [TowerLib V] {adm : Name → List Nat → Prop} {env : Env} {m : EnvModel V adm env} {φ : Name → Nat}

/-! ## The mutual induction -/

mutual

/-- A reduction keeps the denotation of a subject that is not the point. -/
theorem red_sound [LevelOracle] {Γ : List Expr} {e e' : Expr} (h : Red (top (V := V)) adm env Γ e e') : RedSem m φ Γ e e' := by
  exact
    match h with
    | .refl => Red.refl_sound
    | .trans h₁ h₂ => Red.trans_sound (red_sound h₁) (red_sound h₂)
    | .appFn h => Red.appFn_sound (red_sound h)
    | .beta => Red.beta_sound
    | .zeta => Red.zeta_sound
    | .delta hfind hv hls => Red.delta_sound hfind hv hls
    | .iota hfind hkind hus hlen hpis hmaj hmeq hrl hctor hinst hcij husj hmlen hpis' hresM
        hIM hDM hdoms' htys' hI' hD' hlv hP hres hshape hrps hX =>
      Red.iota_sound rfl rfl hfind hkind hus hlen hpis (red_sound hmaj) hmeq hrl hctor hinst hcij husj
        hmlen hpis' hresM (infer_sound hIM) (subty_sound hDM)
        hdoms' htys' (fun p hp => infer_sound (hI' p hp)) (fun p hp => subty_sound (hD' p hp))
        hlv (fun p hp => defeq_sound (hP p hp)) hres hshape hrps
        (fun p hp => defeq_sound (hX p hp))
    | .iotaProp hfind hkind hus hlen hpis hmaj hmeq hrl hctor hinst hcij husj hadm
        hmlen hpis' hresM
        hdoms' htys' hI' hD' hlv hP hres hshape hrps hX hI hlsI hpisI hsort hu =>
      Red.iotaProp_sound rfl rfl hfind hkind hus hlen hpis (red_sound hmaj) hmeq hrl hctor hinst hcij husj
        (hadm φ) hmlen hpis' hresM hdoms' htys' (fun p hp => infer_sound (hI' p hp))
        (fun p hp => subty_sound (hD' p hp)) hlv (fun p hp => defeq_sound (hP p hp)) hres hshape hrps
        (fun p hp => defeq_sound (hX p hp)) hI hlsI hpisI hsort hu
    | .iotaSlot hfind hkind hus hlen hpis hmaj hmeq hrl hctor hinst hcij husj hadm
        hmlen hpis' hresM
        hdoms' htys' hI' hD' hlv hP hres hshape hrps hX =>
      Red.iotaSlot_sound rfl rfl hfind hkind hus hlen hpis (red_sound hmaj) hmeq hrl hctor hinst hcij husj
        (hadm φ) hmlen hpis' hresM hdoms' htys' (fun p hp => infer_sound (hI' p hp))
        (fun p hp => subty_sound (hD' p hp)) hlv (fun p hp => defeq_sound (hP p hp)) hres hshape hrps
        (fun p hp => defeq_sound (hX p hp))
    | .iotaStrict hfind hkind hus hlen hpis hmaj hmeq hrl hctor hinst hcij husj hmlen hpis'
        hresM hdM hI₀ hk₀ hls₀ hd₀ hpis₀ hlvl hlv hP hres hshape hrps hX =>
      Red.iotaStrict_sound rfl rfl hfind hkind hus hlen hpis (red_sound hmaj) hmeq hrl hctor hinst
        hcij husj hmlen hpis' hresM hdM hI₀ hk₀ hls₀ hd₀ hpis₀ hlvl hlv
        (fun p hp => defeq_sound (hP p hp)) hres hshape hrps (fun p hp => defeq_sound (hX p hp))
    | .iotaK hfind hkind hus hlen hpis hrl hk _ _ _ _ =>
      Red.iotaK_sound hfind hkind hus hlen hpis hrl hk

/-- Definitionally equal terms denote alike, unless one is the point. -/
theorem defeq_sound [LevelOracle] {Γ : List Expr} {a b : Expr} (h : DefEq (top (V := V)) adm env Γ a b) : DefEqSem m φ Γ a b := by
  exact
    match h with
    | .refl => DefEq.refl_sound
    | .symm h => DefEq.symm_sound (defeq_sound h)
    | .redL hr h => DefEq.redL_sound (red_sound hr) (defeq_sound h)
    | .sort h => DefEq.sort_sound h
    | .const h => DefEq.const_sound h
    | .pi hA hB => DefEq.pi_sound (defeq_sound hA) (defeq_sound hB)
    | .lam hA hb ht₁ ht₂ ht =>
      DefEq.lam_sound (defeq_sound hA) (defeq_sound hb) (infer_sound ht₁) (infer_sound ht₂)
        (subty_sound ht)
    | .lamProp hA hb hs hu hu0 =>
      DefEq.lamProp_sound (defeq_sound hA) (defeq_sound hb) (infer_sound hs) (red_sound hu) hu0
    | .etaProp htb hr hA hbody hs hu hu0 =>
      DefEq.etaProp_sound (infer_sound htb) (red_sound hr) (defeq_sound hA) (defeq_sound hbody)
        (infer_sound hs) (red_sound hu) hu0
    | .lamConst hA hb hc₁ hc₂ =>
      DefEq.lamConst_sound (defeq_sound hA) (defeq_sound hb) hc₁ hc₂
    | .appIn hf hI hr ha =>
      DefEq.appIn_sound (defeq_sound hf) (infer_sound hI) (red_sound hr) (defeqIn_sound ha)
    | .app hf ha => DefEq.app_sound (defeq_sound hf) (defeq_sound ha)
    | .eta htb hr hA hbody ht₁ htB =>
      DefEq.eta_sound (fun ρ hs _ _ => (infer_sound htb ρ hs).2) (red_sound hr) (defeq_sound hA)
        (defeq_sound hbody) (infer_sound ht₁) (subty_sound htB)
    | .eta' htb hr hA hbody ht₁ htB =>
      DefEq.eta_rev_sound (fun ρ hs _ _ => (infer_sound htb ρ hs).2) (red_sound hr) (defeq_sound hA)
        (defeq_sound hbody) (infer_sound ht₁) (subty_sound htB)
    | .proofIrrel hta htta hu hu0 _ _ _ _ =>
      DefEq.proofIrrel_sound (infer_sound hta) (infer_sound htta) (red_sound hu) hu0
    | .lams h => DefEq.lams_sound (defeqLams_sound h)

/-- The same for telescopes of lambdas, without the exception. -/
theorem defeqLams_sound [LevelOracle] {Γ : List Expr} {a b : Expr} (h : DefEqLams (top (V := V)) adm env Γ a b) : LamsSem m φ Γ a b := by
  exact
    match h with
    | .refl => DefEqLams.refl_sound
    | .inner hA hb ht₁ ht₂ ht =>
      DefEqLams.inner_sound (defeq_sound hA) (defeq_sound hb) (infer_sound ht₁) (infer_sound ht₂)
        (subty_sound ht)
    | .outer hA hb => DefEqLams.outer_sound (defeq_sound hA) (defeqLams_sound hb)

/-- Two members of one type that are equal at it denote alike. -/
theorem defeqIn_sound [LevelOracle] {Γ : List Expr} {T a b : Expr} (h : DefEqIn (top (V := V)) adm env Γ T a b) : DefEqInSem m φ Γ T a b := by
  exact
    match h with
    | .of h => DefEqIn.of_sound (defeq_sound h)
    | .symm h => DefEqIn.symm_sound (defeqIn_sound h)
    | .lam hr hb => DefEqIn.lam_sound (red_sound hr) (defeqIn_sound hb)
    | .eta hr hb => DefEqIn.eta_sound (red_sound hr) (defeqIn_sound hb)

/-- **An inferred type is a type, and the term is a member of it.** -/
theorem infer_sound [LevelOracle] {Γ : List Expr} {e T : Expr} (h : Infer (top (V := V)) adm env Γ e T) : InferSem m φ Γ e T := by
  exact
    match h with
    | .bvar h => Infer.bvar_sound h
    | .sort huw hw => Infer.sort_sound huw hw
    | .const hfind hls hadm => Infer.const_sound hfind hls (hadm φ)
    | .pi hA hu hB hv hh =>
      Infer.pi_sound (infer_sound hA) (red_sound hu) (infer_sound hB) (red_sound hv) hh
    | .lam hA hu huN hb =>
      Infer.lam_sound (infer_sound hA) (red_sound hu) huN (infer_sound hb)
    | .app hf hr ha hd =>
      Infer.app_sound (infer_sound hf) (red_sound hr) (infer_sound ha) (subty_sound hd)
    | .letE hT hu hv hd hb =>
      Infer.letE_sound (infer_sound hT) (red_sound hu) (infer_sound hv) (subty_sound hd)
        (infer_sound hb)

/-- A part of a type denotes a part of its set. -/
theorem subty_sound [LevelOracle] {Γ : List Expr} {a b : Expr} (h : SubTy (top (V := V)) adm env Γ a b) : SubTySem m φ Γ a b := by
  exact
    match h with
    | .of h => SubTy.of_sound (defeq_sound h)
    | .sort h => SubTy.sort_sound h
    | .redL hr h => SubTy.redL_sound (red_sound hr) (subty_sound h)
    | .redR hr h => SubTy.redR_sound (red_sound hr) (subty_sound h)
    | .pi hA hB => SubTy.pi_sound (defeq_sound hA) (subty_sound hB)

end

/-- **The closed corollary**: a closed term that has a type denotes a member of what the type denotes, in every model of the environment. -/
theorem closed_infer [LevelOracle] (m : EnvModel V adm env) (φ : Name → Nat) {e T : Expr}
    (h : Infer (top (V := V)) adm env [] e T) (ρ : Nat → V) :
    WellDenoted adm m.M φ ρ e ∧ WellDenoted adm m.M φ ρ T ∧ IsTy (interp m.M φ ρ T) ∧ interp m.M φ ρ e ∈ˢ interp m.M φ ρ T := by
  exact infer_sound (m := m) (φ := φ) h ρ (Sat_nil adm m.M φ ρ)

end FiniteTower
