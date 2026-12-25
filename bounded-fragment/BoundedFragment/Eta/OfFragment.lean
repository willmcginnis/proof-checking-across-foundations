/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: the theorems speak of con-leche's five relations, Rules.lean of its proof fragment at con-leche 4d39834, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche, constructor by constructor.)
Parts of this file restate con-leche's text.
Part of bounded-fragment. New: con-leche's rules are contained in the rules with structure eta.
-/
import BoundedFragment.Eta.Rules

/-!
# con-leche's rules are contained in the rules with structure eta

One mutual induction over con-leche's five relations. Every constructor goes to the constructor of the same name; `Eta.Red.etaStruct` is never used.
-/

namespace BoundedFragment.Eta
open Fragment

variable [LevelOracle] {env : Env}

mutual

/-- What con-leche's rules reduce, these reduce. -/
theorem red_of_fragment : ∀ {Γ : List Expr} {e e' : Expr}, Fragment.Red env Γ e e' → Red env Γ e e'
  | _, _, _, .refl => .refl
  | _, _, _, .trans h₁ h₂ => .trans (red_of_fragment h₁) (red_of_fragment h₂)
  | _, _, _, .appFn h => .appFn (red_of_fragment h)
  | _, _, _, .beta => .beta
  | _, _, _, .zeta => .zeta
  | _, _, _, .delta h₁ h₂ h₃ => .delta h₁ h₂ h₃
  | _, _, _, .iota hfind hkind hus hlen hpis hmaj hmeq hrl hctor hinst hcij husj hmlen hpis' hresM
      hIM hDM hdoms' htys' hI' hD' hlv hP hres hshape hrps hX =>
    .iota hfind hkind hus hlen hpis (red_of_fragment hmaj) hmeq hrl hctor hinst hcij husj hmlen hpis' hresM
      (infer_of_fragment hIM) (defeq_of_fragment hDM) hdoms' htys' (fun p hp => infer_of_fragment (hI' p hp))
      (fun p hp => defeq_of_fragment (hD' p hp)) hlv (fun p hp => defeq_of_fragment (hP p hp)) hres hshape hrps
      (fun p hp => defeq_of_fragment (hX p hp))
  | _, _, _, .iotaProp hfind hkind hus hlen hpis hmaj hmeq hrl hctor hinst hcij husj hmlen hpis' hresM
      hdoms' htys' hI' hD' hlv hP hres hshape hrps hX hI hlsI hpisI hsort hu =>
    .iotaProp hfind hkind hus hlen hpis (red_of_fragment hmaj) hmeq hrl hctor hinst hcij husj hmlen hpis' hresM
      hdoms' htys' (fun p hp => infer_of_fragment (hI' p hp)) (fun p hp => defeq_of_fragment (hD' p hp)) hlv
      (fun p hp => defeq_of_fragment (hP p hp)) hres hshape hrps (fun p hp => defeq_of_fragment (hX p hp))
      hI hlsI hpisI hsort hu
  | _, _, _, .iotaNested hfind hkind hus hlen hpis hmaj hmeq hrl hctor hinst hcij hcijk husj hmlen
      hpis' hresM hIM hDM hdoms' htys' hI' hD' hlv hpl hP hres hshape hrps hX =>
    .iotaNested hfind hkind hus hlen hpis (red_of_fragment hmaj) hmeq hrl hctor hinst hcij hcijk husj hmlen
      hpis' hresM (infer_of_fragment hIM) (defeq_of_fragment hDM) hdoms' htys'
      (fun p hp => infer_of_fragment (hI' p hp)) (fun p hp => defeq_of_fragment (hD' p hp)) hlv hpl
      (fun p hp => defeq_of_fragment (hP p hp)) hres hshape hrps (fun p hp => defeq_of_fragment (hX p hp))
  | _, _, _, .iotaSlot hfind hkind hus hlen hpis hmaj hmeq hrl hctor hinst hcij husj hmlen hpis' hresM
      hdoms' htys' hI' hD' hlv hP hres hshape hrps hX =>
    .iotaSlot hfind hkind hus hlen hpis (red_of_fragment hmaj) hmeq hrl hctor hinst hcij husj hmlen hpis' hresM
      hdoms' htys' (fun p hp => infer_of_fragment (hI' p hp)) (fun p hp => defeq_of_fragment (hD' p hp)) hlv
      (fun p hp => defeq_of_fragment (hP p hp)) hres hshape hrps (fun p hp => defeq_of_fragment (hX p hp))
  | _, _, _, .iotaNestedSlot hfind hkind hus hlen hpis hmaj hmeq hrl hctor hinst hcij hcijk husj hmlen
      hpis' hresM hdoms' htys' hI' hD' hlv hpl hP hres hshape hrps hX =>
    .iotaNestedSlot hfind hkind hus hlen hpis (red_of_fragment hmaj) hmeq hrl hctor hinst hcij hcijk husj hmlen
      hpis' hresM hdoms' htys' (fun p hp => infer_of_fragment (hI' p hp)) (fun p hp => defeq_of_fragment (hD' p hp))
      hlv hpl (fun p hp => defeq_of_fragment (hP p hp)) hres hshape hrps (fun p hp => defeq_of_fragment (hX p hp))
  | _, _, _, .iotaStrict hfind hkind hus hlen hpis hmaj hmeq hrl hctor hinst hcij husj hmlen hpis'
      hresM hdM hI₀ hk₀ hls₀ hd₀ hpis₀ hlvl hlv hP hres hshape hrps hX =>
    .iotaStrict hfind hkind hus hlen hpis (red_of_fragment hmaj) hmeq hrl hctor hinst hcij husj hmlen hpis'
      hresM hdM hI₀ hk₀ hls₀ hd₀ hpis₀ hlvl hlv (fun p hp => defeq_of_fragment (hP p hp)) hres hshape hrps
      (fun p hp => defeq_of_fragment (hX p hp))
  | _, _, _, .iotaNestedStrict hfind hkind hus hlen hpis hmaj hmeq hrl hctor hinst hcij hcijk husj
      hmlen hpis' hresM hdM hI₀ hk₀ hls₀ hd₀ hpis₀ hlvl hlv hpl hP hres hshape hrps hX =>
    .iotaNestedStrict hfind hkind hus hlen hpis (red_of_fragment hmaj) hmeq hrl hctor hinst hcij hcijk husj
      hmlen hpis' hresM hdM hI₀ hk₀ hls₀ hd₀ hpis₀ hlvl hlv hpl (fun p hp => defeq_of_fragment (hP p hp))
      hres hshape hrps (fun p hp => defeq_of_fragment (hX p hp))
  | _, _, _, .iotaK hfind hkind hus hlen hpis hrl hk hI hR hF hD =>
    .iotaK hfind hkind hus hlen hpis hrl hk (infer_of_fragment hI) (red_of_fragment hR) (infer_of_fragment hF)
      (defeq_of_fragment hD)

/-- What con-leche's rules find equal, these find equal. -/
theorem defeq_of_fragment : ∀ {Γ : List Expr} {a b : Expr}, Fragment.DefEq env Γ a b → DefEq env Γ a b
  | _, _, _, .refl => .refl
  | _, _, _, .symm h => .symm (defeq_of_fragment h)
  | _, _, _, .redL hr h => .redL (red_of_fragment hr) (defeq_of_fragment h)
  | _, _, _, .sort h => .sort h
  | _, _, _, .const h => .const h
  | _, _, _, .pi hA hB => .pi (defeq_of_fragment hA) (defeq_of_fragment hB)
  | _, _, _, .lam hA hb ht₁ ht₂ ht =>
    .lam (defeq_of_fragment hA) (defeq_of_fragment hb) (infer_of_fragment ht₁) (infer_of_fragment ht₂) (defeq_of_fragment ht)
  | _, _, _, .lamProp hA hb hs hu hu0 =>
    .lamProp (defeq_of_fragment hA) (defeq_of_fragment hb) (infer_of_fragment hs) (red_of_fragment hu) hu0
  | _, _, _, .lamConst hA hb h₁ h₂ => .lamConst (defeq_of_fragment hA) (defeq_of_fragment hb) h₁ h₂
  | _, _, _, .etaProp htb hr hA hb hs hu hu0 =>
    .etaProp (infer_of_fragment htb) (red_of_fragment hr) (defeq_of_fragment hA) (defeq_of_fragment hb)
      (infer_of_fragment hs) (red_of_fragment hu) hu0
  | _, _, _, .appIn hf hI hr ha =>
    .appIn (defeq_of_fragment hf) (infer_of_fragment hI) (red_of_fragment hr) (defeqIn_of_fragment ha)
  | _, _, _, .app hf ha => .app (defeq_of_fragment hf) (defeq_of_fragment ha)
  | _, _, _, .eta htb hr hA hb ht₁ htB =>
    .eta (infer_of_fragment htb) (red_of_fragment hr) (defeq_of_fragment hA) (defeq_of_fragment hb)
      (infer_of_fragment ht₁) (defeq_of_fragment htB)
  | _, _, _, .proofIrrel hta htta hu hu0 htb httb hv hv0 =>
    .proofIrrel (infer_of_fragment hta) (infer_of_fragment htta) (red_of_fragment hu) hu0
      (infer_of_fragment htb) (infer_of_fragment httb) (red_of_fragment hv) hv0
  | _, _, _, .lams h => .lams (defeqLams_of_fragment h)

/-- The same for the comparison of λ-telescopes. -/
theorem defeqLams_of_fragment : ∀ {Γ : List Expr} {a b : Expr}, Fragment.DefEqLams env Γ a b → DefEqLams env Γ a b
  | _, _, _, .refl => .refl
  | _, _, _, .inner hA hb ht₁ ht₂ ht =>
    .inner (defeq_of_fragment hA) (defeq_of_fragment hb) (infer_of_fragment ht₁) (infer_of_fragment ht₂) (defeq_of_fragment ht)
  | _, _, _, .outer hA hb => .outer (defeq_of_fragment hA) (defeqLams_of_fragment hb)

/-- The same for the comparison at a known type. -/
theorem defeqIn_of_fragment : ∀ {Γ : List Expr} {T a b : Expr}, Fragment.DefEqIn env Γ T a b → DefEqIn env Γ T a b
  | _, _, _, _, .of h => .of (defeq_of_fragment h)
  | _, _, _, _, .symm h => .symm (defeqIn_of_fragment h)
  | _, _, _, _, .lam hr hb => .lam (red_of_fragment hr) (defeqIn_of_fragment hb)
  | _, _, _, _, .eta hr hb => .eta (red_of_fragment hr) (defeqIn_of_fragment hb)

/-- What con-leche's rules type, these type. -/
theorem infer_of_fragment : ∀ {Γ : List Expr} {e T : Expr}, Fragment.Infer env Γ e T → Infer env Γ e T
  | _, _, _, .bvar h => .bvar h
  | _, _, _, .sort => .sort
  | _, _, _, .const h₁ h₂ => .const h₁ h₂
  | _, _, _, .pi hA hu hB hv => .pi (infer_of_fragment hA) (red_of_fragment hu) (infer_of_fragment hB) (red_of_fragment hv)
  | _, _, _, .lam hA hu hb => .lam (infer_of_fragment hA) (red_of_fragment hu) (infer_of_fragment hb)
  | _, _, _, .app hf hr ha hd => .app (infer_of_fragment hf) (red_of_fragment hr) (infer_of_fragment ha) (defeq_of_fragment hd)
  | _, _, _, .letE hT hu hv hd hb =>
    .letE (infer_of_fragment hT) (red_of_fragment hu) (infer_of_fragment hv) (defeq_of_fragment hd) (infer_of_fragment hb)

end

end BoundedFragment.Eta
