/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only.) Copied from con-leche (github.com/leanprover/con-leche), whitepaper/Fragment/Rules.lean at commit 4d3983423b57b7aa127118e1677517e5b40b959e, Apache-2.0, a copy in bounded-fragment/LICENSE-con-leche, by way of
bounded-fragment/BoundedFragment/Eta/Rules.lean, which adds one constructor, `Red.etaStruct`; MODIFIED: that constructor asks beside its other premises that the switch is on. Every other constructor is con-leche's, word for word.
Part of proved-core 0.15.0 (2026-12-24). Made by a generator of this project, not published, out of bounded-fragment/BoundedFragment/Eta/Rules.lean: do not edit.
-/
import BoundedFragment.Eta.Rules

/-!
# The rules the core works with: con-leche's, with structure eta behind a switch

`Switch.on` says whether structure eta may be used. Off, the five relations are con-leche's own (`Switch/Contains.lean`: `red_to_fragment` and the others). On, they are the rules with structure eta, of which
bounded-fragment/BoundedFragment/Eta/ proves that they are sound. So one core serves both, and what it gives says which rules it rests on.

The switch is an instance argument: a function or a theorem that is said for every switch has `[Switch]`. `Switch.off` is an instance too, of low priority: where no switch is named, it is off.
-/

namespace ProvedCore

/-- May structure eta be used? -/
class Switch where
  on : Bool

/-- No: con-leche's rules and no other. -/
@[reducible, instance low] def Switch.off : Switch := ⟨false⟩

/-- Yes. (Never an instance: whoever wants it names it.) -/
@[reducible] def Switch.withEta : Switch := ⟨true⟩

namespace Sw
open Fragment Expr
open BoundedFragment (IsStructure)
open BoundedFragment.Struct (typeAt fieldTypes expand)

variable [Switch] [LevelOracle]

mutual

inductive Red (env : Env) : List Expr → Expr → Expr → Prop where
  | refl {Γ : List Expr} {e : Expr} : Red env Γ e e
  | trans {Γ : List Expr} {e₁ e₂ e₃ : Expr} :
      Red env Γ e₁ e₂ → Red env Γ e₂ e₃ → Red env Γ e₁ e₃
  | appFn {Γ : List Expr} {f f' a : Expr} :
      Red env Γ f f' → Red env Γ (app f a) (app f' a)
  | beta {Γ : List Expr} {A b a : Expr} :
      Red env Γ (app (lam A b) a) (b.inst a)
  | zeta {Γ : List Expr} {T v b : Expr} :
      Red env Γ (letE T v b) (b.inst v)
  | delta {Γ : List Expr} {c : Name} {ls : List Level} {ci : ConstInfo} {v : Expr} :
      env.find? c = some ci → ci.value? = some v →
      ls.length = ci.lparams.length →
      Red env Γ (const c ls) (v.instL ci.lparams ls)
  | iota {Γ : List Expr} {c : Name} {us : List Level} {ci : ConstInfo}
      {numParams numMotives numMinors numIndices : Nat} {rules : List RecRule}
      {args : List Expr} {major : Expr} {cj : Name} {usj : List Level}
      {cij : ConstInfo} {margs : List Expr} {rl : RecRule}
      {dM bM tM : Expr} {doms' tys' : List Expr}
      {residual : Expr} {I : Name} {lsI : List Level} {rps ridx : List Expr} :
      env.find? c = some ci →
      ci.kind = .recursor numParams numMotives numMinors numIndices rules →
      us.length = ci.lparams.length →
      args.length = numParams + numMotives + numMinors + numIndices + 1 →
      ci.type.hasPis (numParams + numMotives + numMinors + numIndices + 1) = true →
      Red env Γ (args.getD (numParams + numMotives + numMinors + numIndices) (bvar 0))
        major →
      major = mkAppN (const cj usj) margs →
      rl ∈ rules → rl.ctor = cj → rl.inst = none →
      env.find? cj = some cij →
      usj.length = cij.lparams.length →
      margs.length = numParams + rl.nfields →
      cij.type.hasPis (numParams + rl.nfields) = true →
      -- the major's slot certificate (the recursor's spine before it needs none)
      piResidual (ci.type.instL ci.lparams us)
        (args.take (numParams + numMotives + numMinors + numIndices)) = some (pi dM bM) →
      Infer env Γ major tM → DefEq env Γ tM dM →
      -- the constructor's telescope certificate
      piDomains (cij.type.instL cij.lparams usj) margs = some doms' →
      tys'.length = doms'.length →
      (∀ p ∈ margs.zip tys', Infer env Γ p.1 p.2) →
      (∀ p ∈ tys'.zip doms', DefEq env Γ p.1 p.2) →
      -- the constructor's levels, parameters and residual indices against the recursor's
      Level.eqList usj (us.drop (us.length - usj.length)) = true →
      (∀ p ∈ (margs.take numParams).zip (args.take numParams), DefEq env Γ p.1 p.2) →
      piResidual (cij.type.instL cij.lparams usj) margs = some residual →
      residual = mkAppN (const I lsI) (rps ++ ridx) →
      rps.length = numParams →
      (∀ p ∈ ridx.zip ((args.take (numParams + numMotives + numMinors + numIndices)).drop
        (numParams + numMotives + numMinors)), DefEq env Γ p.1 p.2) →
      Red env Γ (mkAppN (const c us) args)
        (mkAppN (rl.rhs.instL ci.lparams us)
          (args.take (numParams + numMotives + numMinors) ++ margs.drop numParams))
  | iotaProp {Γ : List Expr} {c : Name} {us : List Level} {ci : ConstInfo}
      {numParams numMotives numMinors numIndices : Nat} {rules : List RecRule}
      {args : List Expr} {major : Expr} {cj : Name} {usj : List Level}
      {cij : ConstInfo} {margs : List Expr} {rl : RecRule}
      {dM bM : Expr} {doms' tys' : List Expr}
      {residual : Expr} {I : Name} {lsI : List Level} {rps ridx : List Expr}
      {Ii : ConstInfo} {u : Level} :
      env.find? c = some ci →
      ci.kind = .recursor numParams numMotives numMinors numIndices rules →
      us.length = ci.lparams.length →
      args.length = numParams + numMotives + numMinors + numIndices + 1 →
      ci.type.hasPis (numParams + numMotives + numMinors + numIndices + 1) = true →
      Red env Γ (args.getD (numParams + numMotives + numMinors + numIndices) (bvar 0))
        major →
      major = mkAppN (const cj usj) margs →
      rl ∈ rules → rl.ctor = cj → rl.inst = none →
      env.find? cj = some cij →
      usj.length = cij.lparams.length →
      margs.length = numParams + rl.nfields →
      cij.type.hasPis (numParams + rl.nfields) = true →
      -- the major's slot, located but not certified
      piResidual (ci.type.instL ci.lparams us)
        (args.take (numParams + numMotives + numMinors + numIndices)) = some (pi dM bM) →
      -- the constructor's telescope certificate
      piDomains (cij.type.instL cij.lparams usj) margs = some doms' →
      tys'.length = doms'.length →
      (∀ p ∈ margs.zip tys', Infer env Γ p.1 p.2) →
      (∀ p ∈ tys'.zip doms', DefEq env Γ p.1 p.2) →
      -- the constructor's levels, parameters and residual indices against the recursor's
      Level.eqList usj (us.drop (us.length - usj.length)) = true →
      (∀ p ∈ (margs.take numParams).zip (args.take numParams), DefEq env Γ p.1 p.2) →
      piResidual (cij.type.instL cij.lparams usj) margs = some residual →
      residual = mkAppN (const I lsI) (rps ++ ridx) →
      rps.length = numParams →
      (∀ p ∈ ridx.zip ((args.take (numParams + numMotives + numMinors + numIndices)).drop
        (numParams + numMotives + numMinors)), DefEq env Γ p.1 p.2) →
      -- the constructor's family is a proposition at every valuation
      env.find? I = some Ii →
      lsI.length = Ii.lparams.length →
      Ii.type.hasPis (rps ++ ridx).length = true →
      piResidual (Ii.type.instL Ii.lparams lsI) (rps ++ ridx) = some (sort u) →
      LevelOracle.eq u .zero = true →
      Red env Γ (mkAppN (const c us) args)
        (mkAppN (rl.rhs.instL ci.lparams us)
          (args.take (numParams + numMotives + numMinors) ++ margs.drop numParams))
  | iotaNested {Γ : List Expr} {c : Name} {us : List Level} {ci : ConstInfo}
      {numParams numMotives numMinors numIndices : Nat} {rules : List RecRule}
      {args : List Expr} {major : Expr} {cj : Name} {usj : List Level}
      {cij : ConstInfo} {I' : Name} {nPc nfj : Nat} {margs : List Expr} {rl : RecRule}
      {lvs : List Level} {pinst : List Expr}
      {dM bM tM : Expr} {doms' tys' : List Expr}
      {residual : Expr} {I : Name} {lsI : List Level} {rps ridx : List Expr} :
      env.find? c = some ci →
      ci.kind = .recursor numParams numMotives numMinors numIndices rules →
      us.length = ci.lparams.length →
      args.length = numParams + numMotives + numMinors + numIndices + 1 →
      ci.type.hasPis (numParams + numMotives + numMinors + numIndices + 1) = true →
      Red env Γ (args.getD (numParams + numMotives + numMinors + numIndices) (bvar 0))
        major →
      major = mkAppN (const cj usj) margs →
      rl ∈ rules → rl.ctor = cj → rl.inst = some (lvs, pinst) →
      env.find? cj = some cij →
      cij.kind = .ctor I' nPc nfj →
      usj.length = cij.lparams.length →
      margs.length = nPc + rl.nfields →
      cij.type.hasPis (nPc + rl.nfields) = true →
      piResidual (ci.type.instL ci.lparams us)
        (args.take (numParams + numMotives + numMinors + numIndices)) = some (pi dM bM) →
      Infer env Γ major tM → DefEq env Γ tM dM →
      piDomains (cij.type.instL cij.lparams usj) margs = some doms' →
      tys'.length = doms'.length →
      (∀ p ∈ margs.zip tys', Infer env Γ p.1 p.2) →
      (∀ p ∈ tys'.zip doms', DefEq env Γ p.1 p.2) →
      -- the constructor's levels and parameters against the stored instantiation
      Level.eqList usj (lvs.map (Level.subst ci.lparams us)) = true →
      pinst.length = nPc →
      (∀ p ∈ (margs.take nPc).zip
        (pinst.map fun e => instChain (e.instL ci.lparams us) (args.take numParams)),
        DefEq env Γ p.1 p.2) →
      piResidual (cij.type.instL cij.lparams usj) margs = some residual →
      residual = mkAppN (const I lsI) (rps ++ ridx) →
      rps.length = nPc →
      (∀ p ∈ ridx.zip ((args.take (numParams + numMotives + numMinors + numIndices)).drop
        (numParams + numMotives + numMinors)), DefEq env Γ p.1 p.2) →
      Red env Γ (mkAppN (const c us) args)
        (mkAppN (rl.rhs.instL ci.lparams us)
          (args.take (numParams + numMotives + numMinors) ++ margs.drop nPc))

  | iotaSlot {Γ : List Expr} {c : Name} {us : List Level} {ci : ConstInfo}
      {numParams numMotives numMinors numIndices : Nat} {rules : List RecRule}
      {args : List Expr} {major : Expr} {cj : Name} {usj : List Level}
      {cij : ConstInfo} {margs : List Expr} {rl : RecRule}
      {dM bM : Expr} {doms' tys' : List Expr}
      {residual : Expr} {I : Name} {lsI : List Level} {rps ridx : List Expr} :
      env.find? c = some ci →
      ci.kind = .recursor numParams numMotives numMinors numIndices rules →
      us.length = ci.lparams.length →
      args.length = numParams + numMotives + numMinors + numIndices + 1 →
      ci.type.hasPis (numParams + numMotives + numMinors + numIndices + 1) = true →
      Red env Γ (args.getD (numParams + numMotives + numMinors + numIndices) (bvar 0))
        major →
      major = mkAppN (const cj usj) margs →
      rl ∈ rules → rl.ctor = cj → rl.inst = none →
      env.find? cj = some cij →
      usj.length = cij.lparams.length →
      margs.length = numParams + rl.nfields →
      cij.type.hasPis (numParams + rl.nfields) = true →
      -- the major's slot, located but not certified
      piResidual (ci.type.instL ci.lparams us)
        (args.take (numParams + numMotives + numMinors + numIndices)) = some (pi dM bM) →
      -- the constructor's telescope certificate
      piDomains (cij.type.instL cij.lparams usj) margs = some doms' →
      tys'.length = doms'.length →
      (∀ p ∈ margs.zip tys', Infer env Γ p.1 p.2) →
      (∀ p ∈ tys'.zip doms', DefEq env Γ p.1 p.2) →
      -- the constructor's levels, parameters and residual indices against the recursor's
      Level.eqList usj (us.drop (us.length - usj.length)) = true →
      (∀ p ∈ (margs.take numParams).zip (args.take numParams), DefEq env Γ p.1 p.2) →
      piResidual (cij.type.instL cij.lparams usj) margs = some residual →
      residual = mkAppN (const I lsI) (rps ++ ridx) →
      rps.length = numParams →
      (∀ p ∈ ridx.zip ((args.take (numParams + numMotives + numMinors + numIndices)).drop
        (numParams + numMotives + numMinors)), DefEq env Γ p.1 p.2) →
      Red env Γ (mkAppN (const c us) args)
        (mkAppN (rl.rhs.instL ci.lparams us)
          (args.take (numParams + numMotives + numMinors) ++ margs.drop numParams))
  | iotaNestedSlot {Γ : List Expr} {c : Name} {us : List Level} {ci : ConstInfo}
      {numParams numMotives numMinors numIndices : Nat} {rules : List RecRule}
      {args : List Expr} {major : Expr} {cj : Name} {usj : List Level}
      {cij : ConstInfo} {I' : Name} {nPc nfj : Nat} {margs : List Expr} {rl : RecRule}
      {lvs : List Level} {pinst : List Expr}
      {dM bM : Expr} {doms' tys' : List Expr}
      {residual : Expr} {I : Name} {lsI : List Level} {rps ridx : List Expr} :
      env.find? c = some ci →
      ci.kind = .recursor numParams numMotives numMinors numIndices rules →
      us.length = ci.lparams.length →
      args.length = numParams + numMotives + numMinors + numIndices + 1 →
      ci.type.hasPis (numParams + numMotives + numMinors + numIndices + 1) = true →
      Red env Γ (args.getD (numParams + numMotives + numMinors + numIndices) (bvar 0))
        major →
      major = mkAppN (const cj usj) margs →
      rl ∈ rules → rl.ctor = cj → rl.inst = some (lvs, pinst) →
      env.find? cj = some cij →
      cij.kind = .ctor I' nPc nfj →
      usj.length = cij.lparams.length →
      margs.length = nPc + rl.nfields →
      cij.type.hasPis (nPc + rl.nfields) = true →
      piResidual (ci.type.instL ci.lparams us)
        (args.take (numParams + numMotives + numMinors + numIndices)) = some (pi dM bM) →
      piDomains (cij.type.instL cij.lparams usj) margs = some doms' →
      tys'.length = doms'.length →
      (∀ p ∈ margs.zip tys', Infer env Γ p.1 p.2) →
      (∀ p ∈ tys'.zip doms', DefEq env Γ p.1 p.2) →
      -- the constructor's levels and parameters against the stored instantiation
      Level.eqList usj (lvs.map (Level.subst ci.lparams us)) = true →
      pinst.length = nPc →
      (∀ p ∈ (margs.take nPc).zip
        (pinst.map fun e => instChain (e.instL ci.lparams us) (args.take numParams)),
        DefEq env Γ p.1 p.2) →
      piResidual (cij.type.instL cij.lparams usj) margs = some residual →
      residual = mkAppN (const I lsI) (rps ++ ridx) →
      rps.length = nPc →
      (∀ p ∈ ridx.zip ((args.take (numParams + numMotives + numMinors + numIndices)).drop
        (numParams + numMotives + numMinors)), DefEq env Γ p.1 p.2) →
      Red env Γ (mkAppN (const c us) args)
        (mkAppN (rl.rhs.instL ci.lparams us)
          (args.take (numParams + numMotives + numMinors) ++ margs.drop nPc))
  | iotaStrict {Γ : List Expr} {c : Name} {us : List Level} {ci : ConstInfo}
      {numParams numMotives numMinors numIndices : Nat} {rules : List RecRule}
      {args : List Expr} {major : Expr} {cj : Name} {usj : List Level}
      {cij : ConstInfo} {margs : List Expr} {rl : RecRule}
      {dM bM : Expr} {I₀ : Name} {ls₀ : List Level} {dargs : List Expr} {ci₀ : ConstInfo}
      {nP₀ nI₀ : Nat} {cs₀ : List Name} {S₀ : IndSpec}
      {residual : Expr} {I : Name} {lsI : List Level} {rps ridx : List Expr} :
      env.find? c = some ci →
      ci.kind = .recursor numParams numMotives numMinors numIndices rules →
      us.length = ci.lparams.length →
      args.length = numParams + numMotives + numMinors + numIndices + 1 →
      ci.type.hasPis (numParams + numMotives + numMinors + numIndices + 1) = true →
      Red env Γ (args.getD (numParams + numMotives + numMinors + numIndices) (bvar 0))
        major →
      major = mkAppN (const cj usj) margs →
      rl ∈ rules → rl.ctor = cj → rl.inst = none →
      env.find? cj = some cij →
      usj.length = cij.lparams.length →
      margs.length = numParams + rl.nfields →
      cij.type.hasPis (numParams + rl.nfields) = true →
      -- case 2: the major's domain is a stored family whose sort is never `Prop` at the use
      piResidual (ci.type.instL ci.lparams us)
        (args.take (numParams + numMotives + numMinors + numIndices)) = some (pi dM bM) →
      dM = mkAppN (const I₀ ls₀) dargs →
      env.find? I₀ = some ci₀ → ci₀.kind = .induct nP₀ nI₀ cs₀ S₀ →
      ls₀.length = ci₀.lparams.length → dargs.length = nP₀ + nI₀ →
      ci₀.type.hasPis (nP₀ + nI₀) = true →
      LevelOracle.le (.succ .zero) (S₀.sort.subst ci₀.lparams ls₀) = true →
      -- the constructor's levels, parameters and residual indices against the recursor's
      Level.eqList usj (us.drop (us.length - usj.length)) = true →
      (∀ p ∈ (margs.take numParams).zip (args.take numParams), DefEq env Γ p.1 p.2) →
      piResidual (cij.type.instL cij.lparams usj) margs = some residual →
      residual = mkAppN (const I lsI) (rps ++ ridx) →
      rps.length = numParams →
      (∀ p ∈ ridx.zip ((args.take (numParams + numMotives + numMinors + numIndices)).drop
        (numParams + numMotives + numMinors)), DefEq env Γ p.1 p.2) →
      Red env Γ (mkAppN (const c us) args)
        (mkAppN (rl.rhs.instL ci.lparams us)
          (args.take (numParams + numMotives + numMinors) ++ margs.drop numParams))
  | iotaNestedStrict {Γ : List Expr} {c : Name} {us : List Level} {ci : ConstInfo}
      {numParams numMotives numMinors numIndices : Nat} {rules : List RecRule}
      {args : List Expr} {major : Expr} {cj : Name} {usj : List Level}
      {cij : ConstInfo} {I' : Name} {nPc nfj : Nat} {margs : List Expr} {rl : RecRule}
      {lvs : List Level} {pinst : List Expr}
      {dM bM : Expr} {I₀ : Name} {ls₀ : List Level} {dargs : List Expr} {ci₀ : ConstInfo}
      {nP₀ nI₀ : Nat} {cs₀ : List Name} {S₀ : IndSpec}
      {residual : Expr} {I : Name} {lsI : List Level} {rps ridx : List Expr} :
      env.find? c = some ci →
      ci.kind = .recursor numParams numMotives numMinors numIndices rules →
      us.length = ci.lparams.length →
      args.length = numParams + numMotives + numMinors + numIndices + 1 →
      ci.type.hasPis (numParams + numMotives + numMinors + numIndices + 1) = true →
      Red env Γ (args.getD (numParams + numMotives + numMinors + numIndices) (bvar 0))
        major →
      major = mkAppN (const cj usj) margs →
      rl ∈ rules → rl.ctor = cj → rl.inst = some (lvs, pinst) →
      env.find? cj = some cij →
      cij.kind = .ctor I' nPc nfj →
      usj.length = cij.lparams.length →
      margs.length = nPc + rl.nfields →
      cij.type.hasPis (nPc + rl.nfields) = true →
      -- case 2: the major's domain is a stored family whose sort is never `Prop` at the use
      piResidual (ci.type.instL ci.lparams us)
        (args.take (numParams + numMotives + numMinors + numIndices)) = some (pi dM bM) →
      dM = mkAppN (const I₀ ls₀) dargs →
      env.find? I₀ = some ci₀ → ci₀.kind = .induct nP₀ nI₀ cs₀ S₀ →
      ls₀.length = ci₀.lparams.length → dargs.length = nP₀ + nI₀ →
      ci₀.type.hasPis (nP₀ + nI₀) = true →
      LevelOracle.le (.succ .zero) (S₀.sort.subst ci₀.lparams ls₀) = true →
      -- the constructor's levels and parameters against the stored instantiation
      Level.eqList usj (lvs.map (Level.subst ci.lparams us)) = true →
      pinst.length = nPc →
      (∀ p ∈ (margs.take nPc).zip
        (pinst.map fun e => instChain (e.instL ci.lparams us) (args.take numParams)),
        DefEq env Γ p.1 p.2) →
      piResidual (cij.type.instL cij.lparams usj) margs = some residual →
      residual = mkAppN (const I lsI) (rps ++ ridx) →
      rps.length = nPc →
      (∀ p ∈ ridx.zip ((args.take (numParams + numMotives + numMinors + numIndices)).drop
        (numParams + numMotives + numMinors)), DefEq env Γ p.1 p.2) →
      Red env Γ (mkAppN (const c us) args)
        (mkAppN (rl.rhs.instL ci.lparams us)
          (args.take (numParams + numMotives + numMinors) ++ margs.drop nPc))
  | iotaK {Γ : List Expr} {c : Name} {us : List Level} {ci : ConstInfo}
      {numParams numMotives numMinors numIndices : Nat} {rules : List RecRule}
      {args : List Expr} {rl : RecRule} {tM : Expr} {I : Name} {lsI : List Level}
      {targs : List Expr} {tF : Expr} :
      env.find? c = some ci →
      ci.kind = .recursor numParams numMotives numMinors numIndices rules →
      us.length = ci.lparams.length →
      args.length = numParams + numMotives + numMinors + numIndices + 1 →
      ci.type.hasPis (numParams + numMotives + numMinors + numIndices + 1) = true →
      rl ∈ rules → rl.k = true →
      -- K's type check on the major as it stands (a verdict test, consumed by no claim)
      Infer env Γ (args.getD (numParams + numMotives + numMinors + numIndices) (bvar 0)) tM →
      Red env Γ tM (mkAppN (const I lsI) targs) →
      Infer env Γ (mkAppN (const rl.ctor lsI) (targs.take numParams)) tF →
      DefEq env Γ tF (mkAppN (const I lsI) targs) →
      Red env Γ (mkAppN (const c us) args)
        (mkAppN (rl.rhs.instL ci.lparams us) (args.take (numParams + numMotives + numMinors)))
  -- NEW, not con-leche's: structure eta
  | etaStruct {Γ : List Expr} {S : IndSpec} {c : CtorSpec} {ls : List Level} {ps : List Expr} {us : List Level} {t tt : Expr} {ss : List Expr} :
      Switch.on = true →
      IsStructure env S c → c.recFields = [] →
      ls.length = S.lparams.length → ps.length = S.nP → us.length = c.fields.length →
      -- the type is not a proposition at all level values
      LevelOracle.eq (S.sort.subst S.lparams ls) .zero = false →
      -- each field's sort is at most the structure's; the recursor goes into every sort, or all fields are propositions
      (∀ u ∈ us, LevelOracle.le u (S.sort.subst S.lparams ls) = true) →
      (S.large = true ∨ ∀ u ∈ us, LevelOracle.eq u .zero = true) →
      -- `t : S.{ls} ps`
      Infer env Γ t tt → Red env Γ tt (typeAt S ls ps) →
      -- each field's type, at a variable `x : S.{ls} ps`, has the sort given for it
      ss.length = us.length →
      (∀ p ∈ (fieldTypes S c ls ps us).zip ss, Infer env (typeAt S ls ps :: Γ) p.1 p.2) →
      (∀ p ∈ ss.zip us, Red env (typeAt S ls ps :: Γ) p.1 (sort p.2)) →
      Red env Γ t (expand S c ls ps us t)

inductive DefEq (env : Env) : List Expr → Expr → Expr → Prop where
  | refl {Γ : List Expr} {a : Expr} : DefEq env Γ a a
  | symm {Γ : List Expr} {a b : Expr} : DefEq env Γ a b → DefEq env Γ b a
  | redL {Γ : List Expr} {a a' b : Expr} :
      Red env Γ a a' → DefEq env Γ a' b → DefEq env Γ a b
  | sort {Γ : List Expr} {u v : Level} :
      LevelOracle.eq u v = true → DefEq env Γ (sort u) (sort v)
  | const {Γ : List Expr} {c : Name} {ls ls' : List Level} :
      Level.eqList ls ls' = true → DefEq env Γ (const c ls) (const c ls')
  | pi {Γ : List Expr} {A₁ B₁ A₂ B₂ : Expr} :
      DefEq env Γ A₁ A₂ → DefEq env (A₂ :: Γ) B₁ B₂ →
      DefEq env Γ (pi A₁ B₁) (pi A₂ B₂)
  | lam {Γ : List Expr} {A₁ b₁ A₂ b₂ t₁ t₂ : Expr} :
      DefEq env Γ A₁ A₂ → DefEq env (A₂ :: Γ) b₁ b₂ →
      Infer env (A₂ :: Γ) b₁ t₁ → Infer env (A₂ :: Γ) b₂ t₂ → DefEq env (A₂ :: Γ) t₁ t₂ →
      DefEq env Γ (lam A₁ b₁) (lam A₂ b₂)
  | lamProp {Γ : List Expr} {A₁ b₁ A₂ b₂ s : Expr} {u : Level} :
      DefEq env Γ A₁ A₂ → DefEq env (A₂ :: Γ) b₁ b₂ →
      Infer env Γ A₂ s → Red env Γ s (sort u) → LevelOracle.eq u .zero = true →
      DefEq env Γ (lam A₁ b₁) (lam A₂ b₂)
  | lamConst {Γ : List Expr} {A₁ b₁ A₂ b₂ : Expr} :
      DefEq env Γ A₁ A₂ → DefEq env (A₂ :: Γ) b₁ b₂ →
      b₁.usesVar 0 = false → b₂.usesVar 0 = false →
      DefEq env Γ (lam A₁ b₁) (lam A₂ b₂)
  | etaProp {Γ : List Expr} {A₁ b₁ b tb A₂ B s : Expr} {u : Level} :
      Infer env Γ b tb → Red env Γ tb (pi A₂ B) →
      DefEq env Γ A₂ A₁ →
      DefEq env (A₁ :: Γ) b₁ (app (b.liftN 1) (bvar 0)) →
      Infer env Γ A₁ s → Red env Γ s (sort u) → LevelOracle.eq u .zero = true →
      DefEq env Γ (lam A₁ b₁) b
  | appIn {Γ : List Expr} {f₁ a₁ f₂ a₂ tf S B : Expr} :
      DefEq env Γ f₁ f₂ → Infer env Γ f₁ tf → Red env Γ tf (pi S B) →
      DefEqIn env Γ S a₁ a₂ →
      DefEq env Γ (app f₁ a₁) (app f₂ a₂)
  | app {Γ : List Expr} {f₁ a₁ f₂ a₂ : Expr} :
      DefEq env Γ f₁ f₂ → DefEq env Γ a₁ a₂ →
      DefEq env Γ (app f₁ a₁) (app f₂ a₂)
  | eta {Γ : List Expr} {A₁ b₁ b tb A₂ B t₁ : Expr} :
      Infer env Γ b tb → Red env Γ tb (pi A₂ B) →
      DefEq env Γ A₂ A₁ →
      DefEq env (A₁ :: Γ) b₁ (app (b.liftN 1) (bvar 0)) →
      Infer env (A₁ :: Γ) b₁ t₁ → DefEq env (A₁ :: Γ) t₁ B →
      DefEq env Γ (lam A₁ b₁) b
  | proofIrrel {Γ : List Expr} {a ta tta b tb ttb : Expr} {u v : Level} :
      Infer env Γ a ta → Infer env Γ ta tta → Red env Γ tta (sort u) →
      LevelOracle.eq u .zero = true →
      Infer env Γ b tb → Infer env Γ tb ttb → Red env Γ ttb (sort v) →
      LevelOracle.eq v .zero = true →
      DefEq env Γ a b
  | lams {Γ : List Expr} {a b : Expr} : DefEqLams env Γ a b → DefEq env Γ a b

inductive DefEqLams (env : Env) : List Expr → Expr → Expr → Prop where
  | refl {Γ : List Expr} {a : Expr} : DefEqLams env Γ a a
  | inner {Γ : List Expr} {A₁ b₁ A₂ b₂ t₁ t₂ : Expr} :
      DefEq env Γ A₁ A₂ → DefEq env (A₂ :: Γ) b₁ b₂ →
      Infer env (A₂ :: Γ) b₁ t₁ → Infer env (A₂ :: Γ) b₂ t₂ → DefEq env (A₂ :: Γ) t₁ t₂ →
      DefEqLams env Γ (lam A₁ b₁) (lam A₂ b₂)
  | outer {Γ : List Expr} {A₁ b₁ A₂ b₂ : Expr} :
      DefEq env Γ A₁ A₂ → DefEqLams env (A₂ :: Γ) b₁ b₂ →
      DefEqLams env Γ (lam A₁ b₁) (lam A₂ b₂)

inductive DefEqIn (env : Env) : List Expr → Expr → Expr → Expr → Prop where
  | of {Γ : List Expr} {T a b : Expr} : DefEq env Γ a b → DefEqIn env Γ T a b
  | symm {Γ : List Expr} {T a b : Expr} : DefEqIn env Γ T a b → DefEqIn env Γ T b a
  | lam {Γ : List Expr} {T D E A₁ b₁ A₂ b₂ : Expr} :
      Red env Γ T (pi D E) → DefEqIn env (A₂ :: Γ) E b₁ b₂ →
      DefEqIn env Γ T (lam A₁ b₁) (lam A₂ b₂)
  | eta {Γ : List Expr} {T D E A₁ b₁ b : Expr} :
      Red env Γ T (pi D E) → DefEqIn env (A₁ :: Γ) E b₁ (app (b.liftN 1) (bvar 0)) →
      DefEqIn env Γ T (lam A₁ b₁) b

inductive Infer (env : Env) : List Expr → Expr → Expr → Prop where
  | bvar {Γ : List Expr} {i : Nat} {A : Expr} :
      Γ[i]? = some A → Infer env Γ (bvar i) (A.liftN (i + 1))
  | sort {Γ : List Expr} {u : Level} :
      Infer env Γ (sort u) (sort (.succ u))
  | const {Γ : List Expr} {c : Name} {ls : List Level} {ci : ConstInfo} :
      env.find? c = some ci → ls.length = ci.lparams.length →
      Infer env Γ (const c ls) (ci.type.instL ci.lparams ls)
  | pi {Γ : List Expr} {A B s t : Expr} {u v : Level} :
      Infer env Γ A s → Red env Γ s (sort u) →
      Infer env (A :: Γ) B t → Red env (A :: Γ) t (sort v) →
      Infer env Γ (pi A B) (sort (.imax u v))
  | lam {Γ : List Expr} {A b s bt : Expr} {u : Level} :
      Infer env Γ A s → Red env Γ s (sort u) →
      Infer env (A :: Γ) b bt →
      Infer env Γ (lam A b) (pi A bt)
  | app {Γ : List Expr} {f a tf A B ta : Expr} :
      Infer env Γ f tf → Red env Γ tf (pi A B) →
      Infer env Γ a ta → DefEq env Γ ta A →
      Infer env Γ (app f a) (B.inst a)
  | letE {Γ : List Expr} {T v b s tv B : Expr} {u : Level} :
      Infer env Γ T s → Red env Γ s (sort u) →
      Infer env Γ v tv → DefEq env Γ tv T →
      Infer env Γ (b.inst v) B →
      Infer env Γ (letE T v b) B

end

end Sw

end ProvedCore
