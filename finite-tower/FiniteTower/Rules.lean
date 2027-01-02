/-
SPDX-License-Identifier: Apache-2.0
Changed copy of con-leche's rules (github.com/leanprover/con-leche, whitepaper/Fragment/Rules.lean at 4d39834, Apache License 2.0).
Part of finite-tower 0.4.0.
-/
import Fragment.Env

/-!
# con-leche's rules, read with heights

These are con-leche's relations `Red`, `DefEq`, `DefEqLams`, `DefEqIn` and `Infer` with five changes, and one relation more:

1. **A function type that is formed lies strictly above its domain, unless it is a proposition** (`Infer.pi`, `PiHeight`); the type inferred for a λ is not
   tested for this (`Infer.lam`). This is the rule of a tower of finite height, and the one that
   makes the reading weaker than Lean's: `Sort 1 → Prop` has to lie in `Sort 3`, not `Sort 2`.
2. **No sort above `N`** (`Infer.sort`, `Infer.pi`, `Infer.lam`).
3. A sort is a member of every higher one (`Infer.sort`), and wherever con-leche compares two inferred or declared types, one may be a part of the
   other here (`SubTy`, new): the type of an argument, of a let value, of a certificate of ι, of the bodies under a λ or in η, with `eta'`, a new rule,
   for the other direction. Without this a constant would need one copy for every combination of heights at which it is used.
4. A constant is used only at levels that `adm` admits (`Infer.const`; and for the constructor in `iotaProp` and `iotaSlot`). `adm` is data beside the
   file: at which elimination levels the recursors have been checked.
5. Nested inductive types are left out (no `Red.iotaNested…`).

Everything else is con-leche's, premise by premise; its file says why each premise is there. The sorts of the terms are the heights: the file
that is read here has other numbers in its sorts than the one it comes from (`Relabel.lean`).
-/

namespace FiniteTower
open Fragment Fragment.Expr

/-- The numeral `n` as a level. -/
def num : Nat → Level
  | 0 => .zero
  | n + 1 => .succ (num n)

/-- `u ≤ v` at every valuation. -/
def LevelLe (u v : Level) : Prop := ∀ φ : Name → Nat, u.eval φ ≤ v.eval φ

/-- `u < v` at every valuation. -/
def LevelLt (u v : Level) : Prop := ∀ φ : Name → Nat, u.eval φ < v.eval φ

/-- **The heights that a function type may have**, over a domain in `Sort u` and a body in `Sort v`: 0 over a proposition, or anything strictly
above `u`, at least `v`, and at most `N`. The domain is within `N` either way. -/
def PiHeight (N : Nat) (u v w : Level) : Prop :=
  ∀ φ : Name → Nat, u.eval φ ≤ N ∧
    ((v.eval φ = 0 ∧ w.eval φ = 0) ∨ (u.eval φ < w.eval φ ∧ v.eval φ ≤ w.eval φ ∧ w.eval φ ≤ N))

variable [LevelOracle]

mutual

/-- **Reduction**: the head steps. -/
inductive Red (N : Nat) (adm : Name → List Nat → Prop) (env : Env) : List Expr → Expr → Expr → Prop where
  /-- No step. -/
  | refl {Γ : List Expr} {e : Expr} : Red N adm env Γ e e
  /-- Chaining. -/
  | trans {Γ : List Expr} {e₁ e₂ e₃ : Expr} :
      Red N adm env Γ e₁ e₂ → Red N adm env Γ e₂ e₃ → Red N adm env Γ e₁ e₃
  /-- Head reduction inside an application. -/
  | appFn {Γ : List Expr} {f f' a : Expr} :
      Red N adm env Γ f f' → Red N adm env Γ (app f a) (app f' a)
  /-- **β**, with no premise. -/
  | beta {Γ : List Expr} {A b a : Expr} :
      Red N adm env Γ (app (lam A b) a) (b.inst a)
  /-- **ζ**, with no premise. -/
  | zeta {Γ : List Expr} {T v b : Expr} :
      Red N adm env Γ (letE T v b) (b.inst v)
  /-- **δ**: a definition unfolds to its value, at the use's levels. -/
  | delta {Γ : List Expr} {c : Name} {ls : List Level} {ci : ConstInfo} {v : Expr} :
      env.find? c = some ci → ci.value? = some v →
      ls.length = ci.lparams.length →
      Red N adm env Γ (const c ls) (v.instL ci.lparams ls)
  /-- **ι**, with every certificate: the major's slot, the constructor's telescope, and the three comparisons. Changed: a certified type may be
  a part of the slot's type (`SubTy`), where con-leche asks for equality. -/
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
      Red N adm env Γ (args.getD (numParams + numMotives + numMinors + numIndices) (bvar 0))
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
      Infer N adm env Γ major tM → SubTy N adm env Γ tM dM →
      -- the constructor's telescope certificate
      piDomains (cij.type.instL cij.lparams usj) margs = some doms' →
      tys'.length = doms'.length →
      (∀ p ∈ margs.zip tys', Infer N adm env Γ p.1 p.2) →
      (∀ p ∈ tys'.zip doms', SubTy N adm env Γ p.1 p.2) →
      -- the constructor's levels, parameters and residual indices against the recursor's
      Level.eqList usj (us.drop (us.length - usj.length)) = true →
      (∀ p ∈ (margs.take numParams).zip (args.take numParams), DefEq N adm env Γ p.1 p.2) →
      piResidual (cij.type.instL cij.lparams usj) margs = some residual →
      residual = mkAppN (const I lsI) (rps ++ ridx) →
      rps.length = numParams →
      (∀ p ∈ ridx.zip ((args.take (numParams + numMotives + numMinors + numIndices)).drop
        (numParams + numMotives + numMinors)), DefEq N adm env Γ p.1 p.2) →
      Red N adm env Γ (mkAppN (const c us) args)
        (mkAppN (rl.rhs.instL ci.lparams us)
          (args.take (numParams + numMotives + numMinors) ++ margs.drop numParams))
  /-- **ι on a family in `Prop`**, without the major's slot. Added: the constructor's levels are admitted (the other rules get this from the
  major's type). -/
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
      Red N adm env Γ (args.getD (numParams + numMotives + numMinors + numIndices) (bvar 0))
        major →
      major = mkAppN (const cj usj) margs →
      rl ∈ rules → rl.ctor = cj → rl.inst = none →
      env.find? cj = some cij →
      usj.length = cij.lparams.length →
      (∀ φ : Name → Nat, adm cj (usj.map (Level.eval φ))) →
      margs.length = numParams + rl.nfields →
      cij.type.hasPis (numParams + rl.nfields) = true →
      -- the major's slot, located but not certified
      piResidual (ci.type.instL ci.lparams us)
        (args.take (numParams + numMotives + numMinors + numIndices)) = some (pi dM bM) →
      -- the constructor's telescope certificate
      piDomains (cij.type.instL cij.lparams usj) margs = some doms' →
      tys'.length = doms'.length →
      (∀ p ∈ margs.zip tys', Infer N adm env Γ p.1 p.2) →
      (∀ p ∈ tys'.zip doms', SubTy N adm env Γ p.1 p.2) →
      -- the constructor's levels, parameters and residual indices against the recursor's
      Level.eqList usj (us.drop (us.length - usj.length)) = true →
      (∀ p ∈ (margs.take numParams).zip (args.take numParams), DefEq N adm env Γ p.1 p.2) →
      piResidual (cij.type.instL cij.lparams usj) margs = some residual →
      residual = mkAppN (const I lsI) (rps ++ ridx) →
      rps.length = numParams →
      (∀ p ∈ ridx.zip ((args.take (numParams + numMotives + numMinors + numIndices)).drop
        (numParams + numMotives + numMinors)), DefEq N adm env Γ p.1 p.2) →
      -- the constructor's family is a proposition at every valuation
      env.find? I = some Ii →
      lsI.length = Ii.lparams.length →
      Ii.type.hasPis (rps ++ ridx).length = true →
      piResidual (Ii.type.instL Ii.lparams lsI) (rps ++ ridx) = some (sort u) →
      LevelOracle.eq u .zero = true →
      Red N adm env Γ (mkAppN (const c us) args)
        (mkAppN (rl.rhs.instL ci.lparams us)
          (args.take (numParams + numMotives + numMinors) ++ margs.drop numParams))
  /-- **ι without the major's slot and without a level test.** Added as for `iotaProp`. -/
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
      Red N adm env Γ (args.getD (numParams + numMotives + numMinors + numIndices) (bvar 0))
        major →
      major = mkAppN (const cj usj) margs →
      rl ∈ rules → rl.ctor = cj → rl.inst = none →
      env.find? cj = some cij →
      usj.length = cij.lparams.length →
      (∀ φ : Name → Nat, adm cj (usj.map (Level.eval φ))) →
      margs.length = numParams + rl.nfields →
      cij.type.hasPis (numParams + rl.nfields) = true →
      -- the major's slot, located but not certified
      piResidual (ci.type.instL ci.lparams us)
        (args.take (numParams + numMotives + numMinors + numIndices)) = some (pi dM bM) →
      -- the constructor's telescope certificate
      piDomains (cij.type.instL cij.lparams usj) margs = some doms' →
      tys'.length = doms'.length →
      (∀ p ∈ margs.zip tys', Infer N adm env Γ p.1 p.2) →
      (∀ p ∈ tys'.zip doms', SubTy N adm env Γ p.1 p.2) →
      -- the constructor's levels, parameters and residual indices against the recursor's
      Level.eqList usj (us.drop (us.length - usj.length)) = true →
      (∀ p ∈ (margs.take numParams).zip (args.take numParams), DefEq N adm env Γ p.1 p.2) →
      piResidual (cij.type.instL cij.lparams usj) margs = some residual →
      residual = mkAppN (const I lsI) (rps ++ ridx) →
      rps.length = numParams →
      (∀ p ∈ ridx.zip ((args.take (numParams + numMotives + numMinors + numIndices)).drop
        (numParams + numMotives + numMinors)), DefEq N adm env Γ p.1 p.2) →
      Red N adm env Γ (mkAppN (const c us) args)
        (mkAppN (rl.rhs.instL ci.lparams us)
          (args.take (numParams + numMotives + numMinors) ++ margs.drop numParams))
  /-- **ι with no certificate**, where the major's domain is a stored family whose sort is never `Prop`. -/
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
      Red N adm env Γ (args.getD (numParams + numMotives + numMinors + numIndices) (bvar 0))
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
      (∀ p ∈ (margs.take numParams).zip (args.take numParams), DefEq N adm env Γ p.1 p.2) →
      piResidual (cij.type.instL cij.lparams usj) margs = some residual →
      residual = mkAppN (const I lsI) (rps ++ ridx) →
      rps.length = numParams →
      (∀ p ∈ ridx.zip ((args.take (numParams + numMotives + numMinors + numIndices)).drop
        (numParams + numMotives + numMinors)), DefEq N adm env Γ p.1 p.2) →
      Red N adm env Γ (mkAppN (const c us) args)
        (mkAppN (rl.rhs.instL ci.lparams us)
          (args.take (numParams + numMotives + numMinors) ++ margs.drop numParams))
  /-- **ι by K** (Lean's `to_cnstr_when_K`). -/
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
      Infer N adm env Γ (args.getD (numParams + numMotives + numMinors + numIndices) (bvar 0)) tM →
      Red N adm env Γ tM (mkAppN (const I lsI) targs) →
      Infer N adm env Γ (mkAppN (const rl.ctor lsI) (targs.take numParams)) tF →
      DefEq N adm env Γ tF (mkAppN (const I lsI) targs) →
      Red N adm env Γ (mkAppN (const c us) args)
        (mkAppN (rl.rhs.instL ci.lparams us) (args.take (numParams + numMotives + numMinors)))

/-- **Definitional equality.** No `trans`, as in con-leche. -/
inductive DefEq (N : Nat) (adm : Name → List Nat → Prop) (env : Env) : List Expr → Expr → Expr → Prop where
  /-- The same term. -/
  | refl {Γ : List Expr} {a : Expr} : DefEq N adm env Γ a a
  /-- Symmetry. -/
  | symm {Γ : List Expr} {a b : Expr} : DefEq N adm env Γ a b → DefEq N adm env Γ b a
  /-- Reduce the left side, then continue. -/
  | redL {Γ : List Expr} {a a' b : Expr} :
      Red N adm env Γ a a' → DefEq N adm env Γ a' b → DefEq N adm env Γ a b
  /-- Two sorts, by the level oracle. -/
  | sort {Γ : List Expr} {u v : Level} :
      LevelOracle.eq u v = true → DefEq N adm env Γ (sort u) (sort v)
  /-- Two constants of one name at equal levels. -/
  | const {Γ : List Expr} {c : Name} {ls ls' : List Level} :
      Level.eqList ls ls' = true → DefEq N adm env Γ (const c ls) (const c ls')
  /-- `∀`-congruence: domains, then bodies under the right domain. -/
  | pi {Γ : List Expr} {A₁ B₁ A₂ B₂ : Expr} :
      DefEq N adm env Γ A₁ A₂ → DefEq N adm env (A₂ :: Γ) B₁ B₂ →
      DefEq N adm env Γ (pi A₁ B₁) (pi A₂ B₂)
  /-- λ-congruence: domains, bodies, and the bodies' inferred types. Changed: one body's type may be a part of the other's (`SubTy`; the other
  direction by `symm`). -/
  | lam {Γ : List Expr} {A₁ b₁ A₂ b₂ t₁ t₂ : Expr} :
      DefEq N adm env Γ A₁ A₂ → DefEq N adm env (A₂ :: Γ) b₁ b₂ →
      Infer N adm env (A₂ :: Γ) b₁ t₁ → Infer N adm env (A₂ :: Γ) b₂ t₂ → SubTy N adm env (A₂ :: Γ) t₁ t₂ →
      DefEq N adm env Γ (lam A₁ b₁) (lam A₂ b₂)
  /-- λ-congruence over a propositional domain: no comparison of the bodies' types. -/
  | lamProp {Γ : List Expr} {A₁ b₁ A₂ b₂ s : Expr} {u : Level} :
      DefEq N adm env Γ A₁ A₂ → DefEq N adm env (A₂ :: Γ) b₁ b₂ →
      Infer N adm env Γ A₂ s → Red N adm env Γ s (sort u) → LevelOracle.eq u .zero = true →
      DefEq N adm env Γ (lam A₁ b₁) (lam A₂ b₂)
  /-- λ-congruence of two constant bodies. -/
  | lamConst {Γ : List Expr} {A₁ b₁ A₂ b₂ : Expr} :
      DefEq N adm env Γ A₁ A₂ → DefEq N adm env (A₂ :: Γ) b₁ b₂ →
      b₁.usesVar 0 = false → b₂.usesVar 0 = false →
      DefEq N adm env Γ (lam A₁ b₁) (lam A₂ b₂)
  /-- η over a propositional domain. -/
  | etaProp {Γ : List Expr} {A₁ b₁ b tb A₂ B s : Expr} {u : Level} :
      Infer N adm env Γ b tb → Red N adm env Γ tb (pi A₂ B) →
      DefEq N adm env Γ A₂ A₁ →
      DefEq N adm env (A₁ :: Γ) b₁ (app (b.liftN 1) (bvar 0)) →
      Infer N adm env Γ A₁ s → Red N adm env Γ s (sort u) → LevelOracle.eq u .zero = true →
      DefEq N adm env Γ (lam A₁ b₁) b
  /-- Application congruence, the arguments compared at the head's domain. -/
  | appIn {Γ : List Expr} {f₁ a₁ f₂ a₂ tf S B : Expr} :
      DefEq N adm env Γ f₁ f₂ → Infer N adm env Γ f₁ tf → Red N adm env Γ tf (pi S B) →
      DefEqIn N adm env Γ S a₁ a₂ →
      DefEq N adm env Γ (app f₁ a₁) (app f₂ a₂)
  /-- Application congruence. -/
  | app {Γ : List Expr} {f₁ a₁ f₂ a₂ : Expr} :
      DefEq N adm env Γ f₁ f₂ → DefEq N adm env Γ a₁ a₂ →
      DefEq N adm env Γ (app f₁ a₁) (app f₂ a₂)
  /-- **η**, typed. Changed: the body's type may be a part of the `∀`'s body (`SubTy`). -/
  | eta {Γ : List Expr} {A₁ b₁ b tb A₂ B t₁ : Expr} :
      Infer N adm env Γ b tb → Red N adm env Γ tb (pi A₂ B) →
      DefEq N adm env Γ A₂ A₁ →
      DefEq N adm env (A₁ :: Γ) b₁ (app (b.liftN 1) (bvar 0)) →
      Infer N adm env (A₁ :: Γ) b₁ t₁ → SubTy N adm env (A₁ :: Γ) t₁ B →
      DefEq N adm env Γ (lam A₁ b₁) b
  /-- **η**, typed the other way round: the `∀`'s body may be a part of the body's type. Added. -/
  | eta' {Γ : List Expr} {A₁ b₁ b tb A₂ B t₁ : Expr} :
      Infer N adm env Γ b tb → Red N adm env Γ tb (pi A₂ B) →
      DefEq N adm env Γ A₂ A₁ →
      DefEq N adm env (A₁ :: Γ) b₁ (app (b.liftN 1) (bvar 0)) →
      Infer N adm env (A₁ :: Γ) b₁ t₁ → SubTy N adm env (A₁ :: Γ) B t₁ →
      DefEq N adm env Γ (lam A₁ b₁) b
  /-- Proof irrelevance: both sides' types have sort `Prop`. -/
  | proofIrrel {Γ : List Expr} {a ta tta b tb ttb : Expr} {u v : Level} :
      Infer N adm env Γ a ta → Infer N adm env Γ ta tta → Red N adm env Γ tta (sort u) →
      LevelOracle.eq u .zero = true →
      Infer N adm env Γ b tb → Infer N adm env Γ tb ttb → Red N adm env Γ ttb (sort v) →
      LevelOracle.eq v .zero = true →
      DefEq N adm env Γ a b
  /-- A pair of λ-telescopes, typed at the innermost level. -/
  | lams {Γ : List Expr} {a b : Expr} : DefEqLams N adm env Γ a b → DefEq N adm env Γ a b

/-- λ-telescopes compared level by level, typed at the innermost level only. -/
inductive DefEqLams (N : Nat) (adm : Name → List Nat → Prop) (env : Env) : List Expr → Expr → Expr → Prop where
  /-- The same term. -/
  | refl {Γ : List Expr} {a : Expr} : DefEqLams N adm env Γ a a
  /-- The innermost level: the premises of `DefEq.lam`. -/
  | inner {Γ : List Expr} {A₁ b₁ A₂ b₂ t₁ t₂ : Expr} :
      DefEq N adm env Γ A₁ A₂ → DefEq N adm env (A₂ :: Γ) b₁ b₂ →
      Infer N adm env (A₂ :: Γ) b₁ t₁ → Infer N adm env (A₂ :: Γ) b₂ t₂ → SubTy N adm env (A₂ :: Γ) t₁ t₂ →
      DefEqLams N adm env Γ (lam A₁ b₁) (lam A₂ b₂)
  /-- An outer level: the domains, and the bodies by this relation. -/
  | outer {Γ : List Expr} {A₁ b₁ A₂ b₂ : Expr} :
      DefEq N adm env Γ A₁ A₂ → DefEqLams N adm env (A₂ :: Γ) b₁ b₂ →
      DefEqLams N adm env Γ (lam A₁ b₁) (lam A₂ b₂)

/-- Comparison of two members of a known type. -/
inductive DefEqIn (N : Nat) (adm : Name → List Nat → Prop) (env : Env) : List Expr → Expr → Expr → Expr → Prop where
  /-- Any definitional equality. -/
  | of {Γ : List Expr} {T a b : Expr} : DefEq N adm env Γ a b → DefEqIn N adm env Γ T a b
  /-- Symmetry. -/
  | symm {Γ : List Expr} {T a b : Expr} : DefEqIn N adm env Γ T a b → DefEqIn N adm env Γ T b a
  /-- λ-congruence at a `∀`. -/
  | lam {Γ : List Expr} {T D E A₁ b₁ A₂ b₂ : Expr} :
      Red N adm env Γ T (pi D E) → DefEqIn N adm env (A₂ :: Γ) E b₁ b₂ →
      DefEqIn N adm env Γ T (lam A₁ b₁) (lam A₂ b₂)
  /-- η at a `∀`. -/
  | eta {Γ : List Expr} {T D E A₁ b₁ b : Expr} :
      Red N adm env Γ T (pi D E) → DefEqIn N adm env (A₁ :: Γ) E b₁ (app (b.liftN 1) (bvar 0)) →
      DefEqIn N adm env Γ T (lam A₁ b₁) b

/-- **Type inference, with heights.** -/
inductive Infer (N : Nat) (adm : Name → List Nat → Prop) (env : Env) : List Expr → Expr → Expr → Prop where
  /-- A variable's type is its context entry. -/
  | bvar {Γ : List Expr} {i : Nat} {A : Expr} :
      Γ[i]? = some A → Infer N adm env Γ (bvar i) (A.liftN (i + 1))
  /-- `Sort u : Sort w` for every `w` above `u`, up to `N`. con-leche: `w = u + 1`, no bound. -/
  | sort {Γ : List Expr} {u w : Level} :
      LevelLt u w → LevelLe w (num N) →
      Infer N adm env Γ (sort u) (sort w)
  /-- A stored constant, at levels that `adm` admits, has its declared type. -/
  | const {Γ : List Expr} {c : Name} {ls : List Level} {ci : ConstInfo} :
      env.find? c = some ci → ls.length = ci.lparams.length →
      (∀ φ : Name → Nat, adm c (ls.map (Level.eval φ))) →
      Infer N adm env Γ (const c ls) (ci.type.instL ci.lparams ls)
  /-- **`∀`-formation, with heights**: a function type is a proposition when its body is one, and otherwise lies strictly above its domain,
  at least at its body, and within `N` (`PiHeight`). con-leche: `imax u v`, no bound. -/
  | pi {Γ : List Expr} {A B s t : Expr} {u v w : Level} :
      Infer N adm env Γ A s → Red N adm env Γ s (sort u) →
      Infer N adm env (A :: Γ) B t → Red N adm env (A :: Γ) t (sort v) →
      PiHeight N u v w →
      Infer N adm env Γ (pi A B) (sort w)
  /-- **Lambda**: the domain is a type within `N`. The height of the function type itself is not asked. -/
  | lam {Γ : List Expr} {A b s bt : Expr} {u : Level} :
      Infer N adm env Γ A s → Red N adm env Γ s (sort u) → LevelLe u (num N) →
      Infer N adm env (A :: Γ) b bt →
      Infer N adm env Γ (lam A b) (pi A bt)
  /-- **Application**: the argument's type is a part of the domain. con-leche: equal to it. -/
  | app {Γ : List Expr} {f a tf A B ta : Expr} :
      Infer N adm env Γ f tf → Red N adm env Γ tf (pi A B) →
      Infer N adm env Γ a ta → SubTy N adm env Γ ta A →
      Infer N adm env Γ (app f a) (B.inst a)
  /-- `let`, by substitution. -/
  | letE {Γ : List Expr} {T v b s tv B : Expr} {u : Level} :
      Infer N adm env Γ T s → Red N adm env Γ s (sort u) →
      Infer N adm env Γ v tv → SubTy N adm env Γ tv T →
      Infer N adm env Γ (b.inst v) B →
      Infer N adm env Γ (letE T v b) B

/-- **Inclusion of types**: every member of `a` is one of `b`. New: a type of a lower sort is one of a higher sort, and a function space grows with its
bodies, not with its domain. As with `DefEq`, no rule chains through a term that comes from nowhere. -/
inductive SubTy (N : Nat) (adm : Name → List Nat → Prop) (env : Env) : List Expr → Expr → Expr → Prop where
  /-- Equal types. -/
  | of {Γ : List Expr} {a b : Expr} : DefEq N adm env Γ a b → SubTy N adm env Γ a b
  /-- A lower sort in a higher. -/
  | sort {Γ : List Expr} {u v : Level} : LevelLe u v → SubTy N adm env Γ (sort u) (sort v)
  /-- Reduce the left side, then continue. -/
  | redL {Γ : List Expr} {a a' b : Expr} : Red N adm env Γ a a' → SubTy N adm env Γ a' b → SubTy N adm env Γ a b
  /-- Reduce the right side, then continue. -/
  | redR {Γ : List Expr} {a b b' : Expr} : Red N adm env Γ b b' → SubTy N adm env Γ a b' → SubTy N adm env Γ a b
  /-- Equal domains, and the bodies under the right one. -/
  | pi {Γ : List Expr} {A₁ B₁ A₂ B₂ : Expr} :
      DefEq N adm env Γ A₁ A₂ → SubTy N adm env (A₂ :: Γ) B₁ B₂ → SubTy N adm env Γ (pi A₁ B₁) (pi A₂ B₂)

end

end FiniteTower
