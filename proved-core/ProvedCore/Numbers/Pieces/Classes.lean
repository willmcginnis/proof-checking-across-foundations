/-
SPDX-License-Identifier: MIT OR Apache-2.0
Shared by the files on eight operations on numbers, `Nat.div` to `Nat.xor`.
-/
import ProvedCore.Numbers.Chars
import ProvedCore.Numbers.Pieces.Stored

/-!
# `a + b`, `a - b`, `a * b`, `a / b`, `a % b` on `Nat`, as the library writes them

`a / b` is `HDiv.hDiv Nat Nat Nat (instHDiv Nat Nat.instDiv) a b`. `binOp_red`: it head-reduces to `Nat.div a b`, and the
other four alike. The five pairs of classes are one text with different names (`OpNames`, Stored.lean), so this is one
lemma.
-/

namespace ProvedCore.Numbers

open Fragment

variable [Switch]

variable {env : Env} {Γ : List Expr}

/-- The two classes, the instance on `Nat` and the unfoldings behind one of `+ - * / %`. -/
structure OpOk (N : OpNames) (env : Env) : Prop where
  hind : IsInd env N.hC hOpCIPs 3 hOpCSort
  hmk : IsConst env N.hMk hOpCIPs (hOpCC0T N)
  hrec : IsRec env N.hRec hOpCRPs (hOpCRT N) 3 1 [(N.hMk, 1, hOpCR0 N)]
  hop : IsDef env N.hOp hOpPs (hOpV N)
  oind : IsInd env N.oC oOpCIPs 1 oOpCSort
  omk : IsConst env N.oMk oOpCIPs (oOpCC0T N)
  orec : IsRec env N.oRec oOpCRPs (oOpCRT N) 1 1 [(N.oMk, 1, oOpCR0 N)]
  oop : IsDef env N.oOp oOpPs (oOpV N)
  hinst : IsDef env N.hInst hInstPs (hInstV N)
  oinst : IsDef env N.oInst oInstPs (oInstV N)

/-- `a / b` as the library writes it, for `N = divN`. -/
abbrev binOp (N : OpNames) (a b : Expr) : Expr :=
  .app (.app (app4 (.const N.hOp [.zero, .zero, .zero]) cNat cNat cNat (app2 (.const N.hInst [.zero]) cNat (.const N.oInst []))) a) b

abbrev natFn : Expr := .pi cNat (.pi cNat cNat)
abbrev Li : Level := .imax L1 (.imax L1 L1)

theorem binOp_red {N : OpNames} (h : OpOk N env) (a b : Expr) :
    ERed env Γ (binOp N a b) (app2 (.const N.nat []) a b) := by
  -- the function of the pair on `Nat`
  have inner : ERed env Γ (app2 (.const N.oOp [.zero]) cNat (.const N.oInst [])) (.const N.nat []) := by
    refine .trans (h.oop.red [.zero] rfl [_, _] (by inst_eq [oOpV, oOpPs])) ?_
    refine .trans (IsRec.red (us := [Li, .zero]) (usI := [.zero]) (usj := [.zero]) (ps' := [cNat])
      (mids := [.lam (.app (.const N.oC [.zero]) cNat) natFn, .lam natFn (.bvar 0)])
      (mps := [cNat]) (fs := [.const N.nat []]) (rhs := oOpCR0 N) (nf := 1) h.orec h.oind h.omk (by simp) rfl rfl rfl
      rfl rfl rfl rfl (by simp [oOpCRT, Expr.hasPis]) (by simp [oOpCC0T, Expr.hasPis])
      (bM := .app (.lam (.app (.const N.oC [.zero]) cNat) natFn) (.bvar 0))
      ?_ ?_ ?_ ?_ (h.oinst.red [] rfl [] (by inst_eq [oInstV])) ?_
      (r := .app (.lam natFn (.bvar 0)) (.const N.nat [])) ?_) (ered_beta [_] _ (by inst_eq []))
    · inst_eq [oOpCRT, oOpCRPs, Expr.piResidual]
    · intro φ; simp [oOpCSort, oOpCIPs, Level.subst, Level.lookupLevel]
    · intro φ; simp
    · inst_simp [oOpCC0T, oOpCIPs, Expr.piResidual]
    · intro o p hp; simp at hp; subst hp; exact .refl
    · inst_eq [oOpCR0, oOpCRPs]
  let f : Expr := .lam cNat (.lam cNat (app4 (.const N.oOp [.zero]) cNat (.const N.oInst []) (.bvar 1) (.bvar 0)))
  refine .trans (ERed.app (ERed.app (h.hop.red [.zero, .zero, .zero] rfl [_, _, _, _] (by inst_eq [hOpV, hOpPs])) a) b) ?_
  refine .trans (ERed.app (ERed.app (IsRec.red (us := [Li, .zero, .zero, .zero]) (usI := [.zero, .zero, .zero])
    (usj := [.zero, .zero, .zero]) (ps' := [cNat, cNat, cNat])
    (mids := [.lam (app3 (.const N.hC [.zero, .zero, .zero]) cNat cNat cNat) natFn, .lam natFn (.bvar 0)])
    (mps := [cNat, cNat, cNat]) (fs := [f]) (rhs := hOpCR0 N) (nf := 1) h.hrec h.hind h.hmk (by simp) rfl rfl rfl
    rfl rfl rfl rfl (by simp [hOpCRT, Expr.hasPis]) (by simp [hOpCC0T, Expr.hasPis])
    (bM := .app (.lam (app3 (.const N.hC [.zero, .zero, .zero]) cNat cNat cNat) natFn) (.bvar 0))
    ?_ ?_ ?_ ?_ (h.hinst.red [.zero] rfl [_, _] (by inst_eq [hInstV, hInstPs])) ?_
    (r := .app (.lam natFn (.bvar 0)) f) ?_) a) b) ?_
  · inst_eq [hOpCRT, hOpCRPs, Expr.piResidual]
  · intro φ; simp [hOpCSort, hOpCIPs, Level.subst, Level.lookupLevel]
  · intro φ; simp
  · inst_simp [hOpCC0T, hOpCIPs, Expr.piResidual]
  · intro o p hp
    simp at hp
    subst hp; exact .refl
  · inst_eq [hOpCR0, hOpCRPs]
  · refine .trans (ered_beta [_, _, _] (.lam natFn (.bvar 0)) (r := app4 (.const N.oOp [.zero]) cNat (.const N.oInst []) a b)
      (by inst_eq [f])) ?_
    exact ERed.app (ERed.app inner a) b

/-- The numeral `n` as the library writes it, for a small `n` (`OfNat.ofNat Nat n (instOfNatNat n)`). -/
abbrev litE (n : Nat) : Expr := app3 (.const "OfNat.ofNat" [.zero]) cNat (succChain n) (.app (.const "instOfNatNat" []) (succChain n))

theorem litE_num (h : OfNatOk env) (n : Nat) : IsNum env Γ (litE n) n := .red (ofNat_red h _) (succChain_num n)

end ProvedCore.Numbers
