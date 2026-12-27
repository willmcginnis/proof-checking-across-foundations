/-
SPDX-License-Identifier: MIT OR Apache-2.0
The proof of Statement.lean beside it.
-/
import ProvedCore.Numbers.Pieces.Xor.Statement

/-!
# `Nat.xor`: `Nat.bitwise` at `bne` on `Bool`, which goes through the class `BEq`
-/

namespace ProvedCore.Numbers

open Fragment

variable [Switch]

variable {env : Env} {Γ : List Expr} {w : LeansVersion}

/-- The instance of `BEq Bool` that `Nat.xor` uses, and the function in it. -/
abbrev instE : Expr := app2 (.const "instBEqOfDecidableEq" [.zero]) cBool (.const "instDecidableEqBool" [])
abbrev boolFn : Expr := .pi cBool (.pi cBool cBool)
abbrev decFn : Expr := .lam cBool (.lam cBool (app2 (.const "Decidable.decide" []) (eqBool (.bvar 1) (.bvar 0))
  (app2 (.const "instDecidableEqBool" []) (.bvar 1) (.bvar 0))))

/-- `BEq.beq` of that instance is its function. -/
theorem beq_inst (h : XorOk w env) : ERed env Γ (app2 (.const "BEq.beq" [.zero]) cBool instE) decFn := by
  refine .trans (h.bebeq.red [.zero] rfl [_, _] (by inst_eq [beqBeqV, beqBeqPs])) ?_
  refine .trans (IsRec.red (us := [Li, .zero]) (usI := [.zero]) (usj := [.zero]) (ps' := [cBool])
      (mids := [.lam (.app (.const "BEq" [.zero]) cBool) boolFn, .lam boolFn (.bvar 0)])
      (mps := [cBool]) (fs := [decFn]) (rhs := beqCR0) (nf := 1) h.berec h.beind h.bemk (by simp) rfl rfl rfl
      rfl rfl rfl rfl (by decide) (by decide)
      (bM := .app (.lam (.app (.const "BEq" [.zero]) cBool) boolFn) (.bvar 0))
      ?_ ?_ ?_ ?_ (h.beinst.red [.zero] rfl [_, _] (by inst_eq [instBEqDecV, instBEqDecPs])) ?_
      (r := .app (.lam boolFn (.bvar 0)) decFn) ?_) (ered_beta [_] _ (by inst_eq []))
  · inst_eq [beqCRT, beqCRPs, Expr.piResidual]
  · intro φ; simp [beqCSort, beqCIPs, Level.subst, Level.lookupLevel]
  · intro φ; simp
  · inst_simp [beqCC0T, beqCIPs, Expr.piResidual]
  · intro o p hp; simp at hp; subst hp; exact .refl
  · inst_eq [beqCR0, beqCRPs]

theorem xor_num : XorStatement := by
  intro hd hm hb w env h Γ a b m n ha hb'
  refine .red (h.xor.red [] rfl [a, b] (r := app3 (.const "Nat.bitwise" []) (app2 (.const "bne" [.zero]) cBool instE) a b) (by inst_eq [xorV])) ?_
  refine hb hd hm w env h.toBitwiseOk Γ _ bne ?_ a b m n ha hb'
  intro x y u v hx hy
  refine .trans (h.bne.red [.zero] rfl [cBool, instE, x, y]
    (r := .app (.const "Bool.not" []) (app4 (.const "BEq.beq" [.zero]) cBool instE x y)) (by inst_eq [bneV, bnePs])) ?_
  refine boolNot_red (u := (u == v)) h.decide.eq.ite.le.bool h.bnot ?_
  refine .trans (ERed.app (ERed.app (beq_inst h) x) y) ?_
  refine .trans (ered_beta [x, y] _ (by inst_eq [])) (decide_boolEq h.decide hx hy)

end ProvedCore.Numbers
