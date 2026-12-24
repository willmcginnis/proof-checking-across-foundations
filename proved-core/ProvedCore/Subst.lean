/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.8.0 (2026-12-22): several variables replaced in one walk.
-/
import Fragment.Syntax
import ProvedCore.Tm

/-!
# Several variables in one walk

A function applied to `n` arguments, or a type walked along `n` of them, replaces `n` variables. con-leche's rules
say it one variable at a time (`Expr.inst`), which rebuilds the term `n` times. `subAt e rs d` replaces them all at
once: the variables `d`, `d + 1`, … by `rs` (the innermost first). `subAt_inst` ties it to `Expr.inst`: one more
variable replaced in the result is one more term at the front of `rs`. The rest of the core uses only that, and
`subAt_nil`.
-/

namespace ProvedCore

open Fragment

/-- Replace the variables from `d` on by `rs`, all at once, the innermost first, and lower those above. -/
def subAt : Expr → List Expr → Nat → Expr
  | .bvar i, rs, d =>
    if i < d then .bvar i else
    match rs[i - d]? with
    | some a => a.liftN d
    | none => .bvar (i - rs.length)
  | .sort u, _, _ => .sort u
  | .const c ls, _, _ => .const c ls
  | .app f a, rs, d => .app (subAt f rs d) (subAt a rs d)
  | .lam A b, rs, d => .lam (subAt A rs d) (subAt b rs (d + 1))
  | .pi A B, rs, d => .pi (subAt A rs d) (subAt B rs (d + 1))
  | .letE T v b, rs, d => .letE (subAt T rs d) (subAt v rs d) (subAt b rs (d + 1))

theorem subAt_nil : ∀ (e : Expr) (d : Nat), subAt e [] d = e
  | .bvar i, d => by
    unfold subAt
    split <;> simp
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app f a, d => by rw [subAt, subAt_nil f d, subAt_nil a d]
  | .lam A b, d => by rw [subAt, subAt_nil A d, subAt_nil b (d + 1)]
  | .pi A B, d => by rw [subAt, subAt_nil A d, subAt_nil B (d + 1)]
  | .letE T v b, d => by rw [subAt, subAt_nil T d, subAt_nil v d, subAt_nil b (d + 1)]

/-- Replacing a variable that a lift just made room for undoes one step of the lift. -/
theorem liftN_succ_inst (b : Expr) (n j : Nat) (hj : j ≤ n) :
    ∀ (e : Expr) (k : Nat), (e.liftN (n + 1) k).inst b (k + j) = e.liftN n k
  | .bvar i, k => by
    rw [Expr.liftN_bvar, Expr.inst_bvar, Expr.liftN_bvar]
    by_cases h : i < k
    · rw [ite_eq_left h, ite_eq_left (by omega), ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h]
      congr 1
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app f a, k => by
    rw [Expr.liftN_app, Expr.inst_app, liftN_succ_inst b n j hj f k, liftN_succ_inst b n j hj a k, Expr.liftN_app]
  | .lam A c, k => by
    have h := liftN_succ_inst b n j hj c (k + 1)
    rw [show k + 1 + j = k + j + 1 by omega] at h
    rw [Expr.liftN_lam, Expr.inst_lam, liftN_succ_inst b n j hj A k, h, Expr.liftN_lam]
  | .pi A c, k => by
    have h := liftN_succ_inst b n j hj c (k + 1)
    rw [show k + 1 + j = k + j + 1 by omega] at h
    rw [Expr.liftN_pi, Expr.inst_pi, liftN_succ_inst b n j hj A k, h, Expr.liftN_pi]
  | .letE T v c, k => by
    have h := liftN_succ_inst b n j hj c (k + 1)
    rw [show k + 1 + j = k + j + 1 by omega] at h
    rw [Expr.liftN_letE, Expr.inst_letE, liftN_succ_inst b n j hj T k, liftN_succ_inst b n j hj v k, h,
      Expr.liftN_letE]

/-- One more variable, one more term. -/
theorem subAt_inst (a : Expr) (rs : List Expr) :
    ∀ (e : Expr) (d : Nat), (subAt e rs (d + 1)).inst a d = subAt e (a :: rs) d
  | .bvar i, d => by
    unfold subAt
    by_cases h1 : i < d
    · rw [ite_eq_left (by omega), ite_eq_left h1, Expr.inst_bvar, ite_eq_left h1]
    · rw [ite_eq_right h1]
      by_cases h2 : i = d
      · subst h2
        rw [ite_eq_left (by omega), Expr.inst_bvar, ite_eq_right h1, ite_eq_left rfl, Nat.sub_self]
        rfl
      · rw [ite_eq_right (by omega), show i - d = (i - (d + 1)) + 1 by omega, List.getElem?_cons_succ]
        cases h : rs[i - (d + 1)]? with
        | some r =>
          have := liftN_succ_inst a d d (Nat.le_refl d) r 0
          rw [Nat.zero_add] at this
          exact this
        | none =>
          have hl : rs.length ≤ i - (d + 1) := List.getElem?_eq_none_iff.mp h
          show (Expr.bvar (i - rs.length)).inst a d = _
          rw [Expr.inst_bvar, ite_eq_right (by omega), ite_eq_right (by omega), List.length_cons]
          congr 1
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app f b, d => by rw [subAt, Expr.inst_app, subAt_inst a rs f d, subAt_inst a rs b d, subAt]
  | .lam A b, d => by rw [subAt, Expr.inst_lam, subAt_inst a rs A d, subAt_inst a rs b (d + 1), subAt]
  | .pi A b, d => by rw [subAt, Expr.inst_pi, subAt_inst a rs A d, subAt_inst a rs b (d + 1), subAt]
  | .letE T v b, d => by
    rw [subAt, Expr.inst_letE, subAt_inst a rs T d, subAt_inst a rs v d, subAt_inst a rs b (d + 1), subAt]

/-- `Expr.inst` is one variable of it. -/
theorem subAt_one (e a : Expr) (d : Nat) : subAt e [a] d = e.inst a d := by rw [← subAt_inst, subAt_nil]

/-- At or above every free index, nothing changes. -/
theorem Tm.subAt_loose (rs : List Expr) : ∀ (e : Tm) (d : Nat), e.loose ≤ d → subAt e.toExpr rs d = e.toExpr
  | .bvar i, d, h => by
    simp only [Tm.loose] at h
    rw [Tm.toExpr_bvar, subAt, ite_eq_left (by omega)]
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .app f a, d, h => by
    simp only [Tm.loose] at h
    rw [Tm.toExpr_app, subAt, subAt_loose rs f d (by omega), subAt_loose rs a d (by omega)]
  | .lam A b, d, h => by
    simp only [Tm.loose] at h
    rw [Tm.toExpr_lam, subAt, subAt_loose rs A d (by omega), subAt_loose rs b (d + 1) (by omega)]
  | .pi A b, d, h => by
    simp only [Tm.loose] at h
    rw [Tm.toExpr_pi, subAt, subAt_loose rs A d (by omega), subAt_loose rs b (d + 1) (by omega)]
  | .letE T v b, d, h => by
    simp only [Tm.loose] at h
    rw [Tm.toExpr_letE, subAt, subAt_loose rs T d (by omega), subAt_loose rs v d (by omega),
      subAt_loose rs b (d + 1) (by omega)]

end ProvedCore
