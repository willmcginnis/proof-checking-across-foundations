/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.19.0 (2026-12-26). New: some taken off a number, and a difference of two numbers head-reduced, without going down one by one.
-/
import ProvedCore.Numbers.Ops

/-!
# What is left of a number, as a term

`sub_num` (Ops.lean) says which number `Nat.sub a b` stands for, which is enough to compare it with another. Head reduction needs more: the term that comes out, `Nat.zero` or `Nat.succ t`, and which `t` that is depends on how `a` is written. By
the rules `Nat.sub a b` is `Nat.pred` of `Nat.sub a b'` for the `b'` under `b`, so to see its head the core had to see that of `Nat.sub a b'` first, and so on: as many reductions inside each other as `b` says, and the bound on depth ended that at
some 450. Lean's library has many proofs that compute with `Int` (`omega`'s), where that is asked of numbers of any size.

`Drop a n t`: `a` head-reduces to a `Nat.succ` of something that does, `n` times, and `t` is what is left. Then, given `SubOk env`, `Nat.sub a b` reduces to `t` for each `b` that stands for `n` (`sub_drop`). And sums and products can save
steps: a sum `X + b` gives up those of `b` first (`add_drop`, `add_drop_past`), a product `X * q` whole copies of `X` (`mul_drop`). What is left of such a one is written with the recursive call of the operation (`recCall`), as the reduction
leaves it. NumDrop.lean computes it.
-/

namespace ProvedCore.Numbers

open Fragment hiding Infer Red DefEq DefEqLams DefEqIn
open Sw

variable [Switch] {env : Env} {Γ : List Expr}

/-- `n` times a `Nat.succ` taken off `a`, head-reduced each time, is `t`. -/
inductive Drop (env : Env) (Γ : List Expr) : Expr → Nat → Expr → Prop
  | refl {a : Expr} : Drop env Γ a 0 a
  | snoc {a u t : Expr} {n : Nat} : Drop env Γ a n u → ERed env Γ u (cS t) → Drop env Γ a (n + 1) t

theorem Drop.red {a a' t : Expr} {n : Nat} (h : ERed env Γ a a') (hd : Drop env Γ a' (n + 1) t) : Drop env Γ a (n + 1) t := by
  induction n generalizing t with
  | zero => cases hd with | snoc h1 h2 => cases h1; exact .snoc .refl (h.trans h2)
  | succ n ih => cases hd with | snoc h1 h2 => exact .snoc (ih h1) h2

theorem Drop.trans {a u : Expr} {m : Nat} (h : Drop env Γ a m u) : ∀ {n : Nat} {t : Expr}, Drop env Γ u n t → Drop env Γ a (m + n) t
  | _, _, .refl => h
  | _, _, .snoc h1 h2 => .snoc (h.trans h1) h2

theorem Drop.one {a t : Expr} (h : Drop env Γ a 1 t) : ERed env Γ a (cS t) := by
  cases h with | snoc h1 h2 => cases h1; exact h2

/-- All of a number taken off it. -/
theorem IsNum.drop_all {a : Expr} {n : Nat} (h : IsNum env Γ a n) : ∃ z, Drop env Γ a n z ∧ ERed env Γ z cZ := by
  induction h with
  | zero h => exact ⟨_, .refl, h⟩
  | @succ a a' n h _ ih =>
    obtain ⟨z, h1, h2⟩ := ih
    refine ⟨z, ?_, h2⟩
    have := Drop.trans (.snoc .refl h) h1
    rwa [show 0 + 1 + n = n + 1 by omega] at this

/-- A term that stands for 0 reduces to `Nat.zero`. -/
theorem IsNum.to_zero {t : Expr} (h : IsNum env Γ t 0) : ERed env Γ t cZ := by cases h; assumption

/-! ## Sums -/

theorem add_drop (h : AddOk env) {b b' : Expr} {k : Nat} (hd : Drop env Γ b (k + 1) b') {R a : Expr} (hR : Reaches env Γ cNat (.const "Nat.add._f" []) b R) :
    Drop env Γ (.app R a) (k + 1) (.app (recCall cNat b' (goR (motC cNat) (.const "Nat.add._f" []) b')) a) := by
  induction k generalizing b' with
  | zero => exact .snoc .refl (.trans (ERed.app (hR.succ _ hd.one) a) (addF_succ h .refl))
  | succ k ih =>
    cases hd with
    | snoc h1 h2 => exact .snoc (ih h1) (.trans (ERed.app ((Reaches.recCall h.toRecOk _ _ _).succ _ h2) a) (addF_succ h .refl))

theorem add_drop_past (h : AddOk env) {b a t : Expr} {n k : Nat} (hb : IsNum env Γ b n) (hd : Drop env Γ a (k + 1) t) {R : Expr} (hR : Reaches env Γ cNat (.const "Nat.add._f" []) b R) :
    Drop env Γ (.app R a) (n + (k + 1)) t := by
  cases n with
  | zero => rw [Nat.zero_add]; exact .red (.trans (ERed.app (hR.zero hb.to_zero) a) (addF_zero h .refl)) hd
  | succ n =>
    obtain ⟨z, h1, h2⟩ := hb.drop_all
    exact (add_drop h h1 hR).trans (.red (.trans (ERed.app ((Reaches.recCall h.toRecOk _ _ _).zero h2) a) (addF_zero h .refl)) hd)

/-- The sum itself is such a term. -/
theorem add_op (h : AddOk env) (a b : Expr) : ERed env Γ (app2 (.const "Nat.add" []) a b) (.app (app3 (.const "Nat.brecOn" [L1]) (motC cNat) b (.const "Nat.add._f" [])) a) :=
  h.a.red [] rfl [a, b] (by inst_eq [addV])

/-! ## Products -/

theorem mul_step (h : MulOk env) {q q' : Expr} (hq : ERed env Γ q (cS q')) {R a : Expr} (hR : Reaches env Γ cNat (.const "Nat.mul._f" []) q R) :
    ERed env Γ (.app R a) (.app (app3 (.const "Nat.brecOn" [L1]) (motC cNat) a (.const "Nat.add._f" [])) (.app (recCall cNat q' (goR (motC cNat) (.const "Nat.mul._f" []) q')) a)) :=
  .trans (.trans (ERed.app (hR.succ _ hq) a) (mulF_succ h .refl)) (add_op h.toAddOk _ _)

/-- `j` whole copies of `a` and then some: what holds of `a` times what is left of `q`. -/
theorem mul_rounds (h : MulOk env) {a q qj t : Expr} {m j k : Nat} (ha : IsNum env Γ a m) (hq : Drop env Γ q j qj)
    (hd : ∀ {S : Expr}, Reaches env Γ cNat (.const "Nat.mul._f" []) qj S → Drop env Γ (.app S a) (k + 1) t) {R : Expr} (hR : Reaches env Γ cNat (.const "Nat.mul._f" []) q R) :
    Drop env Γ (.app R a) (j * m + (k + 1)) t := by
  induction hq generalizing k with
  | refl => rw [Nat.zero_mul, Nat.zero_add]; exact hd hR
  | @snoc u q' j _ h2 ih =>
    have := ih (k := m + k) (fun {S} hS => by
      have h3 := add_drop_past h.toAddOk ha (hd (Reaches.recCall h.toRecOk _ _ _)) (Reaches.brecOn h.toRecOk _ _ _)
      exact .red (mul_step h h2 hS) h3)
    rwa [show j * m + (m + k + 1) = (j + 1) * m + (k + 1) by rw [Nat.succ_mul]; omega] at this

/-- **A product**: `j` copies of `a` and `r + 1` of the next. -/
theorem mul_drop (h : MulOk env) {a a' q qj q' : Expr} {m j r : Nat} (ha : IsNum env Γ a m) (hq : Drop env Γ q j qj) (hq' : Drop env Γ qj 1 q') (ha' : Drop env Γ a (r + 1) a')
    {R : Expr} (hR : Reaches env Γ cNat (.const "Nat.mul._f" []) q R) :
    Drop env Γ (.app R a) (j * m + (r + 1)) (.app (recCall cNat a' (goR (motC cNat) (.const "Nat.add._f" []) a')) (.app (recCall cNat q' (goR (motC cNat) (.const "Nat.mul._f" []) q')) a)) :=
  mul_rounds h ha hq (fun hS => .red (mul_step h hq'.one hS) (add_drop h.toAddOk ha' (Reaches.brecOn h.toRecOk _ _ _))) hR

/-- One taken off a product: off a copy of `a`, whatever number `a` is. -/
theorem mul_drop_one (h : MulOk env) {a a' q q' : Expr} (hq : Drop env Γ q 1 q') (ha : Drop env Γ a 1 a') {R : Expr} (hR : Reaches env Γ cNat (.const "Nat.mul._f" []) q R) :
    Drop env Γ (.app R a) 1 (.app (recCall cNat a' (goR (motC cNat) (.const "Nat.add._f" []) a')) (.app (recCall cNat q' (goR (motC cNat) (.const "Nat.mul._f" []) q')) a)) :=
  .red (mul_step h hq.one hR) (add_drop h.toAddOk ha (Reaches.brecOn h.toRecOk _ _ _))

theorem mul_op (h : MulOk env) (a b : Expr) : ERed env Γ (app2 (.const "Nat.mul" []) a b) (.app (app3 (.const "Nat.brecOn" [L1]) (motC cNat) b (.const "Nat.mul._f" [])) a) :=
  h.m.red [] rfl [a, b] (by inst_eq [mulV])

/-! ## Powers: one product, of the power under it -/

/-- The step function of `Nat.pow` at the base `M`. -/
abbrev powStep (M : Expr) : Expr := .app (.const "Nat.pow._f" []) M

/-- The power at the number under, as the reduction leaves it. -/
abbrev powCall (M b : Expr) : Expr := recCallN b (goR motN (powStep M) b)

theorem powCall_num (h : PowOk env) {b M : Expr} {n m : Nat} (hM : IsNum env Γ M m) (hb : IsNum env Γ b n) : IsNum env Γ (powCall M b) (m ^ n) :=
  pow_reaches h hM hb (goR_zero h.toRecOk (by simp) (by simp) .refl rfl .refl) fun _ => goR_succ h.toRecOk (by simp) (by simp) .refl rfl .refl

theorem powCall_zero (h : PowOk env) {b : Expr} (M : Expr) (hb : ERed env Γ b cZ) : ERed env Γ (powCall M b) (cS cZ) := by
  have : ERed env Γ (powCall M b) (app2 (powStep M) cZ unit) := by
    refine goR_zero h.toRecOk ?_ ?_ .refl rfl .refl hb <;> simp
  exact this.trans (powF_zero h .refl)

theorem pow_zero (h : PowOk env) {b : Expr} (M : Expr) (hb : ERed env Γ b cZ) : ERed env Γ (app2 (.const "Nat.pow" []) M b) (cS cZ) :=
  .trans (h.w.red [] rfl [M, b] (by inst_eq [powV])) (.trans (brecOn_zero (M := motN) (F := powStep M) h.toRecOk hb) (powF_zero h .refl))

theorem powCall_succ (h : PowOk env) {b b' : Expr} (M : Expr) (hb : ERed env Γ b (cS b')) :
    ERed env Γ (powCall M b) (.app (app3 (.const "Nat.brecOn" [L1]) (motC cNat) M (.const "Nat.mul._f" [])) (powCall M b')) :=
  .trans (.trans (goR_succ h.toRecOk (by simp) (by simp) .refl rfl .refl hb) (powF_succ h .refl)) (mul_op h.toMulOk _ _)

theorem pow_succ (h : PowOk env) {b b' : Expr} (M : Expr) (hb : ERed env Γ b (cS b')) :
    ERed env Γ (app2 (.const "Nat.pow" []) M b) (.app (app3 (.const "Nat.brecOn" [L1]) (motC cNat) M (.const "Nat.mul._f" [])) (powCall M b')) :=
  .trans (h.w.red [] rfl [M, b] (by inst_eq [powV])) (.trans (.trans (brecOn_succ h.toRecOk hb) (powF_succ h .refl)) (mul_op h.toMulOk _ _))

/-! ## Differences -/

theorem pred_succ (h : PredOk env) {a t : Expr} (ha : ERed env Γ a (cS t)) : ERed env Γ (.app (.const "Nat.pred" []) a) t := by
  refine .trans (h.e.red [] rfl [a] (by inst_eq [predV])) ?_
  refine .trans (h.em.red [L1] rfl [_, _, _, _] (by inst_eq [powMatchV, powMatchPs])) ?_
  refine .trans (casesOn_succ h.toCasesOk ha) (.trans (ered_beta [_] _ (by inst_eq [])) ?_)
  exact ered_beta [_] _ (by inst_simp [])

theorem sub_drop_reaches (h : SubOk env) {b : Expr} {n : Nat} (hb : IsNum env Γ b n) :
    ∀ {X a t : Expr}, Reaches env Γ cNat (.const "Nat.sub._f" []) b X → Drop env Γ a n t → ERed env Γ (.app X a) t := by
  induction hb with
  | zero hb =>
    intro X a t hX hd
    cases hd
    exact .trans (ERed.app (hX.zero hb) a) (subF_zero h .refl)
  | @succ b b' n hb _ ih =>
    intro X a t hX hd
    cases hd with
    | snoc hd ht =>
      exact .trans (.trans (ERed.app (hX.succ _ hb) a) (subF_succ h .refl)) (pred_succ h.toPredOk (.trans (ih (Reaches.recCall h.toRecOk _ _ _) hd) ht))

/-- **The lemma for head reduction**: `Nat.sub a b` reduces to what is left of `a` when `b` is taken off. -/
theorem sub_drop (h : SubOk env) {a b t : Expr} {n : Nat} (hb : IsNum env Γ b n) (hd : Drop env Γ a n t) : ERed env Γ (app2 (.const "Nat.sub" []) a b) t :=
  .trans (h.s.red [] rfl [a, b] (by inst_eq [subV])) (sub_drop_reaches h hb (Reaches.brecOn h.toRecOk _ _ _) hd)

end ProvedCore.Numbers
