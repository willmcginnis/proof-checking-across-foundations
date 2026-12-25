/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance.
-/
import KernelAcceptance.RulesIota
import ProvedCore.Numbers.Steps

/-!
# Several arguments put in at once

A λ with ten binders applied to ten arguments is ten steps of β, each of which goes through what is left of the body: most of a derivation used to be that. `subR σ k e` puts the
arguments `σ` (the last one first) in for the variables from `k` on in one walk; `C.betaN`, `Sp` and `PR` are β, the typing of an application and the residual type of a
telescope by it.
-/

namespace KernelAcceptance

open Fragment

/-- `e` with the variable `k + j` replaced by the `j`-th of `σ`, and those above lowered. -/
def subR : List Expr → Nat → Expr → Expr
  | [], _, e => e
  | a :: σ, k, e => (subR σ (k + 1) e).inst a k

theorem subR_app : ∀ (σ : List Expr) (k : Nat) (f a : Expr), subR σ k (.app f a) = .app (subR σ k f) (subR σ k a)
  | [], _, _, _ => rfl
  | _ :: σ, k, f, a => by simp only [subR, subR_app σ (k + 1), Expr.inst_app]
theorem subR_lam : ∀ (σ : List Expr) (k : Nat) (f a : Expr), subR σ k (.lam f a) = .lam (subR σ k f) (subR σ (k + 1) a)
  | [], _, _, _ => rfl
  | _ :: σ, k, f, a => by simp only [subR, subR_lam σ (k + 1), Expr.inst_lam]
theorem subR_pi : ∀ (σ : List Expr) (k : Nat) (f a : Expr), subR σ k (.pi f a) = .pi (subR σ k f) (subR σ (k + 1) a)
  | [], _, _, _ => rfl
  | _ :: σ, k, f, a => by simp only [subR, subR_pi σ (k + 1), Expr.inst_pi]
theorem subR_letE : ∀ (σ : List Expr) (k : Nat) (t v b : Expr), subR σ k (.letE t v b) = .letE (subR σ k t) (subR σ k v) (subR σ (k + 1) b)
  | [], _, _, _, _ => rfl
  | _ :: σ, k, t, v, b => by simp only [subR, subR_letE σ (k + 1), Expr.inst_letE]
theorem subR_closed : ∀ (σ : List Expr) (k : Nat) (e : Expr), Cl k e → subR σ k e = e
  | [], _, _, _ => rfl
  | a :: σ, k, e, h => by
    show (subR σ (k + 1) e).inst a k = e
    rw [subR_closed σ (k + 1) e (closedAt_mono (Nat.le_succ k) h)]; exact inst_closed a e k h
theorem subR_hit : ∀ (σ : List Expr) (k j : Nat) (a : Expr), σ[j]? = some a → subR σ k (.bvar (k + j)) = a.liftN k 0
  | [], _, _, _, h => by simp at h
  | b :: σ, k, 0, a, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    show (subR σ (k + 1) (.bvar k)).inst b k = _
    rw [subR_closed σ (k + 1) (.bvar k) (Cl.bvar k)]; simp [Expr.inst]
  | b :: σ, k, j + 1, a, h => by
    show (subR σ (k + 1) (.bvar (k + (j + 1)))).inst b k = _
    rw [show k + (j + 1) = (k + 1) + j by omega, subR_hit σ (k + 1) j a (by simpa using h),
      ProvedCore.Numbers.inst_lift a b (k + 1) 0 k (Nat.zero_le _) (by omega)]
    rfl
theorem subR_above : ∀ (σ : List Expr) (k j : Nat), k ≤ j → subR σ k (.bvar (j + σ.length)) = .bvar j
  | [], _, _, _ => rfl
  | b :: σ, k, j, h => by
    show (subR σ (k + 1) (.bvar (j + (σ.length + 1)))).inst b k = _
    rw [show j + (σ.length + 1) = (j + 1) + σ.length by omega, subR_above σ (k + 1) (j + 1) (by omega)]
    simp [Expr.inst, show ¬ j + 1 < k by omega, show ¬ j + 1 = k by omega]

/-! ## Node by node -/

def SubEq (σ : List Expr) (k : Nat) (e r : Expr) : Prop := subR σ k e = r

theorem SubEq.closed (σ : List Expr) (k : Nat) (e : Expr) (h : Cl k e) : SubEq σ k e e := subR_closed σ k e h
theorem SubEq.none (k : Nat) (e : Expr) : SubEq [] k e e := rfl
theorem SubEq.hit (σ : List Expr) (k j i : Nat) (a a' : Expr) (h : At σ j a) (hi : Nat.add k j = i) (hl : LiftEq k a 0 a') : SubEq σ k (.bvar i) a' := by
  unfold LiftEq at hl; subst hl; subst hi; exact subR_hit σ k j a h
theorem SubEq.above (σ : List Expr) (k n j i : Nat) (hn : σ.length = n) (hi : Nat.add j n = i) (h : Nat.ble k j = true) : SubEq σ k (.bvar i) (.bvar j) := by
  subst hn; subst hi; exact subR_above σ k j (Nat.le_of_ble_eq_true h)
theorem SubEq.app (σ : List Expr) (k : Nat) (f a f' a' : Expr) (hf : SubEq σ k f f') (ha : SubEq σ k a a') : SubEq σ k (.app f a) (.app f' a') := by
  unfold SubEq at *; subst hf ha; exact subR_app σ k f a
theorem SubEq.lam (σ : List Expr) (k : Nat) (f a f' a' : Expr) (hf : SubEq σ k f f') (ha : SubEq σ (Nat.succ k) a a') : SubEq σ k (.lam f a) (.lam f' a') := by
  unfold SubEq at *; subst hf ha; exact subR_lam σ k f a
theorem SubEq.pi (σ : List Expr) (k : Nat) (f a f' a' : Expr) (hf : SubEq σ k f f') (ha : SubEq σ (Nat.succ k) a a') : SubEq σ k (.pi f a) (.pi f' a') := by
  unfold SubEq at *; subst hf ha; exact subR_pi σ k f a
theorem SubEq.letE (σ : List Expr) (k : Nat) (t v b t' v' b' : Expr) (ht : SubEq σ k t t') (hv : SubEq σ k v v') (hb : SubEq σ (Nat.succ k) b b') :
    SubEq σ k (.letE t v b) (.letE t' v' b') := by
  unfold SubEq at *; subst ht hv hb; exact subR_letE σ k t v b

/-! ## β -/

/-- `e` head-reduces to `b` with `σ` put in: `e` is a λ with as many binders, applied to them. -/
def BN (E : Env) (e : Expr) (σ : List Expr) (b : Expr) : Prop := C E e (subR σ 0 b)

theorem BN.nil (E : Env) (e : Expr) : BN E e [] e := C.refl E e
theorem BN.cons (E : Env) (e : Expr) (σ : List Expr) (A b a : Expr) (h : BN E e σ (.lam A b)) : BN E (.app e a) (a :: σ) b := by
  unfold BN at *
  rw [subR_lam] at h
  exact C.beta E e (subR σ 0 A) (subR σ 1 b) a _ h rfl
theorem BN.done (E : Env) (e : Expr) (σ : List Expr) (b r : Expr) (h : BN E e σ b) (hs : SubEq σ 0 b r) : C E e r := by
  unfold SubEq at hs; subst hs; exact h

/-! ## The type of an application -/

/-- `f` has the type `T` with `σ` put in. -/
def Sp (E : Env) (Γ : List Expr) (f T : Expr) (σ : List Expr) : Prop := J E Γ f (subR σ 0 T)

theorem Sp.start (E : Env) (Γ : List Expr) (f T : Expr) (h : J E Γ f T) : Sp E Γ f T [] := h
theorem Sp.app (E : Env) (Γ : List Expr) (f A B : Expr) (σ : List Expr) (a A' ta : Expr) (h : Sp E Γ f (.pi A B) σ) (hA : SubEq σ 0 A A') (ha : J E Γ a ta)
    (hd : Q E Γ ta A') : Sp E Γ (.app f a) B (a :: σ) := by
  unfold SubEq at hA; subst hA
  unfold Sp at *
  rw [subR_pi] at h
  exact J.app1 E Γ f a _ (subR σ 1 B) ta _ h ha hd rfl
theorem Sp.app0 (E : Env) (Γ : List Expr) (f A B : Expr) (σ : List Expr) (a A' : Expr) (h : Sp E Γ f (.pi A B) σ) (hA : SubEq σ 0 A A') (ha : J E Γ a A') :
    Sp E Γ (.app f a) B (a :: σ) := Sp.app E Γ f A B σ a A' A' h hA ha (Q.refl E Γ A')
theorem Sp.done (E : Env) (Γ : List Expr) (f T : Expr) (σ : List Expr) (T' : Expr) (h : Sp E Γ f T σ) (hs : SubEq σ 0 T T') : J E Γ f T' := by
  unfold SubEq at hs; subst hs; exact h
/-- Where the type is no Π as it stands: reduced, and begun anew. -/
theorem Sp.red (E : Env) (Γ : List Expr) (f T A B a ta : Expr) (h : J E Γ f T) (hr : R E Γ T (.pi A B)) (ha : J E Γ a ta) (hd : Q E Γ ta A) :
    Sp E Γ (.app f a) B [a] := J.app E Γ f a T A B ta _ h hr ha hd rfl

/-! ## The residual type of a telescope -/

/-- `piResidual` of `T` with `σ` put in. -/
def PR (σ : List Expr) (T : Expr) (as : List Expr) (r : Expr) : Prop := PiRes (subR σ 0 T) as r

theorem PR.nil (σ : List Expr) (T r : Expr) (h : SubEq σ 0 T r) : PR σ T [] r := by unfold SubEq at h; subst h; exact PiRes.nil _
theorem PR.cons (σ : List Expr) (A B a : Expr) (as : List Expr) (r : Expr) (h : PR (a :: σ) B as r) : PR σ (.pi A B) (a :: as) r := by
  unfold PR at *; rw [subR_pi]; exact PiRes.cons _ _ a _ as r rfl h
theorem PR.force (σ : List Expr) (T T' : Expr) (as : List Expr) (r : Expr) (hs : SubEq σ 0 T T') (h : PR [] T' as r) : PR σ T as r := by
  unfold SubEq at hs; subst hs; exact h
theorem PR.start (T : Expr) (as : List Expr) (r : Expr) (h : PR [] T as r) : PiRes T as r := h

end KernelAcceptance
