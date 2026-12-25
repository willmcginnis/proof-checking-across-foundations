/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance.
-/
import Fragment.Decl
import ProvedCore.Basics
import ProvedCore.LevelFacts

/-!
# The rules in the form the producer uses

The lemmas here restate a rule of con-leche's fragment (`Fragment/Rules.lean`), justify a shortcut of the producer, or restate a computation
the rules mention (`inst`, `liftN`, `instL`, `closedAt`, `lparamsIn`), so that a proof term built
from them asks the kernel for little evaluation: a substitution or a lifting appears as an
equation proved node by node (`InstEq`, `LiftEq`); some other premises the kernel does evaluate. The judgments are
quantified over the level oracle (and, for `C`, over the context), so every proof term is closed.
-/

namespace KernelAcceptance

open Fragment

/-- `Infer` at every oracle. -/
def J (E : Env) (Γ : List Expr) (e T : Expr) : Prop := ∀ o : LevelOracle, @Infer o E Γ e T
/-- `Red` at every oracle and in every context. -/
def C (E : Env) (a b : Expr) : Prop := ∀ (Γ : List Expr) (o : LevelOracle), @Red o E Γ a b
/-- `Red` at every oracle. -/
def R (E : Env) (Γ : List Expr) (a b : Expr) : Prop := ∀ o : LevelOracle, @Red o E Γ a b
/-- `DefEq` at every oracle. -/
def Q (E : Env) (Γ : List Expr) (a b : Expr) : Prop := ∀ o : LevelOracle, @DefEq o E Γ a b
/-- A λ telescope comparison: a `DefEqLams`, or a `DefEq` with its typed premise. (0.4.1) Said here of con-leche's rules. Until 0.4.0 it was `ProvedCore.LamOk`, which since proved-core 0.15.0
is said of the rules that the core works with, those with a switch. -/
def LOk (E : Env) (Γ : List Expr) (a b : Expr) : Prop :=
  ∀ o : LevelOracle, @DefEqLams o E Γ a b ∨
    (@DefEq o E Γ a b ∧ ∃ t₁ t₂, @Infer o E Γ a t₁ ∧ @Infer o E Γ b t₂ ∧ @DefEq o E Γ t₁ t₂)

def InstEq (e a : Expr) (k : Nat) (r : Expr) : Prop := Expr.inst e a k = r
def LiftEq (n : Nat) (e : Expr) (k : Nat) (r : Expr) : Prop := Expr.liftN n e k = r
def Cl (k : Nat) (e : Expr) : Prop := e.closedAt k = true
def LP (ps : List Name) (e : Expr) : Prop := e.lparamsIn ps = true
def InstLEq (ps : List Name) (ls : List Level) (e r : Expr) : Prop := Expr.instL ps ls e = r

/-! ## Closedness -/

theorem closedAt_mono : ∀ {e : Expr} {j k : Nat}, j ≤ k → e.closedAt j = true → e.closedAt k = true
  | .bvar i, j, k, h, hc => by
    simp only [Expr.closedAt, decide_eq_true_eq] at hc ⊢; omega
  | .sort _, _, _, _, _ => rfl
  | .const _ _, _, _, _, _ => rfl
  | .app f a, j, k, h, hc => by
    simp only [Expr.closedAt, Bool.and_eq_true] at hc ⊢
    exact ⟨closedAt_mono h hc.1, closedAt_mono h hc.2⟩
  | .lam A b, j, k, h, hc => by
    simp only [Expr.closedAt, Bool.and_eq_true] at hc ⊢
    exact ⟨closedAt_mono h hc.1, closedAt_mono (Nat.succ_le_succ h) hc.2⟩
  | .pi A b, j, k, h, hc => by
    simp only [Expr.closedAt, Bool.and_eq_true] at hc ⊢
    exact ⟨closedAt_mono h hc.1, closedAt_mono (Nat.succ_le_succ h) hc.2⟩
  | .letE T v b, j, k, h, hc => by
    simp only [Expr.closedAt, Bool.and_eq_true] at hc ⊢
    exact ⟨⟨closedAt_mono h hc.1.1, closedAt_mono h hc.1.2⟩, closedAt_mono (Nat.succ_le_succ h) hc.2⟩

theorem Cl.mono (j k : Nat) (e : Expr) (h : Nat.ble j k = true) (hc : Cl j e) : Cl k e :=
  closedAt_mono (Nat.le_of_ble_eq_true h) hc
theorem Cl.bvar (i : Nat) : Cl (Nat.succ i) (.bvar i) := by simp [Cl, Expr.closedAt]
theorem Cl.sort (u : Level) : Cl 0 (.sort u) := rfl
theorem Cl.const (c : Name) (ls : List Level) : Cl 0 (.const c ls) := rfl
theorem Cl.app (k : Nat) (f a : Expr) (hf : Cl k f) (ha : Cl k a) : Cl k (.app f a) := by
  unfold Cl at *; simp [Expr.closedAt, hf, ha]
theorem Cl.lam (k : Nat) (A b : Expr) (hf : Cl k A) (ha : Cl (Nat.succ k) b) : Cl k (.lam A b) := by
  unfold Cl at *; simp only [Expr.closedAt, hf, Bool.true_and]; exact ha
theorem Cl.pi (k : Nat) (A b : Expr) (hf : Cl k A) (ha : Cl (Nat.succ k) b) : Cl k (.pi A b) := by
  unfold Cl at *; simp only [Expr.closedAt, hf, Bool.true_and]; exact ha
theorem Cl.letE (k : Nat) (T v b : Expr) (hT : Cl k T) (hv : Cl k v) (hb : Cl (Nat.succ k) b) :
    Cl k (.letE T v b) := by
  unfold Cl at *; simp only [Expr.closedAt, hT, hv, Bool.true_and]; exact hb

/-! ## Lifting -/

theorem liftN_closed (n : Nat) : ∀ (e : Expr) (k : Nat), e.closedAt k = true → e.liftN n k = e
  | .bvar i, k, h => by
    simp only [Expr.closedAt, decide_eq_true_eq] at h
    simp [Expr.liftN, h]
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .app f a, k, h => by
    simp only [Expr.closedAt, Bool.and_eq_true] at h
    simp [liftN_closed n f k h.1, liftN_closed n a k h.2]
  | .lam A b, k, h => by
    simp only [Expr.closedAt, Bool.and_eq_true] at h
    simp [liftN_closed n A k h.1, liftN_closed n b (k + 1) h.2]
  | .pi A b, k, h => by
    simp only [Expr.closedAt, Bool.and_eq_true] at h
    simp [liftN_closed n A k h.1, liftN_closed n b (k + 1) h.2]
  | .letE T v b, k, h => by
    simp only [Expr.closedAt, Bool.and_eq_true] at h
    simp [liftN_closed n T k h.1.1, liftN_closed n v k h.1.2, liftN_closed n b (k + 1) h.2]

theorem liftN_zero : ∀ (e : Expr) (k : Nat), e.liftN 0 k = e
  | .bvar i, k => by simp [Expr.liftN]
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app f a, k => by simp [liftN_zero f k, liftN_zero a k]
  | .lam A b, k => by simp [liftN_zero A k, liftN_zero b (k + 1)]
  | .pi A b, k => by simp [liftN_zero A k, liftN_zero b (k + 1)]
  | .letE T v b, k => by simp [liftN_zero T k, liftN_zero v k, liftN_zero b (k + 1)]

theorem LiftEq.closed (n : Nat) (e : Expr) (k : Nat) (h : Cl k e) : LiftEq n e k e := liftN_closed n e k h
theorem LiftEq.zero (e : Expr) (k : Nat) : LiftEq 0 e k e := liftN_zero e k
theorem LiftEq.bvar (n i k j : Nat) (h : Nat.ble k i = true) (hj : Nat.add i n = j) :
    LiftEq n (.bvar i) k (.bvar j) := by
  subst hj
  have : ¬ i < k := Nat.not_lt.mpr (Nat.le_of_ble_eq_true h)
  simp [LiftEq, Expr.liftN, this]
theorem LiftEq.app (n : Nat) (f a : Expr) (k : Nat) (f' a' : Expr) (hf : LiftEq n f k f')
    (ha : LiftEq n a k a') : LiftEq n (.app f a) k (.app f' a') := by
  unfold LiftEq at *; subst hf ha; rfl
theorem LiftEq.lam (n : Nat) (f a : Expr) (k : Nat) (f' a' : Expr) (hf : LiftEq n f k f')
    (ha : LiftEq n a (Nat.succ k) a') : LiftEq n (.lam f a) k (.lam f' a') := by
  unfold LiftEq at *; subst hf ha; rfl
theorem LiftEq.pi (n : Nat) (f a : Expr) (k : Nat) (f' a' : Expr) (hf : LiftEq n f k f')
    (ha : LiftEq n a (Nat.succ k) a') : LiftEq n (.pi f a) k (.pi f' a') := by
  unfold LiftEq at *; subst hf ha; rfl
theorem LiftEq.letE (n : Nat) (T v b : Expr) (k : Nat) (T' v' b' : Expr) (hT : LiftEq n T k T')
    (hv : LiftEq n v k v') (hb : LiftEq n b (Nat.succ k) b') : LiftEq n (.letE T v b) k (.letE T' v' b') := by
  unfold LiftEq at *; subst hT hv hb; rfl

/-! ## Instantiation -/

theorem inst_closed (a : Expr) : ∀ (e : Expr) (k : Nat), e.closedAt k = true → e.inst a k = e
  | .bvar i, k, h => by
    simp only [Expr.closedAt, decide_eq_true_eq] at h
    simp [Expr.inst, h]
  | .sort _, _, _ => rfl
  | .const _ _, _, _ => rfl
  | .app f b, k, h => by
    simp only [Expr.closedAt, Bool.and_eq_true] at h
    simp [inst_closed a f k h.1, inst_closed a b k h.2]
  | .lam A b, k, h => by
    simp only [Expr.closedAt, Bool.and_eq_true] at h
    simp [inst_closed a A k h.1, inst_closed a b (k + 1) h.2]
  | .pi A b, k, h => by
    simp only [Expr.closedAt, Bool.and_eq_true] at h
    simp [inst_closed a A k h.1, inst_closed a b (k + 1) h.2]
  | .letE T v b, k, h => by
    simp only [Expr.closedAt, Bool.and_eq_true] at h
    simp [inst_closed a T k h.1.1, inst_closed a v k h.1.2, inst_closed a b (k + 1) h.2]

theorem InstEq.closed (e a : Expr) (k : Nat) (h : Cl k e) : InstEq e a k e := inst_closed a e k h
theorem InstEq.hit (a : Expr) (k : Nat) (a' : Expr) (h : LiftEq k a 0 a') : InstEq (.bvar k) a k a' := by
  unfold InstEq LiftEq at *; simp [Expr.inst, h]
theorem InstEq.above (i : Nat) (a : Expr) (k : Nat) (h : Nat.ble k i = true) :
    InstEq (.bvar (Nat.succ i)) a k (.bvar i) := by
  have h' := Nat.le_of_ble_eq_true h
  have h1 : ¬ i + 1 < k := by omega
  have h2 : ¬ i + 1 = k := by omega
  simp [InstEq, Expr.inst, h1, h2]
theorem InstEq.app (f b a : Expr) (k : Nat) (f' b' : Expr) (hf : InstEq f a k f') (hb : InstEq b a k b') :
    InstEq (.app f b) a k (.app f' b') := by
  unfold InstEq at *; subst hf hb; rfl
theorem InstEq.lam (f b a : Expr) (k : Nat) (f' b' : Expr) (hf : InstEq f a k f')
    (hb : InstEq b a (Nat.succ k) b') : InstEq (.lam f b) a k (.lam f' b') := by
  unfold InstEq at *; subst hf hb; rfl
theorem InstEq.pi (f b a : Expr) (k : Nat) (f' b' : Expr) (hf : InstEq f a k f')
    (hb : InstEq b a (Nat.succ k) b') : InstEq (.pi f b) a k (.pi f' b') := by
  unfold InstEq at *; subst hf hb; rfl
theorem InstEq.letE (T v b a : Expr) (k : Nat) (T' v' b' : Expr) (hT : InstEq T a k T') (hv : InstEq v a k v')
    (hb : InstEq b a (Nat.succ k) b') : InstEq (.letE T v b) a k (.letE T' v' b') := by
  unfold InstEq at *; subst hT hv hb; rfl

/-! ## Level parameters -/

theorem LP.bvar (ps : List Name) (i : Nat) : LP ps (.bvar i) := rfl
theorem LP.sort (ps : List Name) (u : Level) (h : u.paramsIn ps = true) : LP ps (.sort u) := h
theorem LP.const (ps : List Name) (c : Name) (ls : List Level) (h : ls.all (·.paramsIn ps) = true) :
    LP ps (.const c ls) := h
theorem LP.const0 (ps : List Name) (c : Name) : LP ps (.const c []) := rfl
theorem LP.app (ps : List Name) (f a : Expr) (hf : LP ps f) (ha : LP ps a) : LP ps (.app f a) := by
  unfold LP at *; simp [Expr.lparamsIn, hf, ha]
theorem LP.lam (ps : List Name) (f a : Expr) (hf : LP ps f) (ha : LP ps a) : LP ps (.lam f a) := by
  unfold LP at *; simp [Expr.lparamsIn, hf, ha]
theorem LP.pi (ps : List Name) (f a : Expr) (hf : LP ps f) (ha : LP ps a) : LP ps (.pi f a) := by
  unfold LP at *; simp [Expr.lparamsIn, hf, ha]
theorem LP.letE (ps : List Name) (T v b : Expr) (hT : LP ps T) (hv : LP ps v) (hb : LP ps b) :
    LP ps (.letE T v b) := by
  unfold LP at *; simp [Expr.lparamsIn, hT, hv, hb]

theorem subst_noParams (ps : List Name) (ls : List Level) : ∀ u : Level, u.paramsIn [] = true → u.subst ps ls = u
  | .zero, _ => rfl
  | .succ l, h => by simp only [Level.paramsIn] at h; simp [Level.subst, subst_noParams ps ls l h]
  | .max a b, h => by
    simp only [Level.paramsIn, Bool.and_eq_true] at h
    simp [Level.subst, subst_noParams ps ls a h.1, subst_noParams ps ls b h.2]
  | .imax a b, h => by
    simp only [Level.paramsIn, Bool.and_eq_true] at h
    simp [Level.subst, subst_noParams ps ls a h.1, subst_noParams ps ls b h.2]
  | .param n, h => by simp [Level.paramsIn] at h

theorem instL_noParams (ps : List Name) (ls : List Level) :
    ∀ e : Expr, e.lparamsIn [] = true → e.instL ps ls = e
  | .bvar _, _ => rfl
  | .sort u, h => by simp [subst_noParams ps ls u h]
  | .const c us, h => by
    simp only [Expr.lparamsIn, List.all_eq_true] at h
    simp only [Expr.instL_const, Expr.const.injEq, true_and]
    have : ∀ us : List Level, (∀ x ∈ us, x.paramsIn [] = true) → us.map (Level.subst ps ls) = us := by
      intro us
      induction us with
      | nil => intro _; rfl
      | cons u us ih =>
        intro h
        simp [subst_noParams ps ls u (h u (by simp)), ih (fun x hx => h x (by simp [hx]))]
    exact this us h
  | .app f a, h => by
    simp only [Expr.lparamsIn, Bool.and_eq_true] at h
    simp [instL_noParams ps ls f h.1, instL_noParams ps ls a h.2]
  | .lam f a, h => by
    simp only [Expr.lparamsIn, Bool.and_eq_true] at h
    simp [instL_noParams ps ls f h.1, instL_noParams ps ls a h.2]
  | .pi f a, h => by
    simp only [Expr.lparamsIn, Bool.and_eq_true] at h
    simp [instL_noParams ps ls f h.1, instL_noParams ps ls a h.2]
  | .letE T v b, h => by
    simp only [Expr.lparamsIn, Bool.and_eq_true] at h
    simp [instL_noParams ps ls T h.1.1, instL_noParams ps ls v h.1.2, instL_noParams ps ls b h.2]

theorem subst_nil : ∀ u : Level, u.subst [] [] = u
  | .zero => rfl
  | .succ l => by simp [Level.subst, subst_nil l]
  | .max a b => by simp [Level.subst, subst_nil a, subst_nil b]
  | .imax a b => by simp [Level.subst, subst_nil a, subst_nil b]
  | .param n => rfl

theorem instL_nil : ∀ e : Expr, e.instL [] [] = e
  | .bvar _ => rfl
  | .sort u => by simp [subst_nil u]
  | .const c us => by
    have h : us.map (Level.subst [] []) = us := by
      induction us with
      | nil => rfl
      | cons u us ih => simp [subst_nil u, ih]
    simp [h]
  | .app f a => by simp [instL_nil f, instL_nil a]
  | .lam f a => by simp [instL_nil f, instL_nil a]
  | .pi f a => by simp [instL_nil f, instL_nil a]
  | .letE T v b => by simp [instL_nil T, instL_nil v, instL_nil b]

theorem InstLEq.same (ps : List Name) (ls : List Level) (e : Expr) (h : LP [] e) : InstLEq ps ls e e :=
  instL_noParams ps ls e h
theorem InstLEq.sort (ps : List Name) (ls : List Level) (u v : Level) (h : u.subst ps ls = v) :
    InstLEq ps ls (.sort u) (.sort v) := by unfold InstLEq; simp [h]
theorem InstLEq.const (ps : List Name) (ls : List Level) (c : Name) (us vs : List Level)
    (h : us.map (Level.subst ps ls) = vs) : InstLEq ps ls (.const c us) (.const c vs) := by
  unfold InstLEq; simp [h]
theorem InstLEq.app (ps : List Name) (ls : List Level) (f a f' a' : Expr) (hf : InstLEq ps ls f f')
    (ha : InstLEq ps ls a a') : InstLEq ps ls (.app f a) (.app f' a') := by
  unfold InstLEq at *; subst hf ha; rfl
theorem InstLEq.lam (ps : List Name) (ls : List Level) (f a f' a' : Expr) (hf : InstLEq ps ls f f')
    (ha : InstLEq ps ls a a') : InstLEq ps ls (.lam f a) (.lam f' a') := by
  unfold InstLEq at *; subst hf ha; rfl
theorem InstLEq.pi (ps : List Name) (ls : List Level) (f a f' a' : Expr) (hf : InstLEq ps ls f f')
    (ha : InstLEq ps ls a a') : InstLEq ps ls (.pi f a) (.pi f' a') := by
  unfold InstLEq at *; subst hf ha; rfl
theorem InstLEq.letE (ps : List Name) (ls : List Level) (T v b T' v' b' : Expr) (hT : InstLEq ps ls T T')
    (hv : InstLEq ps ls v v') (hb : InstLEq ps ls b b') : InstLEq ps ls (.letE T v b) (.letE T' v' b') := by
  unfold InstLEq at *; subst hT hv hb; rfl

/-! ## The environment: lookups, extension, freshness -/

def Look (E : Env) (c : Name) (ci : ConstInfo) : Prop := E.find? c = some ci
def Fresh (E : Env) (c : Name) : Prop := E.find? c = none
def Ext (E E' : Env) : Prop := ∀ c ci, E.find? c = some ci → E'.find? c = some ci

theorem Look.new (E : Env) (c : Name) (ci : ConstInfo) : Look (E.add c ci) c ci := by
  simp [Look, Env.find?_add]
theorem Ext.step (E : Env) (c : Name) (ci : ConstInfo) (h : Fresh E c) : Ext E (E.add c ci) := by
  intro x cx hx
  rw [Env.find?_add]
  by_cases hxc : x = c
  · subst hxc; rw [h] at hx; cases hx
  · simp [hxc, hx]
theorem Ext.trans (E E' E'' : Env) (h : Ext E E') (h' : Ext E' E'') : Ext E E'' :=
  fun c ci hc => h' c ci (h c ci hc)
theorem Look.ext (E E' : Env) (c : Name) (ci : ConstInfo) (h : Ext E E') (hl : Look E c ci) : Look E' c ci :=
  h c ci hl

/-- A number for a name: its characters in base `b`, modulo `p`. -/
def key (b p : Nat) (l : List Char) : Nat := l.foldl (fun a c => (a * b + c.toNat) % p) 1
def nkey (b p : Nat) (s : Name) : Nat := key b p s.toList

theorem nkey_eq (b p : Nat) (s : Name) (l : List Char) (n : Nat) (hs : s = String.ofList l) (h : key b p l = n) :
    nkey b p s = n := by
  subst hs; simp [nkey, h]

/-- Every stored name's number is a set bit of `M`. -/
def Cov (b p : Nat) (E : Env) (M : Nat) : Prop := ∀ c, E.find? c ≠ none → M.testBit (nkey b p c) = true

theorem Cov.empty (b p : Nat) : Cov b p Env.empty 0 := by intro c h; exact absurd rfl h
theorem Cov.add (b p : Nat) (E : Env) (M : Nat) (c : Name) (ci : ConstInfo) (n M' : Nat) (h : Cov b p E M)
    (hn : nkey b p c = n) (hM : Nat.lor M (Nat.shiftLeft 1 n) = M') : Cov b p (E.add c ci) M' := by
  intro x hx
  subst hM
  show (M ||| (1 <<< n)).testBit _ = true
  rw [Nat.testBit_or]
  rw [Env.find?_add] at hx
  by_cases hxc : x = c
  · subst hxc; subst hn; simp [Nat.testBit_shiftLeft]
  · simp only [hxc, ↓reduceIte] at hx
    simp [h x hx]
theorem Cov.fresh (b p : Nat) (E : Env) (M : Nat) (c : Name) (n : Nat) (h : Cov b p E M) (hn : nkey b p c = n)
    (hb : Nat.testBit M n = false) : Fresh E c := by
  unfold Fresh
  cases hx : E.find? c with
  | none => rfl
  | some ci =>
    have := h c (by simp [hx])
    rw [hn, hb] at this
    cases this

/-! ## Head reduction -/

theorem C.toR (E : Env) (Γ : List Expr) (a b : Expr) (h : C E a b) : R E Γ a b := h Γ
theorem C.refl (E : Env) (a : Expr) : C E a a := fun _ _ => .refl
theorem C.trans (E : Env) (a b c : Expr) (h : C E a b) (h' : C E b c) : C E a c :=
  fun Γ o => .trans (h Γ o) (h' Γ o)
theorem C.appFn (E : Env) (f f' a : Expr) (h : C E f f') : C E (.app f a) (.app f' a) :=
  fun Γ o => .appFn (h Γ o)
theorem C.beta0 (E : Env) (A b a r : Expr) (h : InstEq b a 0 r) : C E (.app (.lam A b) a) r := by
  unfold InstEq at h; subst h; exact fun _ _ => .beta
theorem C.beta (E : Env) (f A b a r : Expr) (hf : C E f (.lam A b)) (h : InstEq b a 0 r) : C E (.app f a) r := by
  unfold InstEq at h; subst h; exact fun Γ o => .trans (.appFn (hf Γ o)) .beta
theorem C.zeta (E : Env) (T v b r : Expr) (h : InstEq b v 0 r) : C E (.letE T v b) r := by
  unfold InstEq at h; subst h; exact fun _ _ => .zeta
theorem C.delta (E : Env) (c : Name) (ls : List Level) (ci : ConstInfo) (ps : List Name) (T v r : Expr)
    (hc : Look E c ci) (hci : ci = ⟨ps, T, .defn v⟩) (hl : ls.length = ps.length) (h : InstLEq ps ls v r) :
    C E (.const c ls) r := by
  unfold InstLEq at h; subst hci h; exact fun _ _ => .delta hc rfl hl
theorem C.delta0 (E : Env) (c : Name) (ci : ConstInfo) (T v : Expr)
    (hc : Look E c ci) (hci : ci = ⟨[], T, .defn v⟩) : C E (.const c []) v :=
  C.delta E c [] ci [] T v v hc hci rfl (instL_nil v)

theorem R.refl (E : Env) (Γ : List Expr) (a : Expr) : R E Γ a a := fun _ => .refl
theorem R.trans (E : Env) (Γ : List Expr) (a b c : Expr) (h : R E Γ a b) (h' : R E Γ b c) : R E Γ a c :=
  fun o => .trans (h o) (h' o)
theorem R.appFn (E : Env) (Γ : List Expr) (f f' a : Expr) (h : R E Γ f f') : R E Γ (.app f a) (.app f' a) :=
  fun o => .appFn (h o)
theorem R.beta (E : Env) (Γ : List Expr) (f A b a r : Expr) (hf : R E Γ f (.lam A b)) (h : InstEq b a 0 r) :
    R E Γ (.app f a) r := by
  unfold InstEq at h; subst h; exact fun o => .trans (.appFn (hf o)) .beta

/-! ## Inference -/

theorem J.sort (E : Env) (Γ : List Expr) (u : Level) : J E Γ (.sort u) (.sort (.succ u)) := fun _ => .sort
/-- `Γ[i]? = some A`, built entry by entry. -/
def At (Γ : List Expr) (i : Nat) (A : Expr) : Prop := Γ[i]? = some A
theorem At.zero (Γ : List Expr) (A : Expr) : At (A :: Γ) 0 A := rfl
theorem At.succ (Γ : List Expr) (B : Expr) (i : Nat) (A : Expr) (h : At Γ i A) : At (B :: Γ) (Nat.succ i) A := h
theorem J.bvar (E : Env) (Γ : List Expr) (i : Nat) (A T : Expr) (h : At Γ i A) (hT : LiftEq (Nat.succ i) A 0 T) :
    J E Γ (.bvar i) T := by
  unfold LiftEq at hT; subst hT; exact fun _ => .bvar h
theorem J.const (E : Env) (Γ : List Expr) (c : Name) (ls : List Level) (ci : ConstInfo) (ps : List Name)
    (T : Expr) (k : ConstKind) (r : Expr) (hc : Look E c ci) (hci : ci = ⟨ps, T, k⟩)
    (hl : ls.length = ps.length) (h : InstLEq ps ls T r) : J E Γ (.const c ls) r := by
  unfold InstLEq at h; subst hci h; exact fun _ => .const hc hl
/-- The type of a stored constant without level parameters. -/
def Ty0 (ci : ConstInfo) (T : Expr) : Prop := ∃ k, ci = ⟨[], T, k⟩
theorem J.const0 (E : Env) (Γ : List Expr) (c : Name) (ci : ConstInfo) (T : Expr)
    (hc : Look E c ci) (hci : Ty0 ci T) : J E Γ (.const c []) T := by
  obtain ⟨k, hk⟩ := hci
  exact J.const E Γ c [] ci [] T k T hc hk rfl (instL_nil T)
theorem J.app (E : Env) (Γ : List Expr) (f a tf A B ta T : Expr) (hf : J E Γ f tf) (hr : R E Γ tf (.pi A B))
    (ha : J E Γ a ta) (hd : Q E Γ ta A) (h : InstEq B a 0 T) : J E Γ (.app f a) T := by
  unfold InstEq at h; subst h; exact fun o => .app (hf o) (hr o) (ha o) (hd o)
theorem J.app1 (E : Env) (Γ : List Expr) (f a A B ta T : Expr) (hf : J E Γ f (.pi A B))
    (ha : J E Γ a ta) (hd : Q E Γ ta A) (h : InstEq B a 0 T) : J E Γ (.app f a) T :=
  J.app E Γ f a _ A B ta T hf (R.refl E Γ _) ha hd h
theorem J.app0 (E : Env) (Γ : List Expr) (f a A B T : Expr) (hf : J E Γ f (.pi A B))
    (ha : J E Γ a A) (h : InstEq B a 0 T) : J E Γ (.app f a) T :=
  J.app E Γ f a _ A B A T hf (R.refl E Γ _) ha (fun _ => .refl) h
theorem J.lam (E : Env) (Γ : List Expr) (A b s : Expr) (u : Level) (bt : Expr) (hA : J E Γ A s)
    (hs : R E Γ s (.sort u)) (hb : J E (A :: Γ) b bt) : J E Γ (.lam A b) (.pi A bt) :=
  fun o => .lam (hA o) (hs o) (hb o)
theorem J.lam0 (E : Env) (Γ : List Expr) (A b : Expr) (u : Level) (bt : Expr) (hA : J E Γ A (.sort u))
    (hb : J E (A :: Γ) b bt) : J E Γ (.lam A b) (.pi A bt) :=
  fun o => .lam (hA o) .refl (hb o)
theorem J.pi (E : Env) (Γ : List Expr) (A B s t : Expr) (u v : Level) (hA : J E Γ A s) (hs : R E Γ s (.sort u))
    (hB : J E (A :: Γ) B t) (ht : R E (A :: Γ) t (.sort v)) : J E Γ (.pi A B) (.sort (.imax u v)) :=
  fun o => .pi (hA o) (hs o) (hB o) (ht o)
theorem J.pi0 (E : Env) (Γ : List Expr) (A B : Expr) (u v : Level) (hA : J E Γ A (.sort u))
    (hB : J E (A :: Γ) B (.sort v)) : J E Γ (.pi A B) (.sort (.imax u v)) :=
  fun o => .pi (hA o) .refl (hB o) .refl
theorem J.letE (E : Env) (Γ : List Expr) (T v b s : Expr) (u : Level) (tv b' B : Expr) (hT : J E Γ T s)
    (hs : R E Γ s (.sort u)) (hv : J E Γ v tv) (hd : Q E Γ tv T) (hb : InstEq b v 0 b') (hB : J E Γ b' B) :
    J E Γ (.letE T v b) B := by
  unfold InstEq at hb; subst hb; exact fun o => .letE (hT o) (hs o) (hv o) (hd o) (hB o)

/-! ## Definitional equality -/

theorem Q.refl (E : Env) (Γ : List Expr) (a : Expr) : Q E Γ a a := fun _ => .refl
theorem Q.symm (E : Env) (Γ : List Expr) (a b : Expr) (h : Q E Γ a b) : Q E Γ b a := fun o => .symm (h o)
theorem Q.redL (E : Env) (Γ : List Expr) (a a' b : Expr) (h : R E Γ a a') (h' : Q E Γ a' b) : Q E Γ a b :=
  fun o => .redL (h o) (h' o)
theorem Q.redR (E : Env) (Γ : List Expr) (a b b' : Expr) (h : R E Γ b b') (h' : Q E Γ a b') : Q E Γ a b :=
  fun o => .symm (.redL (h o) (.symm (h' o)))
theorem Q.cL (E : Env) (Γ : List Expr) (a a' b : Expr) (h : C E a a') (h' : Q E Γ a' b) : Q E Γ a b :=
  fun o => .redL (h Γ o) (h' o)
theorem Q.cR (E : Env) (Γ : List Expr) (a b b' : Expr) (h : C E b b') (h' : Q E Γ a b') : Q E Γ a b :=
  fun o => .symm (.redL (h Γ o) (.symm (h' o)))
/-- The right side reduces to the left one. -/
theorem Q.cR0 (E : Env) (Γ : List Expr) (a b : Expr) (h : C E b a) : Q E Γ a b :=
  fun o => .symm (.redL (h Γ o) .refl)
theorem Q.cL0 (E : Env) (Γ : List Expr) (a b : Expr) (h : C E a b) : Q E Γ a b :=
  fun o => .redL (h Γ o) .refl
theorem Q.app (E : Env) (Γ : List Expr) (f a g b : Expr) (hf : Q E Γ f g) (ha : Q E Γ a b) :
    Q E Γ (.app f a) (.app g b) := fun o => .app (hf o) (ha o)
theorem Q.appA (E : Env) (Γ : List Expr) (f a b : Expr) (ha : Q E Γ a b) : Q E Γ (.app f a) (.app f b) :=
  fun o => .app .refl (ha o)
theorem Q.appF (E : Env) (Γ : List Expr) (f g a : Expr) (hf : Q E Γ f g) : Q E Γ (.app f a) (.app g a) :=
  fun o => .app (hf o) .refl
theorem Q.sort (E : Env) (Γ : List Expr) (u v : Level) (h : ProvedCore.Level.eq u v = true) :
    Q E Γ (.sort u) (.sort v) := fun _ => .sort (ProvedCore.LevelFacts.oracle_eq h)
theorem Q.const (E : Env) (Γ : List Expr) (c : Name) (us vs : List Level)
    (h : ProvedCore.Level.eqList us vs = true) : Q E Γ (.const c us) (.const c vs) :=
  fun _ => .const (ProvedCore.LevelFacts.eqList_oracle h)
theorem Q.pi (E : Env) (Γ : List Expr) (A B A' B' : Expr) (hA : Q E Γ A A') (hB : Q E (A' :: Γ) B B') :
    Q E Γ (.pi A B) (.pi A' B') := fun o => .pi (hA o) (hB o)
theorem Q.lam (E : Env) (Γ : List Expr) (a b : Expr) (h : LOk E Γ a b) : Q E Γ a b := fun o =>
  match h o with
  | .inl hl => .lams hl
  | .inr hr => hr.1
theorem LOk.refl (E : Env) (Γ : List Expr) (a : Expr) : LOk E Γ a a := fun _ => .inl .refl
theorem LOk.outer (E : Env) (Γ : List Expr) (A b A' b' : Expr) (hA : Q E Γ A A') (hb : LOk E (A' :: Γ) b b') :
    LOk E Γ (.lam A b) (.lam A' b') := fun o =>
  match hb o with
  | .inl hl => .inl (.outer (hA o) hl)
  | .inr ⟨hd, _, _, h₁, h₂, ht⟩ => .inl (.inner (hA o) hd h₁ h₂ ht)
theorem LOk.typed (E : Env) (Γ : List Expr) (a b t t' : Expr) (h : Q E Γ a b) (ha : J E Γ a t) (hb : J E Γ b t')
    (ht : Q E Γ t t') : LOk E Γ a b := fun o => .inr ⟨h o, t, t', ha o, hb o, ht o⟩
theorem Q.irrel (E : Env) (Γ : List Expr) (a ta sa : Expr) (u : Level) (b tb sb : Expr) (v : Level)
    (h1 : J E Γ a ta) (h2 : J E Γ ta sa) (h3 : R E Γ sa (.sort u)) (h4 : ProvedCore.Level.eq u .zero = true)
    (h5 : J E Γ b tb) (h6 : J E Γ tb sb) (h7 : R E Γ sb (.sort v)) (h8 : ProvedCore.Level.eq v .zero = true) :
    Q E Γ a b := fun o =>
  .proofIrrel (h1 o) (h2 o) (h3 o) (ProvedCore.LevelFacts.oracle_eq h4) (h5 o) (h6 o) (h7 o)
    (ProvedCore.LevelFacts.oracle_eq h8)

/-! ## Declarations -/

theorem defOk (E : Env) (c : Name) (ps : List Name) (T v s : Expr) (u : Level) (Tv : Expr) (hf : Fresh E c)
    (hT : J E [] T s) (hs : R E [] s (.sort u)) (hv : J E [] v Tv) (hd : Q E [] Tv T) (hpT : LP ps T)
    (hpv : LP ps v) : ∀ o : LevelOracle, @DefOk o E c ⟨ps, T, .defn v⟩ :=
  fun o => ⟨hf, ⟨s, u, hT o, hs o⟩, ⟨v, Tv, rfl, hv o, hd o, hpv⟩, hpT⟩
theorem thmOk (E : Env) (c : Name) (ps : List Name) (T v s : Expr) (u : Level) (Tv : Expr) (hf : Fresh E c)
    (hT : J E [] T s) (hs : R E [] s (.sort u)) (hv : J E [] v Tv) (hd : Q E [] Tv T) (hpT : LP ps T)
    (hpv : LP ps v) (hu : ProvedCore.Level.eq u .zero = true) :
    ∀ o : LevelOracle, @ThmOk o E c ⟨ps, T, .assumed⟩ v :=
  fun o => ⟨rfl, defOk E c ps T v s u Tv hf hT hs hv hd hpT hpv o,
    ⟨s, u, hT o, hs o, ProvedCore.LevelFacts.oracle_eq hu⟩⟩

end KernelAcceptance
