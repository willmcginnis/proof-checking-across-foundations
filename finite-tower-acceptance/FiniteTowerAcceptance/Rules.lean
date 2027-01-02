/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of finite-tower-acceptance 0.3.1. Most are the lemmas of kernel-acceptance
(`Rules.lean`, `RulesSub.lean`, `RulesGrow.lean`), said of the rules with heights; what is new is marked.
-/
import KernelAcceptance.RulesSub
import KernelAcceptance.RulesGrow
import FiniteTower.Checks

/-!
# The rules with heights in the form the producer uses

As in kernel-acceptance: each lemma restates a rule (`FiniteTower/Rules.lean`), so that a proof term built from them asks Lean's kernel to compare terms only
for syntactic equality. A computation on terms is an equation proved step by step (`InstEq`, `LiftEq`, `InstLEq`, `SubEq`, imported unchanged). New: all levels
that occur are closed, so every condition on heights is a Boolean about a few small numbers, which the kernel evaluates. The judgments hold at every level oracle.
-/

set_option autoImplicit false

namespace FiniteTowerAcceptance

open Fragment KernelAcceptance

/-! ## The setting -/

/-- What a derivation speaks of beside the environment: the number of levels, and at which elimination levels each recursor may be used. -/
structure Setting where
  /-- The highest sort. -/
  N : Nat
  /-- Each recursor with the levels into which it eliminates. -/
  elims : List (Name × List Nat)

/-- The list `t` holds the level `k` for the recursor `c`. -/
def elimsOf (t : List (Name × List Nat)) (c : Name) (k : Nat) : Prop := ∃ p ∈ t, p.1 = c ∧ k ∈ p.2
/-- The uses that the setting admits. -/
def Setting.adm (W : Setting) : Name → List Nat → Prop := FiniteTower.admits (elimsOf W.elims)

/-- `Infer` at every oracle. -/
def J (W : Setting) (E : Env) (Γ : List Expr) (e T : Expr) : Prop := ∀ o : LevelOracle, @FiniteTower.Infer o W.N W.adm E Γ e T
/-- `Red` at every oracle and in every context. -/
def C (W : Setting) (E : Env) (a b : Expr) : Prop := ∀ (Γ : List Expr) (o : LevelOracle), @FiniteTower.Red o W.N W.adm E Γ a b
/-- `Red` at every oracle. -/
def R (W : Setting) (E : Env) (Γ : List Expr) (a b : Expr) : Prop := ∀ o : LevelOracle, @FiniteTower.Red o W.N W.adm E Γ a b
/-- `DefEq` at every oracle. -/
def Q (W : Setting) (E : Env) (Γ : List Expr) (a b : Expr) : Prop := ∀ o : LevelOracle, @FiniteTower.DefEq o W.N W.adm E Γ a b
/-- `SubTy` at every oracle: every member of the type `a` is one of `b`. New. -/
def P (W : Setting) (E : Env) (Γ : List Expr) (a b : Expr) : Prop := ∀ o : LevelOracle, @FiniteTower.SubTy o W.N W.adm E Γ a b
/-- A λ telescope comparison: a `DefEqLams`, or a `DefEq` with its typed premise, the types compared by `SubTy`. -/
def LOk (W : Setting) (E : Env) (Γ : List Expr) (a b : Expr) : Prop :=
  ∀ o : LevelOracle, @FiniteTower.DefEqLams o W.N W.adm E Γ a b ∨
    (@FiniteTower.DefEq o W.N W.adm E Γ a b ∧
      ∃ t₁ t₂, @FiniteTower.Infer o W.N W.adm E Γ a t₁ ∧ @FiniteTower.Infer o W.N W.adm E Γ b t₂ ∧ @FiniteTower.SubTy o W.N W.adm E Γ t₁ t₂)

/-! ## Heights: conditions that the kernel evaluates. New. -/

/-- The number that a closed level stands for; none with a parameter in it. -/
def lvl : Level → Option Nat
  | .zero => some 0
  | .succ u => (lvl u).map Nat.succ
  | .max u v => match lvl u, lvl v with
    | some a, some b => some (Nat.max a b)
    | _, _ => none
  | .imax u v => match lvl u, lvl v with
    | some a, some b => some (bif Nat.beq b 0 then 0 else Nat.max a b)
    | _, _ => none
  | .param _ => none

/-- `u ≤ v`, both closed. -/
def leB (u v : Level) : Bool := match lvl u, lvl v with
  | some a, some b => Nat.ble a b
  | _, _ => false
/-- `u < w ≤ N`, both closed. -/
def sortB (N : Nat) (u w : Level) : Bool := match lvl u, lvl w with
  | some a, some b => Nat.ble (Nat.succ a) b && Nat.ble b N
  | _, _ => false
/-- `u ≤ N`, closed. -/
def topB (N : Nat) (u : Level) : Bool := match lvl u with
  | some a => Nat.ble a N
  | none => false
/-- `PiHeight N u v w`, all closed. -/
def piB (N : Nat) (u v w : Level) : Bool := match lvl u, lvl v, lvl w with
  | some a, some b, some c =>
    Nat.ble a N && (Nat.beq b 0 && Nat.beq c 0 || Nat.ble (Nat.succ a) c && Nat.ble b c && Nat.ble c N)
  | _, _, _ => false

theorem lvl_eval (u : Level) (n : Nat) (h : lvl u = some n) (φ : Name → Nat) : u.eval φ = n := by
  induction u generalizing n with
  | zero => exact Option.some.inj h
  | param _ => contradiction
  | succ u ih =>
    cases hu : lvl u with
    | none => simp [lvl, hu] at h
    | some a =>
      rw [Level.eval_succ, ih a hu]
      simpa [lvl, hu] using h
  | max u v ihu ihv =>
    simp only [lvl] at h
    split at h
    · next a b hu hv =>
        rw [Level.eval_max, ihu a hu, ihv b hv]
        exact Option.some.inj h
    · contradiction
  | imax u v ihu ihv =>
    simp only [lvl] at h
    split at h
    · next a b hu hv =>
        rw [Level.eval_imax, ihu a hu, ihv b hv, ← Option.some.inj h]
        cases b <;> rfl
    · contradiction
theorem leB_sound (u v : Level) (h : leB u v = true) : FiniteTower.LevelLe u v := by
  unfold leB at h
  split at h
  · next a b hu hv =>
      intro φ
      rw [lvl_eval u a hu φ, lvl_eval v b hv φ]
      exact Nat.le_of_ble_eq_true h
  · contradiction

/-- The tower numeral evaluates to its height under every valuation. -/
theorem rules_eval_num (N : Nat) (φ : Name → Nat) : (FiniteTower.num N).eval φ = N := by
  induction N with
  | zero => rfl
  | succ n ih => rw [FiniteTower.num, Level.eval_succ, ih]

theorem sortB_sound (N : Nat) (u w : Level) (h : sortB N u w = true) :
    FiniteTower.LevelLt u w ∧ FiniteTower.LevelLe w (FiniteTower.num N) := by
  unfold sortB at h
  split at h
  · next a b hu hw =>
      simp only [Bool.and_eq_true, Nat.ble_eq] at h
      constructor
      · intro φ
        rw [lvl_eval u a hu φ, lvl_eval w b hw φ]
        exact h.1
      · intro φ
        rw [lvl_eval w b hw φ, rules_eval_num]
        exact h.2
  · contradiction
theorem topB_sound (N : Nat) (u : Level) (h : topB N u = true) : FiniteTower.LevelLe u (FiniteTower.num N) := by
  unfold topB at h
  split at h
  · next a hu =>
      intro φ
      rw [lvl_eval u a hu φ, rules_eval_num]
      exact Nat.le_of_ble_eq_true h
  · contradiction
theorem piB_sound (N : Nat) (u v w : Level) (h : piB N u v w = true) : FiniteTower.PiHeight N u v w := by
  unfold piB at h
  split at h
  · next a b c hu hv hw =>
      intro φ
      rw [lvl_eval u a hu φ, lvl_eval v b hv φ, lvl_eval w c hw φ]
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq, and_assoc] at h
      exact h
  · contradiction

/-- The constant `c` may be used at the levels `ls`. -/
def Adm (W : Setting) (c : Name) (ls : List Level) : Prop := ∀ φ : Name → Nat, W.adm c (ls.map (Level.eval φ))
theorem Adm.nil (W : Setting) (c : Name) : Adm W c [] := by
  exact fun _ => Or.inl rfl
/-- A recursor at an elimination level: entry `i` of the setting's list holds it. -/
theorem Adm.elim (W : Setting) (c : Name) (u : Level) (k i : Nat) (ks : List Nat) (hi : W.elims[i]? = some (c, ks)) (hk : ks.contains k = true)
    (hu : lvl u = some k) : Adm W c [u] := by
  intro φ
  refine Or.inr ⟨k, ?_, (c, ks), List.mem_of_getElem? hi, rfl, List.contains_iff_mem.mp hk⟩
  simp only [List.map_cons, List.map_nil, lvl_eval u k hu φ]

/-! ## Head reduction -/

theorem C.toR (W : Setting) (E : Env) (Γ : List Expr) (a b : Expr) (h : C W E a b) : R W E Γ a b := by
  exact h Γ
theorem C.refl (W : Setting) (E : Env) (a : Expr) : C W E a a := by
  exact fun _ _ => .refl
theorem C.trans (W : Setting) (E : Env) (a b c : Expr) (h : C W E a b) (h' : C W E b c) : C W E a c := by
  exact fun Γ o => .trans (h Γ o) (h' Γ o)
theorem C.appFn (W : Setting) (E : Env) (f f' a : Expr) (h : C W E f f') : C W E (.app f a) (.app f' a) := by
  exact fun Γ o => .appFn (h Γ o)
theorem C.beta0 (W : Setting) (E : Env) (A b a r : Expr) (h : InstEq b a 0 r) : C W E (.app (.lam A b) a) r := by
  unfold InstEq at h
  subst h
  exact fun _ _ => .beta
theorem C.beta (W : Setting) (E : Env) (f A b a r : Expr) (hf : C W E f (.lam A b)) (h : InstEq b a 0 r) : C W E (.app f a) r := by
  unfold InstEq at h
  subst h
  exact fun Γ o => .trans (.appFn (hf Γ o)) .beta
theorem C.zeta (W : Setting) (E : Env) (T v b r : Expr) (h : InstEq b v 0 r) : C W E (.letE T v b) r := by
  unfold InstEq at h
  subst h
  exact fun _ _ => .zeta
theorem C.delta (W : Setting) (E : Env) (c : Name) (ls : List Level) (ci : ConstInfo) (ps : List Name) (T v r : Expr)
    (hc : Look E c ci) (hci : ci = ⟨ps, T, .defn v⟩) (hl : ls.length = ps.length) (h : InstLEq ps ls v r) :
    C W E (.const c ls) r := by
  unfold InstLEq at h
  subst hci h
  exact fun _ _ => .delta hc rfl hl
theorem C.delta0 (W : Setting) (E : Env) (c : Name) (ci : ConstInfo) (T v : Expr)
    (hc : Look E c ci) (hci : ci = ⟨[], T, .defn v⟩) : C W E (.const c []) v := by
  exact C.delta W E c [] ci [] T v v hc hci rfl (instL_nil v)
theorem R.refl (W : Setting) (E : Env) (Γ : List Expr) (a : Expr) : R W E Γ a a := by
  exact fun _ => .refl
theorem R.trans (W : Setting) (E : Env) (Γ : List Expr) (a b c : Expr) (h : R W E Γ a b) (h' : R W E Γ b c) : R W E Γ a c := by
  exact fun o => .trans (h o) (h' o)
theorem R.appFn (W : Setting) (E : Env) (Γ : List Expr) (f f' a : Expr) (h : R W E Γ f f') : R W E Γ (.app f a) (.app f' a) := by
  exact fun o => .appFn (h o)
theorem R.beta (W : Setting) (E : Env) (Γ : List Expr) (f A b a r : Expr) (hf : R W E Γ f (.lam A b)) (h : InstEq b a 0 r) :
    R W E Γ (.app f a) r := by
  unfold InstEq at h
  subst h
  exact fun o => .trans (.appFn (hf o)) .beta

/-! ## Inference -/

/-- Changed: any sort above `u`, up to `N`. -/
theorem J.sort (W : Setting) (E : Env) (Γ : List Expr) (u w : Level) (h : sortB W.N u w = true) : J W E Γ (.sort u) (.sort w) := by
  obtain ⟨hlt, hle⟩ := sortB_sound W.N u w h
  exact fun _ => .sort hlt hle
theorem J.bvar (W : Setting) (E : Env) (Γ : List Expr) (i : Nat) (A T : Expr) (h : At Γ i A) (hT : LiftEq (Nat.succ i) A 0 T) :
    J W E Γ (.bvar i) T := by
  unfold LiftEq at hT
  subst hT
  exact fun _ => .bvar h
/-- Changed: the use has to be admitted. -/
theorem J.const (W : Setting) (E : Env) (Γ : List Expr) (c : Name) (ls : List Level) (ci : ConstInfo) (ps : List Name)
    (T : Expr) (k : ConstKind) (r : Expr) (hc : Look E c ci) (hci : ci = ⟨ps, T, k⟩)
    (hl : ls.length = ps.length) (h : InstLEq ps ls T r) (ha : Adm W c ls) : J W E Γ (.const c ls) r := by
  unfold InstLEq at h
  subst hci h
  exact fun _ => .const hc hl ha
theorem J.const0 (W : Setting) (E : Env) (Γ : List Expr) (c : Name) (ci : ConstInfo) (T : Expr)
    (hc : Look E c ci) (hci : Ty0 ci T) : J W E Γ (.const c []) T := by
  obtain ⟨k, hk⟩ := hci
  exact J.const W E Γ c [] ci [] T k T hc hk rfl (instL_nil T) (Adm.nil W c)
/-- Changed: the argument's type is a part of the domain (`P`). -/
theorem J.app (W : Setting) (E : Env) (Γ : List Expr) (f a tf A B ta T : Expr) (hf : J W E Γ f tf) (hr : R W E Γ tf (.pi A B))
    (ha : J W E Γ a ta) (hd : P W E Γ ta A) (h : InstEq B a 0 T) : J W E Γ (.app f a) T := by
  unfold InstEq at h
  subst h
  exact fun o => .app (hf o) (hr o) (ha o) (hd o)
theorem J.app1 (W : Setting) (E : Env) (Γ : List Expr) (f a A B ta T : Expr) (hf : J W E Γ f (.pi A B))
    (ha : J W E Γ a ta) (hd : P W E Γ ta A) (h : InstEq B a 0 T) : J W E Γ (.app f a) T := by
  exact J.app W E Γ f a _ A B ta T hf (R.refl W E Γ _) ha hd h
theorem J.app0 (W : Setting) (E : Env) (Γ : List Expr) (f a A B T : Expr) (hf : J W E Γ f (.pi A B))
    (ha : J W E Γ a A) (h : InstEq B a 0 T) : J W E Γ (.app f a) T := by
  exact J.app1 W E Γ f a A B A T hf ha (fun _ => .of .refl) h
/-- Changed: the domain is within `N`. -/
theorem J.lam (W : Setting) (E : Env) (Γ : List Expr) (A b s : Expr) (u : Level) (bt : Expr) (hA : J W E Γ A s)
    (hs : R W E Γ s (.sort u)) (hu : topB W.N u = true) (hb : J W E (A :: Γ) b bt) : J W E Γ (.lam A b) (.pi A bt) := by
  exact fun o => .lam (hA o) (hs o) (topB_sound W.N u hu) (hb o)
theorem J.lam0 (W : Setting) (E : Env) (Γ : List Expr) (A b : Expr) (u : Level) (bt : Expr) (hA : J W E Γ A (.sort u))
    (hu : topB W.N u = true) (hb : J W E (A :: Γ) b bt) : J W E Γ (.lam A b) (.pi A bt) := by
  exact J.lam W E Γ A b _ u bt hA (R.refl W E Γ _) hu hb
/-- Changed: any height `w` that a function type may have. -/
theorem J.pi (W : Setting) (E : Env) (Γ : List Expr) (A B s t : Expr) (u v w : Level) (hA : J W E Γ A s) (hs : R W E Γ s (.sort u))
    (hB : J W E (A :: Γ) B t) (ht : R W E (A :: Γ) t (.sort v)) (hw : piB W.N u v w = true) : J W E Γ (.pi A B) (.sort w) := by
  exact fun o => .pi (hA o) (hs o) (hB o) (ht o) (piB_sound W.N u v w hw)
theorem J.pi0 (W : Setting) (E : Env) (Γ : List Expr) (A B : Expr) (u v w : Level) (hA : J W E Γ A (.sort u))
    (hB : J W E (A :: Γ) B (.sort v)) (hw : piB W.N u v w = true) : J W E Γ (.pi A B) (.sort w) := by
  exact J.pi W E Γ A B _ _ u v w hA (R.refl W E Γ _) hB (R.refl W E (A :: Γ) _) hw
/-- Changed: the value's type is a part of the annotation (`P`). -/
theorem J.letE (W : Setting) (E : Env) (Γ : List Expr) (T v b s : Expr) (u : Level) (tv b' B : Expr) (hT : J W E Γ T s)
    (hs : R W E Γ s (.sort u)) (hv : J W E Γ v tv) (hd : P W E Γ tv T) (hb : InstEq b v 0 b') (hB : J W E Γ b' B) :
    J W E Γ (.letE T v b) B := by
  unfold InstEq at hb
  subst hb
  exact fun o => .letE (hT o) (hs o) (hv o) (hd o) (hB o)

/-! ## Definitional equality -/

theorem Q.refl (W : Setting) (E : Env) (Γ : List Expr) (a : Expr) : Q W E Γ a a := by
  exact fun _ => .refl
theorem Q.symm (W : Setting) (E : Env) (Γ : List Expr) (a b : Expr) (h : Q W E Γ a b) : Q W E Γ b a := by
  exact fun o => .symm (h o)
theorem Q.redL (W : Setting) (E : Env) (Γ : List Expr) (a a' b : Expr) (h : R W E Γ a a') (h' : Q W E Γ a' b) : Q W E Γ a b := by
  exact fun o => .redL (h o) (h' o)
theorem Q.redR (W : Setting) (E : Env) (Γ : List Expr) (a b b' : Expr) (h : R W E Γ b b') (h' : Q W E Γ a b') : Q W E Γ a b := by
  exact fun o => .symm (.redL (h o) (.symm (h' o)))
theorem Q.cL (W : Setting) (E : Env) (Γ : List Expr) (a a' b : Expr) (h : C W E a a') (h' : Q W E Γ a' b) : Q W E Γ a b := by
  exact fun o => .redL (h Γ o) (h' o)
theorem Q.cR (W : Setting) (E : Env) (Γ : List Expr) (a b b' : Expr) (h : C W E b b') (h' : Q W E Γ a b') : Q W E Γ a b := by
  exact fun o => .symm (.redL (h Γ o) (.symm (h' o)))
/-- The right side reduces to the left one. -/
theorem Q.cR0 (W : Setting) (E : Env) (Γ : List Expr) (a b : Expr) (h : C W E b a) : Q W E Γ a b := by
  exact fun o => .symm (.redL (h Γ o) .refl)
theorem Q.cL0 (W : Setting) (E : Env) (Γ : List Expr) (a b : Expr) (h : C W E a b) : Q W E Γ a b := by
  exact fun o => .redL (h Γ o) .refl
theorem Q.app (W : Setting) (E : Env) (Γ : List Expr) (f a g b : Expr) (hf : Q W E Γ f g) (ha : Q W E Γ a b) :
    Q W E Γ (.app f a) (.app g b) := by
  exact fun o => .app (hf o) (ha o)
theorem Q.appA (W : Setting) (E : Env) (Γ : List Expr) (f a b : Expr) (ha : Q W E Γ a b) : Q W E Γ (.app f a) (.app f b) := by
  exact fun o => .app .refl (ha o)
theorem Q.appF (W : Setting) (E : Env) (Γ : List Expr) (f g a : Expr) (hf : Q W E Γ f g) : Q W E Γ (.app f a) (.app g a) := by
  exact fun o => .app (hf o) .refl
theorem Q.sort (W : Setting) (E : Env) (Γ : List Expr) (u v : Level) (h : ProvedCore.Level.eq u v = true) :
    Q W E Γ (.sort u) (.sort v) := by
  exact fun _ => .sort (ProvedCore.LevelFacts.oracle_eq h)
theorem Q.const (W : Setting) (E : Env) (Γ : List Expr) (c : Name) (us vs : List Level)
    (h : ProvedCore.Level.eqList us vs = true) : Q W E Γ (.const c us) (.const c vs) := by
  exact fun _ => .const (ProvedCore.LevelFacts.eqList_oracle h)
theorem Q.pi (W : Setting) (E : Env) (Γ : List Expr) (A B A' B' : Expr) (hA : Q W E Γ A A') (hB : Q W E (A' :: Γ) B B') :
    Q W E Γ (.pi A B) (.pi A' B') := by
  exact fun o => .pi (hA o) (hB o)
theorem Q.lam (W : Setting) (E : Env) (Γ : List Expr) (a b : Expr) (h : LOk W E Γ a b) : Q W E Γ a b := by
  intro o
  exact (h o).elim (fun hl => .lams hl) (fun hr => hr.1)
theorem LOk.refl (W : Setting) (E : Env) (Γ : List Expr) (a : Expr) : LOk W E Γ a a := by
  exact fun _ => .inl .refl
theorem LOk.outer (W : Setting) (E : Env) (Γ : List Expr) (A b A' b' : Expr) (hA : Q W E Γ A A') (hb : LOk W E (A' :: Γ) b b') :
    LOk W E Γ (.lam A b) (.lam A' b') := by
  intro o
  rcases hb o with hl | ⟨hd, _, _, h₁, h₂, ht⟩
  · exact .inl (.outer (hA o) hl)
  · exact .inl (.inner (hA o) hd h₁ h₂ ht)
/-- Changed: the bodies' types are compared by `P`. -/
theorem LOk.typed (W : Setting) (E : Env) (Γ : List Expr) (a b t t' : Expr) (h : Q W E Γ a b) (ha : J W E Γ a t) (hb : J W E Γ b t')
    (ht : P W E Γ t t') : LOk W E Γ a b := by
  exact fun o => .inr ⟨h o, t, t', ha o, hb o, ht o⟩
theorem Q.irrel (W : Setting) (E : Env) (Γ : List Expr) (a ta sa : Expr) (u : Level) (b tb sb : Expr) (v : Level)
    (h1 : J W E Γ a ta) (h2 : J W E Γ ta sa) (h3 : R W E Γ sa (.sort u)) (h4 : ProvedCore.Level.eq u .zero = true)
    (h5 : J W E Γ b tb) (h6 : J W E Γ tb sb) (h7 : R W E Γ sb (.sort v)) (h8 : ProvedCore.Level.eq v .zero = true) :
    Q W E Γ a b := by
  intro o
  exact .proofIrrel (h1 o) (h2 o) (h3 o) (ProvedCore.LevelFacts.oracle_eq h4)
    (h5 o) (h6 o) (h7 o) (ProvedCore.LevelFacts.oracle_eq h8)
/-- η, the body's type a part of the `∀`'s body. In kernel-acceptance this one is in `RulesNum.lean`. -/
theorem Q.eta (W : Setting) (E : Env) (Γ : List Expr) (A b f tb A' B f' t : Expr) (h1 : J W E Γ f tb) (h2 : R W E Γ tb (.pi A' B))
    (h3 : Q W E Γ A' A) (hf : LiftEq 1 f 0 f') (h4 : Q W E (A :: Γ) b (.app f' (.bvar 0))) (h5 : J W E (A :: Γ) b t)
    (h6 : P W E (A :: Γ) t B) : Q W E Γ (.lam A b) f := by
  unfold LiftEq at hf
  subst hf
  exact fun o => .eta (h1 o) (h2 o) (h3 o) (h4 o) (h5 o) (h6 o)
/-- η, the other way round. New. -/
theorem Q.etaR (W : Setting) (E : Env) (Γ : List Expr) (A b f tb A' B f' t : Expr) (h1 : J W E Γ f tb) (h2 : R W E Γ tb (.pi A' B))
    (h3 : Q W E Γ A' A) (hf : LiftEq 1 f 0 f') (h4 : Q W E (A :: Γ) b (.app f' (.bvar 0))) (h5 : J W E (A :: Γ) b t)
    (h6 : P W E (A :: Γ) B t) : Q W E Γ (.lam A b) f := by
  unfold LiftEq at hf
  subst hf
  exact fun o => .eta' (h1 o) (h2 o) (h3 o) (h4 o) (h5 o) (h6 o)
/-- A λ over a proposition: the bodies' types are not compared. New. -/
theorem Q.lamProp (W : Setting) (E : Env) (Γ : List Expr) (A b A' b' s : Expr) (u : Level) (hA : Q W E Γ A A') (hb : Q W E (A' :: Γ) b b')
    (h : J W E Γ A' s) (hs : R W E Γ s (.sort u)) (hu : ProvedCore.Level.eq u .zero = true) : Q W E Γ (.lam A b) (.lam A' b') := by
  exact fun o => .lamProp (hA o) (hb o) (h o) (hs o) (ProvedCore.LevelFacts.oracle_eq hu)

/-! ## Inclusion of types. New. -/

theorem P.refl (W : Setting) (E : Env) (Γ : List Expr) (a : Expr) : P W E Γ a a := by
  exact fun _ => .of .refl
theorem P.of (W : Setting) (E : Env) (Γ : List Expr) (a b : Expr) (h : Q W E Γ a b) : P W E Γ a b := by
  exact fun o => .of (h o)
theorem P.sort (W : Setting) (E : Env) (Γ : List Expr) (u v : Level) (h : leB u v = true) : P W E Γ (.sort u) (.sort v) := by
  exact fun _ => .sort (leB_sound u v h)
theorem P.pi (W : Setting) (E : Env) (Γ : List Expr) (A B A' B' : Expr) (hA : Q W E Γ A A') (hB : P W E (A' :: Γ) B B') :
    P W E Γ (.pi A B) (.pi A' B') := by
  exact fun o => .pi (hA o) (hB o)
theorem P.redL (W : Setting) (E : Env) (Γ : List Expr) (a a' b : Expr) (h : R W E Γ a a') (h' : P W E Γ a' b) : P W E Γ a b := by
  exact fun o => .redL (h o) (h' o)
theorem P.redR (W : Setting) (E : Env) (Γ : List Expr) (a b b' : Expr) (h : R W E Γ b b') (h' : P W E Γ a b') : P W E Γ a b := by
  exact fun o => .redR (h o) (h' o)
theorem P.cL (W : Setting) (E : Env) (Γ : List Expr) (a a' b : Expr) (h : C W E a a') (h' : P W E Γ a' b) : P W E Γ a b := by
  exact fun o => .redL (h Γ o) (h' o)
theorem P.cR (W : Setting) (E : Env) (Γ : List Expr) (a b b' : Expr) (h : C W E b b') (h' : P W E Γ a b') : P W E Γ a b := by
  exact fun o => .redR (h Γ o) (h' o)

/-! ## Declarations -/

/-- A definition: no level parameters, and the value's type is a part of the declared type. -/
theorem defOk (W : Setting) (E : Env) (c : Name) (T v s : Expr) (u : Level) (Tv : Expr) (hf : Fresh E c)
    (hT : J W E [] T s) (hs : R W E [] s (.sort u)) (hv : J W E [] v Tv) (hd : P W E [] Tv T) (hpT : LP [] T)
    (hpv : LP [] v) : ∀ o : LevelOracle, @FiniteTower.DefOk o W.N W.adm E c ⟨[], T, .defn v⟩ := by
  exact fun o => ⟨hf, rfl, ⟨s, u, hT o, hs o⟩, ⟨v, Tv, rfl, hv o, hd o, hpv⟩, hpT⟩
theorem thmOk (W : Setting) (E : Env) (c : Name) (T v s : Expr) (u : Level) (Tv : Expr) (hf : Fresh E c)
    (hT : J W E [] T s) (hs : R W E [] s (.sort u)) (hv : J W E [] v Tv) (hd : P W E [] Tv T) (hpT : LP [] T)
    (hpv : LP [] v) (hu : ProvedCore.Level.eq u .zero = true) :
    ∀ o : LevelOracle, @FiniteTower.ThmOk o W.N W.adm E c ⟨[], T, .assumed⟩ v := by
  intro o
  exact ⟨rfl, defOk W E c T v s u Tv hf hT hs hv hd hpT hpv o,
    ⟨s, u, hT o, hs o, ProvedCore.LevelFacts.oracle_eq hu⟩⟩

/-! ## β, and the type of an application, several arguments at once -/

/-- `e` head-reduces to `b` with `σ` put in: `e` is a λ with as many binders, applied to them. -/
def BN (W : Setting) (E : Env) (e : Expr) (σ : List Expr) (b : Expr) : Prop := C W E e (subR σ 0 b)
theorem BN.nil (W : Setting) (E : Env) (e : Expr) : BN W E e [] e := by
  exact C.refl W E e
theorem BN.cons (W : Setting) (E : Env) (e : Expr) (σ : List Expr) (A b a : Expr) (h : BN W E e σ (.lam A b)) : BN W E (.app e a) (a :: σ) b := by
  unfold BN at *
  rw [subR_lam] at h
  exact C.beta W E e (subR σ 0 A) (subR σ 1 b) a _ h rfl
theorem BN.done (W : Setting) (E : Env) (e : Expr) (σ : List Expr) (b r : Expr) (h : BN W E e σ b) (hs : SubEq σ 0 b r) : C W E e r := by
  unfold SubEq at hs
  subst hs
  exact h
/-- `f` has the type `T` with `σ` put in. -/
def Sp (W : Setting) (E : Env) (Γ : List Expr) (f T : Expr) (σ : List Expr) : Prop := J W E Γ f (subR σ 0 T)
theorem Sp.start (W : Setting) (E : Env) (Γ : List Expr) (f T : Expr) (h : J W E Γ f T) : Sp W E Γ f T [] := by
  exact h
/-- Changed: the argument's type is a part of the domain (`P`). -/
theorem Sp.app (W : Setting) (E : Env) (Γ : List Expr) (f A B : Expr) (σ : List Expr) (a A' ta : Expr) (h : Sp W E Γ f (.pi A B) σ) (hA : SubEq σ 0 A A')
    (ha : J W E Γ a ta) (hd : P W E Γ ta A') : Sp W E Γ (.app f a) B (a :: σ) := by
  unfold SubEq at hA
  subst hA
  unfold Sp at *
  rw [subR_pi] at h
  exact J.app1 W E Γ f a _ (subR σ 1 B) ta _ h ha hd rfl
theorem Sp.app0 (W : Setting) (E : Env) (Γ : List Expr) (f A B : Expr) (σ : List Expr) (a A' : Expr) (h : Sp W E Γ f (.pi A B) σ) (hA : SubEq σ 0 A A') (ha : J W E Γ a A') :
    Sp W E Γ (.app f a) B (a :: σ) := by
  exact Sp.app W E Γ f A B σ a A' A' h hA ha (P.refl W E Γ A')
theorem Sp.done (W : Setting) (E : Env) (Γ : List Expr) (f T : Expr) (σ : List Expr) (T' : Expr) (h : Sp W E Γ f T σ) (hs : SubEq σ 0 T T') : J W E Γ f T' := by
  unfold SubEq at hs
  subst hs
  exact h
/-- Where the type is no Π as it stands: reduced, and begun anew. Changed as `Sp.app`. -/
theorem Sp.red (W : Setting) (E : Env) (Γ : List Expr) (f T A B a ta : Expr) (h : J W E Γ f T) (hr : R W E Γ T (.pi A B)) (ha : J W E Γ a ta)
    (hd : P W E Γ ta A) : Sp W E Γ (.app f a) B [a] := by
  exact J.app W E Γ f a T A B ta _ h hr ha hd rfl

/-! ## A derivation kept for later records -/

/-- Transport the six mutually defined judgments together. Each recursor uses the same
constructor proofs, with stored constants looked up through the extension. -/
theorem rules_grow [LevelOracle] {E E' : Env} (W : Setting) (g : Ext E E') :
    (∀ {Γ a b}, FiniteTower.Red W.N W.adm E Γ a b → FiniteTower.Red W.N W.adm E' Γ a b) ∧
    (∀ {Γ a b}, FiniteTower.DefEq W.N W.adm E Γ a b → FiniteTower.DefEq W.N W.adm E' Γ a b) ∧
    (∀ {Γ a b}, FiniteTower.Infer W.N W.adm E Γ a b → FiniteTower.Infer W.N W.adm E' Γ a b) ∧
    (∀ {Γ a b}, FiniteTower.SubTy W.N W.adm E Γ a b → FiniteTower.SubTy W.N W.adm E' Γ a b) := by
  let r := fun Γ a b (_ : FiniteTower.Red W.N W.adm E Γ a b) => FiniteTower.Red W.N W.adm E' Γ a b
  let q := fun Γ a b (_ : FiniteTower.DefEq W.N W.adm E Γ a b) => FiniteTower.DefEq W.N W.adm E' Γ a b
  let l := fun Γ a b (_ : FiniteTower.DefEqLams W.N W.adm E Γ a b) => FiniteTower.DefEqLams W.N W.adm E' Γ a b
  let i := fun Γ T a b (_ : FiniteTower.DefEqIn W.N W.adm E Γ T a b) => FiniteTower.DefEqIn W.N W.adm E' Γ T a b
  let j := fun Γ a b (_ : FiniteTower.Infer W.N W.adm E Γ a b) => FiniteTower.Infer W.N W.adm E' Γ a b
  let p := fun Γ a b (_ : FiniteTower.SubTy W.N W.adm E Γ a b) => FiniteTower.SubTy W.N W.adm E' Γ a b
  refine ⟨
    @FiniteTower.Red.rec _ W.N W.adm E r q l i j p
      ?rRefl ?rTrans ?rAppFn ?rBeta ?rZeta ?rDelta ?rIota ?rIotaProp ?rIotaSlot ?rIotaStrict ?rIotaK
      ?qRefl ?qSymm ?qRedL ?qSort ?qConst ?qPi ?qLam ?qLamProp ?qLamConst ?qEtaProp ?qAppIn ?qApp ?qEta ?qEta' ?qProofIrrel ?qLams
      ?lRefl ?lInner ?lOuter
      ?iOf ?iSymm ?iLam ?iEta
      ?jBvar ?jSort ?jConst ?jPi ?jLam ?jApp ?jLetE
      ?pOf ?pSort ?pRedL ?pRedR ?pPi,
    @FiniteTower.DefEq.rec _ W.N W.adm E r q l i j p
      ?rRefl ?rTrans ?rAppFn ?rBeta ?rZeta ?rDelta ?rIota ?rIotaProp ?rIotaSlot ?rIotaStrict ?rIotaK
      ?qRefl ?qSymm ?qRedL ?qSort ?qConst ?qPi ?qLam ?qLamProp ?qLamConst ?qEtaProp ?qAppIn ?qApp ?qEta ?qEta' ?qProofIrrel ?qLams
      ?lRefl ?lInner ?lOuter
      ?iOf ?iSymm ?iLam ?iEta
      ?jBvar ?jSort ?jConst ?jPi ?jLam ?jApp ?jLetE
      ?pOf ?pSort ?pRedL ?pRedR ?pPi,
    @FiniteTower.Infer.rec _ W.N W.adm E r q l i j p
      ?rRefl ?rTrans ?rAppFn ?rBeta ?rZeta ?rDelta ?rIota ?rIotaProp ?rIotaSlot ?rIotaStrict ?rIotaK
      ?qRefl ?qSymm ?qRedL ?qSort ?qConst ?qPi ?qLam ?qLamProp ?qLamConst ?qEtaProp ?qAppIn ?qApp ?qEta ?qEta' ?qProofIrrel ?qLams
      ?lRefl ?lInner ?lOuter
      ?iOf ?iSymm ?iLam ?iEta
      ?jBvar ?jSort ?jConst ?jPi ?jLam ?jApp ?jLetE
      ?pOf ?pSort ?pRedL ?pRedR ?pPi,
    @FiniteTower.SubTy.rec _ W.N W.adm E r q l i j p
      ?rRefl ?rTrans ?rAppFn ?rBeta ?rZeta ?rDelta ?rIota ?rIotaProp ?rIotaSlot ?rIotaStrict ?rIotaK
      ?qRefl ?qSymm ?qRedL ?qSort ?qConst ?qPi ?qLam ?qLamProp ?qLamConst ?qEtaProp ?qAppIn ?qApp ?qEta ?qEta' ?qProofIrrel ?qLams
      ?lRefl ?lInner ?lOuter
      ?iOf ?iSymm ?iLam ?iEta
      ?jBvar ?jSort ?jConst ?jPi ?jLam ?jApp ?jLetE
      ?pOf ?pSort ?pRedL ?pRedR ?pPi⟩
  all_goals intros
  · exact .refl
  · apply FiniteTower.Red.trans <;> assumption
  · apply FiniteTower.Red.appFn <;> assumption
  · exact .beta
  · exact .zeta
  · apply FiniteTower.Red.delta <;> first | assumption | exact g _ _ (by assumption)
  · apply FiniteTower.Red.iota <;> first | assumption | exact g _ _ (by assumption)
  · apply FiniteTower.Red.iotaProp <;> first | assumption | exact g _ _ (by assumption)
  · apply FiniteTower.Red.iotaSlot <;> first | assumption | exact g _ _ (by assumption)
  · apply FiniteTower.Red.iotaStrict <;> first | assumption | exact g _ _ (by assumption)
  · apply FiniteTower.Red.iotaK <;> first | assumption | exact g _ _ (by assumption)
  · exact .refl
  · apply FiniteTower.DefEq.symm <;> assumption
  · apply FiniteTower.DefEq.redL <;> assumption
  · apply FiniteTower.DefEq.sort <;> assumption
  · apply FiniteTower.DefEq.const <;> assumption
  · apply FiniteTower.DefEq.pi <;> assumption
  · apply FiniteTower.DefEq.lam <;> assumption
  · apply FiniteTower.DefEq.lamProp <;> assumption
  · apply FiniteTower.DefEq.lamConst <;> assumption
  · apply FiniteTower.DefEq.etaProp <;> assumption
  · apply FiniteTower.DefEq.appIn <;> assumption
  · apply FiniteTower.DefEq.app <;> assumption
  · apply FiniteTower.DefEq.eta <;> assumption
  · apply FiniteTower.DefEq.eta' <;> assumption
  · apply FiniteTower.DefEq.proofIrrel <;> assumption
  · apply FiniteTower.DefEq.lams <;> assumption
  · exact .refl
  · apply FiniteTower.DefEqLams.inner <;> assumption
  · apply FiniteTower.DefEqLams.outer <;> assumption
  · apply FiniteTower.DefEqIn.of <;> assumption
  · apply FiniteTower.DefEqIn.symm <;> assumption
  · apply FiniteTower.DefEqIn.lam <;> assumption
  · apply FiniteTower.DefEqIn.eta <;> assumption
  · apply FiniteTower.Infer.bvar <;> assumption
  · apply FiniteTower.Infer.sort <;> assumption
  · apply FiniteTower.Infer.const <;> first | assumption | exact g _ _ (by assumption)
  · apply FiniteTower.Infer.pi <;> assumption
  · apply FiniteTower.Infer.lam <;> assumption
  · apply FiniteTower.Infer.app <;> assumption
  · apply FiniteTower.Infer.letE <;> assumption
  · apply FiniteTower.SubTy.of <;> assumption
  · apply FiniteTower.SubTy.sort <;> assumption
  · apply FiniteTower.SubTy.redL <;> assumption
  · apply FiniteTower.SubTy.redR <;> assumption
  · apply FiniteTower.SubTy.pi <;> assumption

section
variable [LevelOracle] {env env' : Env}
/-- Reduction survives a growing environment. -/
theorem Grown.red (W : Setting) (g : Ext env env') {Γ : List Expr} {a b : Expr} (h : FiniteTower.Red W.N W.adm env Γ a b) :
    FiniteTower.Red W.N W.adm env' Γ a b := by
  exact (rules_grow W g).1 h
/-- Definitional equality survives a growing environment. -/
theorem Grown.defEq (W : Setting) (g : Ext env env') {Γ : List Expr} {a b : Expr} (h : FiniteTower.DefEq W.N W.adm env Γ a b) :
    FiniteTower.DefEq W.N W.adm env' Γ a b := by
  exact (rules_grow W g).2.1 h
/-- Inclusion survives a growing environment. -/
theorem Grown.subTy (W : Setting) (g : Ext env env') {Γ : List Expr} {a b : Expr} (h : FiniteTower.SubTy W.N W.adm env Γ a b) :
    FiniteTower.SubTy W.N W.adm env' Γ a b := by
  exact (rules_grow W g).2.2.2 h
/-- Inference survives a growing environment. -/
theorem Grown.infer (W : Setting) (g : Ext env env') {Γ : List Expr} {a b : Expr} (h : FiniteTower.Infer W.N W.adm env Γ a b) :
    FiniteTower.Infer W.N W.adm env' Γ a b := by
  exact (rules_grow W g).2.2.1 h
end

/-- `Q` in every context: for closed terms. -/
def QA (W : Setting) (E : Env) (a b : Expr) : Prop := ∀ Γ, Q W E Γ a b
/-- `P` in every context: for closed terms. -/
def PA (W : Setting) (E : Env) (a b : Expr) : Prop := ∀ Γ, P W E Γ a b
/-- `J` in every context: for a closed term. -/
def JA (W : Setting) (E : Env) (e T : Expr) : Prop := ∀ Γ, J W E Γ e T
theorem C.ext (W : Setting) (E E' : Env) (a b : Expr) (g : Ext E E') (h : C W E a b) : C W E' a b := by
  exact fun Γ o => Grown.red W g (h Γ o)
theorem QA.ext (W : Setting) (E E' : Env) (a b : Expr) (g : Ext E E') (h : QA W E a b) : QA W E' a b := by
  exact fun Γ o => Grown.defEq W g (h Γ o)
theorem JA.ext (W : Setting) (E E' : Env) (e T : Expr) (g : Ext E E') (h : JA W E e T) : JA W E' e T := by
  exact fun Γ o => Grown.infer W g (h Γ o)
theorem QA.at (W : Setting) (E : Env) (Γ : List Expr) (a b : Expr) (h : QA W E a b) : Q W E Γ a b := by
  exact h Γ
theorem JA.at (W : Setting) (E : Env) (Γ : List Expr) (e T : Expr) (h : JA W E e T) : J W E Γ e T := by
  exact h Γ
theorem PA.ext (W : Setting) (E E' : Env) (a b : Expr) (g : Ext E E') (h : PA W E a b) : PA W E' a b := by
  exact fun Γ o => Grown.subTy W g (h Γ o)
theorem PA.at (W : Setting) (E : Env) (Γ : List Expr) (a b : Expr) (h : PA W E a b) : P W E Γ a b := by
  exact h Γ

end FiniteTowerAcceptance

