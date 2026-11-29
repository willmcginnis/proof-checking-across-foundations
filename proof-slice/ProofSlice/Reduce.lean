/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the proof slice, proof-slice 0.1.0 (2026-11-29).
-/
import Fragment.Rules

/-!
# Head reduction and a first definitional-equality test

Everything here is executable and works on the fragment's own terms
(`Fragment.Expr`, con-leche `whitepaper/Fragment/Syntax.lean`), using the
fragment's own `inst`, `liftN` and `instL`, so nothing needs a lemma
relating a copy of them to the originals.

* `step`: one head step, β, ζ or δ, under `Red.appFn`. `whnf`: steps
  until none applies or the fuel ends. Each comes with "the result is
  reachable by `Red`".
* `defEqS`: equal as terms, or the two head normal forms are equal as
  terms, or are two sorts at levels a sound test calls equal. It is
  sound for `DefEq` and far from complete (no congruence; see
  `Mutual.lean` for congruence).

**No level oracle is consulted by any function.** Level comparisons use
`isZero` and syntactic equality, which are *sound* for `Level.eval`; the
fragment's `LevelOracle` is complete by its class, so every rule premise
`LevelOracle.eq u v = true` follows for *every* oracle. That is why the
judgements below hold under `∀ o : LevelOracle`.
-/

namespace ProofSlice

open Fragment

/-! ## Levels: a sound zero test -/

/-- `u` is `0` at every valuation, by its shape (sound, not complete:
`max 0 (imax 1 0)` passes, `imax u u` with `u` a parameter does not). -/
def isZero : Level → Bool
  | .zero => true
  | .succ _ => false
  | .max a b => isZero a && isZero b
  | .imax _ b => isZero b
  | .param _ => false

theorem eval_of_isZero : ∀ {u : Level}, isZero u = true → ∀ φ : Name → Nat, Level.eval φ u = 0
  | .zero, _, _ => rfl
  | .succ _, h, _ => by simp [isZero] at h
  | .max _ _, h, φ => by
    simp only [isZero, Bool.and_eq_true] at h
    simp [Level.eval_max, eval_of_isZero h.1 φ, eval_of_isZero h.2 φ]
  | .imax _ _, h, φ => by
    simp only [isZero] at h
    simp [Level.eval_imax, Level.imaxNat, eval_of_isZero h φ]
  | .param _, h, _ => by simp [isZero] at h

/-- A sound level equality: syntactically equal, or both `0` everywhere. -/
def levelEqS (u v : Level) : Bool := decide (u = v) || (isZero u && isZero v)

/-- What a sound level test gives any oracle: its `eq` says yes. -/
theorem oracle_eq_of_levelEqS [LevelOracle] {u v : Level} (h : levelEqS u v = true) :
    LevelOracle.eq u v = true := by
  apply (LevelOracle.eq_iff u v).2
  intro φ
  simp only [levelEqS, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
  rcases h with h | ⟨hu, hv⟩
  · rw [h]
  · rw [eval_of_isZero hu φ, eval_of_isZero hv φ]

theorem oracle_eq_zero_of_isZero [LevelOracle] {u : Level} (h : isZero u = true) :
    LevelOracle.eq u .zero = true :=
  oracle_eq_of_levelEqS (by simp [levelEqS, h, isZero])

/-! ## One head step -/

/-- δ at a constant: its value at the use's levels (`Red.delta`). -/
def delta? (env : Env) (c : Name) (ls : List Level) : Option Expr :=
  match env.find? c with
  | some ci =>
    match ci.value? with
    | some v => if ls.length = ci.lparams.length then some (v.instL ci.lparams ls) else none
    | none => none
  | none => none

/-- One head step: β, ζ or δ, inside the head of an application. -/
def step (env : Env) : Expr → Option Expr
  | .app f a =>
    match f with
    | .lam _ b => some (b.inst a)
    | _ => (step env f).map (fun f' => .app f' a)
  | .letE _ v b => some (b.inst v)
  | .const c ls => delta? env c ls
  | .bvar _ => none
  | .sort _ => none
  | .lam _ _ => none
  | .pi _ _ => none

theorem red_of_delta? [LevelOracle] {env : Env} {Γ : List Expr} {c : Name} {ls : List Level}
    {e' : Expr} (h : delta? env c ls = some e') : Red env Γ (.const c ls) e' := by
  unfold delta? at h
  split at h
  · rename_i _ hci
    split at h
    · rename_i _ hv
      split at h
      · rename_i hl
        cases h
        exact .delta hci hv hl
      · cases h
    · cases h
  · cases h

theorem red_of_step [LevelOracle] (env : Env) (Γ : List Expr) :
    ∀ {e e' : Expr}, step env e = some e' → Red env Γ e e'
  | .app f a, e', h => by
    simp only [step] at h
    split at h
    · cases h
      exact .beta
    · cases hs : step env f with
      | none => rw [hs] at h; simp at h
      | some f' =>
        rw [hs] at h
        simp at h
        subst h
        exact .appFn (red_of_step env Γ hs)
  | .letE _ v b, e', h => by
    simp only [step] at h
    cases h
    exact .zeta
  | .const c ls, e', h => by
    simp only [step] at h
    exact red_of_delta? h
  | .bvar _, _, h => by simp [step] at h
  | .sort _, _, h => by simp [step] at h
  | .lam _ _, _, h => by simp [step] at h
  | .pi _ _, _, h => by simp [step] at h

/-! ## Head normal form -/

/-- Head steps until none applies, at most `n` of them. -/
def whnf (env : Env) : Nat → Expr → Expr
  | 0, e => e
  | n + 1, e =>
    match step env e with
    | some e' => whnf env n e'
    | none => e

theorem red_whnf [LevelOracle] (env : Env) (Γ : List Expr) :
    ∀ (n : Nat) (e : Expr), Red env Γ e (whnf env n e)
  | 0, e => by simp only [whnf]; exact .refl
  | n + 1, e => by
    simp only [whnf]
    split
    · rename_i e' h
      exact .trans (red_of_step env Γ h) (red_whnf env Γ n e')
    · exact .refl

theorem red_of_whnf_eq [LevelOracle] {env : Env} {Γ : List Expr} {n : Nat} {e r : Expr}
    (h : whnf env n e = r) : Red env Γ e r := by
  subst h
  exact red_whnf env Γ n e

/-! ## Definitional equality, first form -/

/-- Two head normal forms compared at the head only: two sorts by the
sound level test, anything else syntactically. -/
def headEq (a b : Expr) : Bool :=
  match a, b with
  | .sort u, .sort v => levelEqS u v
  | _, _ => decide (a = b)

theorem defEq_of_headEq [LevelOracle] {env : Env} {Γ : List Expr} {a b : Expr}
    (h : headEq a b = true) : DefEq env Γ a b := by
  unfold headEq at h
  split at h
  · exact .sort (oracle_eq_of_levelEqS h)
  · simp only [decide_eq_true_eq] at h
    subst h
    exact .refl

/-- Two terms reduced to head normal form, then compared at the head.
There is no transitivity rule in the fragment: the derivation is
"reduce the left side, then compare" (`DefEq.redL`), twice through
`DefEq.symm`. -/
theorem defEq_of_whnf [LevelOracle] {env : Env} {Γ : List Expr} {n : Nat} {a b a' b' : Expr}
    (ha : whnf env n a = a') (hb : whnf env n b = b') (h : DefEq env Γ a' b') :
    DefEq env Γ a b :=
  .redL (red_of_whnf_eq ha) (.symm (.redL (red_of_whnf_eq hb) (.symm h)))

/-- Definitional equality, first form: equal as terms, or equal at the
head after head reduction. -/
def defEqS (env : Env) (n : Nat) (a b : Expr) : Bool :=
  decide (a = b) || headEq (whnf env n a) (whnf env n b)

theorem defEq_of_defEqS [LevelOracle] {env : Env} {Γ : List Expr} {n : Nat} {a b : Expr}
    (h : defEqS env n a b = true) : DefEq env Γ a b := by
  simp only [defEqS, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · subst h
    exact .refl
  · exact defEq_of_whnf rfl rfl (defEq_of_headEq h)

/-! ## The judgements under every oracle

The proof-carrying functions return these: a derivation that holds at
every `LevelOracle`, so the function needs no oracle to run. -/

/-- `Infer env Γ e T` at every level oracle. -/
abbrev Der (env : Env) (Γ : List Expr) (e T : Expr) : Prop :=
  ∀ o : LevelOracle, @Infer o env Γ e T

/-- `DefEq env Γ a b` at every level oracle. -/
abbrev DerEq (env : Env) (Γ : List Expr) (a b : Expr) : Prop :=
  ∀ o : LevelOracle, @DefEq o env Γ a b

end ProofSlice
