/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the proof slice, proof-slice 0.1.0 (2026-11-29).
-/
import ProofSlice.Reduce

/-!
# Both styles again, in the real core's monad

The small checker's core (`checker/Checker/Core.lean`) runs in
`CM := ExceptT Fail (StateM Nat)`: a failure with a reason, and a work
budget spent by `tick`. `SM` here has the same shape (`String` for the
reason). The two functions are `inferA`/`inferB` rewritten in `do`
notation with a `tick` per call and a reason for every failure.

* Style (b) (`inferMB`) needs nothing about the monad: the derivations
  ride inside the values, and `do` passes them along.
* Style (a) (`inferMA`) needs a small program logic over the monad:
  `Ok x P` says every successful run of `x` returns a value with `P`,
  with one lemma each for `pure`, `throw`, `bind` and "anything is
  `Ok` for `True`" (which covers `tick` without unfolding it).
-/

namespace ProofSlice

open Fragment

/-- The core's monad shape: `ExceptT Fail (StateM Nat)`. -/
abbrev SM := ExceptT String (StateM Nat)

/-- Spend one unit of the work budget. -/
def tick : SM Unit := do
  let n ← get
  if n == 0 then throw "the work budget ran out"
  set (n - 1)

/-- Run with a budget: the result, or `none` on any failure. -/
def SM.result {α : Type} (x : SM α) (budget : Nat) : Option α :=
  match Id.run (x.run.run budget) with
  | (.ok a, _) => some a
  | (.error _, _) => none

/-! ## Style (a) in the monad -/

/-- Style (a): `inferA` in the core's monad. -/
def inferMA (env : Env) : Nat → List Expr → Expr → SM Expr
  | 0, _, _ => throw "depth"
  | _ + 1, Γ, .bvar i => do
    tick
    match Γ[i]? with
    | some A => pure (A.liftN (i + 1))
    | none => throw "a bound variable with no binder"
  | _ + 1, _, .sort u => do
    tick
    pure (.sort (.succ u))
  | _ + 1, _, .const c ls => do
    tick
    match env.find? c with
    | some ci =>
      if ls.length = ci.lparams.length then pure (ci.type.instL ci.lparams ls)
      else throw "wrong number of levels"
    | none => throw "unknown constant"
  | n + 1, Γ, .app f a => do
    tick
    let tf ← inferMA env n Γ f
    match whnf env n tf with
    | .pi A B =>
      let ta ← inferMA env n Γ a
      if defEqS env n ta A then pure (B.inst a) else throw "argument type is not the domain"
    | _ => throw "not a function"
  | n + 1, Γ, .lam A b => do
    tick
    let s ← inferMA env n Γ A
    match whnf env n s with
    | .sort _ =>
      let bt ← inferMA env n (A :: Γ) b
      pure (.pi A bt)
    | _ => throw "domain is not a type"
  | n + 1, Γ, .pi A B => do
    tick
    let s ← inferMA env n Γ A
    match whnf env n s with
    | .sort u =>
      let t ← inferMA env n (A :: Γ) B
      match whnf env n t with
      | .sort v => pure (.sort (.imax u v))
      | _ => throw "codomain is not a type"
    | _ => throw "domain is not a type"
  | n + 1, Γ, .letE T v b => do
    tick
    let s ← inferMA env n Γ T
    match whnf env n s with
    | .sort _ =>
      let tv ← inferMA env n Γ v
      if defEqS env n tv T then inferMA env n Γ (b.inst v) else throw "let value has the wrong type"
    | _ => throw "let annotation is not a type"

/-- `Ok x P`: every run of `x` that succeeds, from any budget, returns a
value with `P`. -/
def Ok {α : Type} (x : SM α) (P : α → Prop) : Prop :=
  ∀ s a s', Id.run (x.run.run s) = (Except.ok a, s') → P a

theorem Ok.trivial {α : Type} (x : SM α) : Ok x (fun _ => True) := fun _ _ _ _ => True.intro

theorem Ok.pure {α : Type} {a : α} {P : α → Prop} (h : P a) : Ok (Pure.pure a : SM α) P := by
  intro s b s' hr
  change (Except.ok a, s) = (Except.ok b, s') at hr
  cases hr
  exact h

theorem Ok.throw {α : Type} {msg : String} {P : α → Prop} : Ok (throw msg : SM α) P := by
  intro s b s' hr
  change (Except.error msg, s) = (Except.ok b, s') at hr
  cases hr

theorem Ok.bind {α β : Type} {x : SM α} {f : α → SM β} {P : α → Prop} {Q : β → Prop}
    (hx : Ok x P) (hf : ∀ a, P a → Ok (f a) Q) : Ok (x >>= f) Q := by
  intro s b s' hr
  have hx' := hx s
  rw [ExceptT.run_bind, StateT.run_bind] at hr
  revert hx'
  revert hr
  generalize x.run.run s = p
  obtain ⟨r, s₁⟩ := p
  cases r with
  | error e =>
    intro hr _
    change (Except.error e, s₁) = (Except.ok b, s') at hr
    cases hr
  | ok a =>
    intro hr hx'
    change Id.run ((f a).run.run s₁) = (Except.ok b, s') at hr
    exact hf a (hx' a s₁ rfl) s₁ b s' hr

section Proofs

variable [LevelOracle] {env : Env}

/-- The induction hypothesis of style (a) in the monad. -/
abbrev OkAt (env : Env) (n : Nat) : Prop := ∀ Γ e, Ok (inferMA env n Γ e) (Infer env Γ e)

theorem okA_bvar {n : Nat} {Γ : List Expr} {i : Nat} :
    Ok (inferMA env (n + 1) Γ (.bvar i)) (Infer env Γ (.bvar i)) := by
  simp only [inferMA]
  refine Ok.bind (Ok.trivial _) (fun _ _ => ?_)
  split
  · rename_i _ hA
    exact Ok.pure (.bvar hA)
  · exact Ok.throw

theorem okA_sort {n : Nat} {Γ : List Expr} {u : Level} :
    Ok (inferMA env (n + 1) Γ (.sort u)) (Infer env Γ (.sort u)) := by
  simp only [inferMA]
  exact Ok.bind (Ok.trivial _) (fun _ _ => Ok.pure .sort)

theorem okA_const {n : Nat} {Γ : List Expr} {c : Name} {ls : List Level} :
    Ok (inferMA env (n + 1) Γ (.const c ls)) (Infer env Γ (.const c ls)) := by
  simp only [inferMA]
  refine Ok.bind (Ok.trivial _) (fun _ _ => ?_)
  split
  · rename_i _ hci
    split
    · rename_i hl
      exact Ok.pure (.const hci hl)
    · exact Ok.throw
  · exact Ok.throw

theorem okA_app {n : Nat} (ih : OkAt env n) {Γ : List Expr} {f a : Expr} :
    Ok (inferMA env (n + 1) Γ (.app f a)) (Infer env Γ (.app f a)) := by
  simp only [inferMA]
  refine Ok.bind (Ok.trivial _) (fun _ _ => ?_)
  refine Ok.bind (ih Γ f) (fun tf htf => ?_)
  split
  · rename_i _ _ hw
    refine Ok.bind (ih Γ a) (fun ta hta => ?_)
    split
    · rename_i hd
      exact Ok.pure (.app htf (red_of_whnf_eq hw) hta (defEq_of_defEqS hd))
    · exact Ok.throw
  · exact Ok.throw

theorem okA_lam {n : Nat} (ih : OkAt env n) {Γ : List Expr} {A b : Expr} :
    Ok (inferMA env (n + 1) Γ (.lam A b)) (Infer env Γ (.lam A b)) := by
  simp only [inferMA]
  refine Ok.bind (Ok.trivial _) (fun _ _ => ?_)
  refine Ok.bind (ih Γ A) (fun s hs => ?_)
  split
  · rename_i _ hu
    refine Ok.bind (ih (A :: Γ) b) (fun bt hbt => ?_)
    exact Ok.pure (.lam hs (red_of_whnf_eq hu) hbt)
  · exact Ok.throw

theorem okA_pi {n : Nat} (ih : OkAt env n) {Γ : List Expr} {A B : Expr} :
    Ok (inferMA env (n + 1) Γ (.pi A B)) (Infer env Γ (.pi A B)) := by
  simp only [inferMA]
  refine Ok.bind (Ok.trivial _) (fun _ _ => ?_)
  refine Ok.bind (ih Γ A) (fun s hs => ?_)
  split
  · rename_i _ hu
    refine Ok.bind (ih (A :: Γ) B) (fun t ht => ?_)
    split
    · rename_i _ hv
      exact Ok.pure (.pi hs (red_of_whnf_eq hu) ht (red_of_whnf_eq hv))
    · exact Ok.throw
  · exact Ok.throw

theorem okA_letE {n : Nat} (ih : OkAt env n) {Γ : List Expr} {T v b : Expr} :
    Ok (inferMA env (n + 1) Γ (.letE T v b)) (Infer env Γ (.letE T v b)) := by
  simp only [inferMA]
  refine Ok.bind (Ok.trivial _) (fun _ _ => ?_)
  refine Ok.bind (ih Γ T) (fun s hs => ?_)
  split
  · rename_i _ hu
    refine Ok.bind (ih Γ v) (fun tv htv => ?_)
    split
    · rename_i hd
      intro s₀ B s₁ hB
      exact .letE hs (red_of_whnf_eq hu) htv (defEq_of_defEqS hd) (ih Γ (b.inst v) s₀ B s₁ hB)
    · exact Ok.throw
  · exact Ok.throw

end Proofs

theorem inferMA_ok [LevelOracle] (env : Env) : ∀ n, OkAt env n
  | 0 => fun _ _ => by simp only [inferMA]; exact Ok.throw
  | n + 1 => fun _ e => by
    have ih := inferMA_ok env n
    cases e with
    | bvar _ => exact okA_bvar
    | sort _ => exact okA_sort
    | const _ _ => exact okA_const
    | app _ _ => exact okA_app ih
    | lam _ _ => exact okA_lam ih
    | pi _ _ => exact okA_pi ih
    | letE _ _ _ => exact okA_letE ih

/-- **Style (a) in the monad, the theorem**: a successful run, from any
budget, returns a derivation's type. -/
theorem inferMA_sound [LevelOracle] {env : Env} {n : Nat} {Γ : List Expr} {e T : Expr}
    {s s' : Nat} (h : Id.run ((inferMA env n Γ e).run.run s) = (Except.ok T, s')) :
    Infer env Γ e T :=
  inferMA_ok env n Γ e s T s' h

/-! ## Style (b) in the monad -/

/-- Style (b): `inferB` in the core's monad. The term former is chosen
in the function's own equations, each starting `do tick`: a
`match e with` inside the `do` block does not narrow `e` in the
expected type, so the derivations there fail to elaborate (measured,
run 1: `Infer env Γ e …` expected, `Infer env Γ (f.app a) …` given). -/
def inferMB (env : Env) : Nat → (Γ : List Expr) → (e : Expr) → SM {T // Der env Γ e T}
  | 0, _, _ => throw "depth"
  | _ + 1, Γ, .bvar i => do
    tick
    match h : Γ[i]? with
    | some A => pure ⟨A.liftN (i + 1), fun _ => .bvar h⟩
    | none => throw "a bound variable with no binder"
  | _ + 1, _, .sort u => do
    tick
    pure ⟨.sort (.succ u), fun _ => .sort⟩
  | _ + 1, _, .const c ls => do
    tick
    match h : env.find? c with
    | some ci =>
      if hl : ls.length = ci.lparams.length then
        pure ⟨ci.type.instL ci.lparams ls, fun _ => .const h hl⟩
      else throw "wrong number of levels"
    | none => throw "unknown constant"
  | n + 1, Γ, .app f a => do
    tick
    let ⟨tf, hf⟩ ← inferMB env n Γ f
    match hw : whnf env n tf with
    | .pi A B =>
      let ⟨ta, ha⟩ ← inferMB env n Γ a
      if hd : defEqS env n ta A then
        pure ⟨B.inst a, fun o => .app (hf o) (red_of_whnf_eq hw) (ha o) (defEq_of_defEqS hd)⟩
      else throw "argument type is not the domain"
    | _ => throw "not a function"
  | n + 1, Γ, .lam A b => do
    tick
    let ⟨s, hs⟩ ← inferMB env n Γ A
    match hu : whnf env n s with
    | .sort _ =>
      let ⟨bt, hb⟩ ← inferMB env n (A :: Γ) b
      pure ⟨.pi A bt, fun o => .lam (hs o) (red_of_whnf_eq hu) (hb o)⟩
    | _ => throw "domain is not a type"
  | n + 1, Γ, .pi A B => do
    tick
    let ⟨s, hs⟩ ← inferMB env n Γ A
    match hu : whnf env n s with
    | .sort u =>
      let ⟨t, ht⟩ ← inferMB env n (A :: Γ) B
      match hv : whnf env n t with
      | .sort v =>
        pure ⟨.sort (.imax u v), fun o => .pi (hs o) (red_of_whnf_eq hu) (ht o) (red_of_whnf_eq hv)⟩
      | _ => throw "codomain is not a type"
    | _ => throw "domain is not a type"
  | n + 1, Γ, .letE T v b => do
    tick
    let ⟨s, hs⟩ ← inferMB env n Γ T
    match hu : whnf env n s with
    | .sort _ =>
      let ⟨tv, hv⟩ ← inferMB env n Γ v
      if hd : defEqS env n tv T then
        let ⟨B, hB⟩ ← inferMB env n Γ (b.inst v)
        pure ⟨B, fun o => .letE (hs o) (red_of_whnf_eq hu) (hv o) (defEq_of_defEqS hd) (hB o)⟩
      else throw "let value has the wrong type"
    | _ => throw "let annotation is not a type"

/-- **Style (b) in the monad, the theorem**: a projection again. -/
theorem inferMB_sound [LevelOracle] {env : Env} {n : Nat} {Γ : List Expr} {e : Expr}
    {s s' : Nat} {x : {T // Der env Γ e T}}
    (_ : Id.run ((inferMB env n Γ e).run.run s) = (Except.ok x, s')) : Infer env Γ e x.1 :=
  x.2 inferInstance

end ProofSlice
