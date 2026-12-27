/-
SPDX-License-Identifier: Apache-2.0
Part of zf-wider 0.1.0. `Shape`, `KindShape`, `CIShape`, `EnvShape`, `InferSem` and `TypeSem` are those of zf-stages' Shape.lean and
Motive.lean (the claims adapted from con-leche, whitepaper/Fragment at 4d39834, Apache License 2.0, a copy in zf-stages/LICENSE-con-leche), changed as
said below.
-/
import ZfStages.Motive
import ZfStages.IndSem

/-!
# The wider condition

zf-stages asks that a `∀` which stands where a value stands has a body that does not mention its variable. Here three more kinds are let through, all told
from the term's form, by the constants at the head (and both parts of a `∀` that stands as a value have to pass as values themselves):

* the body is a proposition: `(x : N) → m ≤ x`. Its value is true or false, whatever the size;
* the domain is a proposition: `(h : m < x) → motive x h`. There is at most one `h`, so at most one set to hold;
* the body has one bound for all values of the variable that is plain from its form: `(b : A) → Decidable (a = b)`, `(x : N) → x < m → N`.

"Is a proposition" is told from a list (`Heads.prop`) of constants with the number of their arguments: a constant is on it only if its type is a telescope of
that many binders with `Prop` at the end (`HeadsOk`). `Heads.one` lists the families all of whose fibres lie in one set, whatever the arguments are, like
`Decidable`; what that asks of a model is `OneLaw`.

The condition is kept when a value is put in for a variable, by level instances, and by reduction in an environment
that has the shape (`EnvShape`), with no typing and with no exception for proofs.
-/

namespace ZfStages.Wider
open Fragment
open ZfStages.SetLib

universe u

/-! ## On terms -/

/-- The constants that the condition goes by, each with the number of arguments it needs. -/
structure Heads where
  /-- Propositions. -/
  prop : Name → Nat → Bool
  /-- Families whose fibres all lie in one set. -/
  one : Name → Nat → Bool

/-- The term is a constant applied to arguments, `n` of them already counted, and `p` holds of it and their number. -/
def headed (p : Name → Nat → Bool) : Expr → Nat → Bool
  | .const c _, n => p c n
  | .app f _, n => headed p f (n + 1)
  | _, _ => false

/-- **A proposition, by its form**: a constant of the list, fully applied, or a `∀` with such a body. -/
def isProp (H : Heads) : Expr → Bool
  | .pi _ B => isProp H B
  | e => headed H.prop e 0

/-- The term mentions no variable that is marked. -/
def avoids (e : Expr) (D : List Bool) : Bool := (List.range D.length).all fun k => !(D.getD k false) || !e.usesVar k

/-- **One bound, by its form**, while the marked variables vary: nothing marked is mentioned; or a proposition; or a family of the list `one`; or a `∀` whose
domain is a proposition or mentions nothing marked, and whose body has one bound while its own variable varies too (which it does not where the domain is a
proposition). -/
def oneBound (H : Heads) : Expr → List Bool → Bool
  | .pi A B, D => avoids (.pi A B) D || isProp H B || ((isProp H A || avoids A D) && oneBound H B ((!isProp H A) :: D))
  | e, D => avoids e D || headed H.prop e 0 || headed H.one e 0

/-- **The two positions**, `true` for a type's and `false` for a value's. They differ at `∀` alone, as in zf-stages. -/
def Shape (H : Heads) : Expr → Bool → Prop
  | .bvar _, _ => True
  | .sort _, _ => True
  | .const _ _, _ => True
  | .app f a, _ => Shape H f false ∧ Shape H a false
  | .lam A b, _ => Shape H A true ∧ Shape H b false
  | .pi A B, true => Shape H A true ∧ Shape H B true
  | .pi A B, false => Shape H A false ∧ Shape H B false ∧ (isProp H A = true ∨ oneBound H B [true] = true)
  | .letE T v b, _ => Shape H T true ∧ Shape H v false ∧ Shape H b false

/-- **May stand as a value.** -/
def Val (H : Heads) (e : Expr) : Prop := Shape H e false

/-- **May stand as a type.** -/
def Typ (H : Heads) (e : Expr) : Prop := Shape H e true

/-- Every context entry may stand as a type. -/
def CtxTyp (H : Heads) (Γ : List Expr) : Prop := ∀ A ∈ Γ, Typ H A

/-- A stored constant's kind, as in zf-stages. -/
def KindShape (H : Heads) : ConstKind → Prop
  | .defn v => Val H v
  | .recursor _ _ _ _ rules => ∀ rl ∈ rules, Val H rl.rhs ∧ rl.inst = none
  | _ => True

/-- One stored constant. -/
def CIShape (H : Heads) (ci : ConstInfo) : Prop := Typ H ci.type ∧ KindShape H ci.kind

/-- The lists are right: a constant on the list of propositions has a type with as many binders as the list says and `Prop` at the end, and one on the list
`one` with some sort at the end. -/
def HeadsOk (H : Heads) (env : Env) : Prop :=
  ∀ c ci n, env.find? c = some ci →
    (H.prop c n = true → ci.type.piCount = n ∧ ci.type.piConcl = .sort .zero) ∧
    (H.one c n = true → ci.type.piCount = n ∧ ∃ w, ci.type.piConcl = .sort w)

/-- Every constant the environment finds has the shape, and the list is right. -/
def EnvShape (H : Heads) (env : Env) : Prop := (∀ c ci, env.find? c = some ci → CIShape H ci) ∧ HeadsOk H env

/-! ## In a model -/

variable {V : Type u} [SetLib V] {env : Env}

/-- **What the list `one` asks of a model**: at every list of level values, one member of the stage of the family's sort includes every fibre, whatever the
arguments are. -/
def OneLaw (H : Heads) (m : EnvModel V env) : Prop :=
  ∀ c ci n w, env.find? c = some ci → H.one c n = true → ci.type.piCount = n → ci.type.piConcl = .sort w →
    ∀ (φ : Name → Nat) (ls : List Level), ls.length = ci.lparams.length →
      ∃ C, C ∈ˢ (univ (max 1 (Level.eval φ (w.subst ci.lparams ls))) : V) ∧
        ∀ vs : List V, vs.length = n → SpineOk (m.M c (ls.map (Level.eval φ))) vs → appList (m.M c (ls.map (Level.eval φ))) vs ⊆ˢ C

/-- Two environments agree at every variable that is not marked. -/
def AgreeOff (D : List Bool) (ρ ρ' : Nat → V) : Prop := ∀ k, D.getD k false = false → ρ k = ρ' k

/-- **One bound in the model**: while the marked variables vary, all values of `e` are included in one member of the stage `n`. -/
def OneBound (m : EnvModel V env) (φ : Name → Nat) (Γ : List Expr) (e : Expr) (D : List Bool) (n : Nat) : Prop :=
  ∀ ρ : Nat → V, Sat m.M φ Γ ρ → ∃ C, C ∈ˢ (univ (max 1 n) : V) ∧
    ∀ ρ', Sat m.M φ Γ ρ' → AgreeOff D ρ ρ' → interp m.M φ ρ' e ⊆ˢ C

/-- **`Infer`'s claim**: zf-stages', for the wider `Val`, and one clause more, `one`. -/
structure InferSem (H : Heads) (m : EnvModel V env) (φ : Name → Nat) (Γ : List Expr) (e T : Expr) : Prop where
  wd : ∀ ρ : Nat → V, Sat m.M φ Γ ρ → WellDenoted m.M φ ρ e ∧ WellDenoted m.M φ ρ T ∧ IsTy (interp m.M φ ρ T)
  mem : Val H e → ∀ ρ : Nat → V, Sat m.M φ Γ ρ → interp m.M φ ρ e ∈ˢ interp m.M φ ρ T
  sort : ∀ u, T = .sort u → ∀ ρ : Nat → V, Sat m.M φ Γ ρ →
    IsTy (interp m.M φ ρ e) ∧ (Level.eval φ u = 0 → interp m.M φ ρ e ∈ˢ univ 0)
  /-- A value with one bound by its form has one in the model, in the stage of its sort. -/
  one : Val H e → ∀ u, T = .sort u → ∀ D, oneBound H e D = true → OneBound m φ Γ e D (Level.eval φ u)

/-- **What "`A`'s type reduces to `Sort u`" means**: zf-stages', for the wider `Val`, with the same clause more. -/
structure TypeSem (H : Heads) (m : EnvModel V env) (φ : Name → Nat) (Γ : List Expr) (A : Expr) (u : Level) : Prop where
  wd : ∀ ρ : Nat → V, Sat m.M φ Γ ρ → WellDenoted m.M φ ρ A
  ty : ∀ ρ : Nat → V, Sat m.M φ Γ ρ → IsTy (interp m.M φ ρ A)
  zero : Level.eval φ u = 0 → ∀ ρ : Nat → V, Sat m.M φ Γ ρ → interp m.M φ ρ A ∈ˢ univ 0
  mem : Val H A → ∀ ρ : Nat → V, Sat m.M φ Γ ρ → interp m.M φ ρ A ∈ˢ typeU (Level.eval φ u)
  one : Val H A → ∀ D, oneBound H A D = true → OneBound m φ Γ A D (Level.eval φ u)

end ZfStages.Wider
