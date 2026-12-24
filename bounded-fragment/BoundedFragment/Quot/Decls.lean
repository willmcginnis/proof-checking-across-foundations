/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: the terms under "Types, at given levels" restate the types of Lean's own quotient constants and the statement of `Quot.sound`, Apache-2.0. The rest is ours.) Part of bounded-fragment 0.3.0. New: no copy of con-leche's text.
-/
import Fragment.Rules
import Fragment.InstallDef

/-!
# Lean's quotient constants, as this layer stores them

The types are Lean's (`BoundedFragmentTests/QuotPins.lean` compares them with Lean's own environment). The kinds are ours:

| constant | stored as |
|---|---|
| `Quot` | an assumption of its type |
| `Quot.mk` | a constructor with two parameters and one field |
| `liftAux` (ours, no constant of Lean) | a recursor whose one rule fires on `Quot.mk`, with the level parameters `v, u` |
| `Quot.lift` | a definition: `liftAux.{v, u}` |
| `Quot.ind` | an assumption of its type |
| `soundAux` (ours) | an assumption of the type of `Quot.sound` |
| `Quot.sound` | an assumption of its type, where the file has the axiom |

The first six are stored together, where a file introduces quotients (`quotStores`, `addQuot`); `Quot.sound` where the file has it.

**Why an auxiliary constant.** con-leche's ι rule compares the constructor's levels with the *last* levels of the recursor. `Quot.lift.{u, v}` has the
quotient's level first. Stored directly it would need the rule for nested recursors, which compares with levels kept in the rule; but con-leche's
environment laws are false for that entry (`Obstacle.lean`). With the levels the other way round the plain rule fits and all laws hold.

**Why the last β-redex in `liftAux`'s type.** con-leche's clause for a stored recursor (`RuleHolds`) reads its rules off the minor premises whose
conclusion is the motive. `Quot.lift` has no motive, but read literally the clause would take `β` for one and `f` for its minor premise, and ask
`liftAux α r β f h = f a`, one argument short. A conclusion that is not headed by a variable has no motive, so the clause says nothing of
`liftAux`; what it computes is stated on its own (`LiftComputes`, `Model.lean`).

**Why `soundAux`.** Lean's `Quot.sound` is an axiom a file may have many declarations after the quotient constants, or not at all. Whether it holds
depends on what sets `Quot` and `Quot.mk` got, and the types of those two do not say. So its statement is stored with them, under a name of ours, and
the axiom, when it comes, has a type that a stored constant already is a member of. No declaration of a file may name `soundAux`: with it the statement of
`Quot.sound` is proved in a file that does not have the axiom. `auxFree` (`BoundedFragment/Axioms/Given.lean`) is that check.
-/

namespace Fragment
open Expr

/-! ## Terms -/

/-- `α → α → Prop`, for `α` the variable `i`. -/
abbrev relTy (i : Nat) : Expr := .pi (.bvar i) (.pi (.bvar (i + 1)) (.sort .zero))

/-- `@Quot.{u} α r`. -/
abbrev quotE (u : Level) (α r : Expr) : Expr := .app (.app (.const "Quot" [u]) α) r

/-- `@Quot.mk.{u} α r a`. -/
abbrev mkE (u : Level) (α r a : Expr) : Expr := .app (.app (.app (.const "Quot.mk" [u]) α) r) a

/-- `@Eq.{v} β x y`. -/
abbrev eqTm (v : Level) (β x y : Expr) : Expr := .app (.app (.app (.const "Eq" [v]) β) x) y

/-! ## Types, at given levels -/

/-- `{α : Sort u} → (α → α → Prop) → Sort u`. -/
def quotTy (u : Level) : Expr := .pi (.sort u) (.pi (relTy 0) (.sort u))

/-- `{α : Sort u} → (r : α → α → Prop) → α → @Quot α r`. -/
def mkTy (u : Level) : Expr := .pi (.sort u) (.pi (relTy 0) (.pi (.bvar 1) (quotE u (.bvar 2) (.bvar 1))))

/-- `∀ a b, r a b → f a = f b`, under `α r β f`. -/
def liftH (v : Level) : Expr :=
  .pi (.bvar 3) (.pi (.bvar 4) (.pi (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0))
    (eqTm v (.bvar 4) (.app (.bvar 3) (.bvar 2)) (.app (.bvar 3) (.bvar 1)))))

/-- `{α : Sort u} → {r : α → α → Prop} → {β : Sort v} → (f : α → β) → (∀ a b, r a b → f a = f b) → @Quot α r → C`, for `C` under these six. -/
def liftTyTo (u v : Level) (C : Expr) : Expr :=
  .pi (.sort u) (.pi (relTy 0) (.pi (.sort v) (.pi (.pi (.bvar 2) (.bvar 1)) (.pi (liftH v) (.pi (quotE u (.bvar 4) (.bvar 3)) C)))))

/-- The type of `Quot.lift`. -/
def liftTy (u v : Level) : Expr := liftTyTo u v (.bvar 3)

/-- The type of `liftAux`: `Quot.lift`'s, with `(fun γ : Sort v => γ) β` for the last `β`. -/
def liftAuxTy (u v : Level) : Expr := liftTyTo u v (.app (.lam (.sort v) (.bvar 0)) (.bvar 3))

/-- `fun α r β f h a => f a`. -/
def liftRhs (u v : Level) : Expr :=
  .lam (.sort u) (.lam (relTy 0) (.lam (.sort v) (.lam (.pi (.bvar 2) (.bvar 1)) (.lam (liftH v)
    (.lam (.bvar 4) (.app (.bvar 2) (.bvar 0)))))))

/-- `∀ {α : Sort u} {r : α → α → Prop} {β : @Quot α r → Prop}, (∀ a, β (Quot.mk r a)) → ∀ q, β q`. -/
def indTy (u : Level) : Expr :=
  .pi (.sort u) (.pi (relTy 0) (.pi (.pi (quotE u (.bvar 1) (.bvar 0)) (.sort .zero))
    (.pi (.pi (.bvar 2) (.app (.bvar 1) (mkE u (.bvar 3) (.bvar 2) (.bvar 0))))
      (.pi (quotE u (.bvar 3) (.bvar 2)) (.app (.bvar 2) (.bvar 0))))))

/-- `∀ {α : Sort u} {r : α → α → Prop} {a b : α}, r a b → Quot.mk r a = Quot.mk r b`. -/
def soundTy (u : Level) : Expr :=
  .pi (.sort u) (.pi (relTy 0) (.pi (.bvar 1) (.pi (.bvar 2) (.pi (.app (.app (.bvar 2) (.bvar 1)) (.bvar 0))
    (eqTm u (quotE u (.bvar 4) (.bvar 3)) (mkE u (.bvar 4) (.bvar 3) (.bvar 2)) (mkE u (.bvar 4) (.bvar 3) (.bvar 1)))))))

/-! ## The stored constants -/

/-- The name of the auxiliary recursor. The block asks that it is new. That does not stop a later declaration of the file from **using** it, since it is
stored then: a list of a file's declarations has to refuse that by itself (`auxFree`, `BoundedFragment/Axioms/Given.lean`). -/
def liftAux : Name := "Quot.lift, its levels in the order v, u"

/-- The name under which the statement of `Quot.sound` is stored with the quotient constants. As for `liftAux`. -/
def soundAux : Name := "the statement of Quot.sound"

def quotCI : ConstInfo := ⟨["u"], quotTy (.param "u"), .assumed⟩
def mkCI : ConstInfo := ⟨["u"], mkTy (.param "u"), .ctor "Quot" 2 1⟩
/-- The one rule of `liftAux`: at `Quot.mk`, whose one field is the element. -/
def liftRule : RecRule := { ctor := "Quot.mk", nfields := 1, rhs := liftRhs (.param "u") (.param "v") }
/-- Two parameters (`α`, `r`), one "motive" (`β`), two "minor premises" (`f`, `h`), no index. -/
def liftAuxCI : ConstInfo := ⟨["v", "u"], liftAuxTy (.param "u") (.param "v"), .recursor 2 1 2 0 [liftRule]⟩
def liftCI : ConstInfo := ⟨["u", "v"], liftTy (.param "u") (.param "v"), .defn (.const liftAux [.param "v", .param "u"])⟩
def indCI : ConstInfo := ⟨["u"], indTy (.param "u"), .assumed⟩
def soundCI : ConstInfo := ⟨["u"], soundTy (.param "u"), .assumed⟩

/-- **What the quotient block stores**, in order. -/
def quotStores : List (Name × ConstInfo) :=
  [("Quot", quotCI), ("Quot.mk", mkCI), (liftAux, liftAuxCI), ("Quot.lift", liftCI), ("Quot.ind", indCI),
    (soundAux, soundCI)]

/-- The environment with the quotient block stored. -/
def addQuot (E : Env) : Env :=
  (((((E.add "Quot" quotCI).add "Quot.mk" mkCI).add liftAux liftAuxCI).add "Quot.lift" liftCI).add "Quot.ind" indCI).add soundAux soundCI

/-! ## Instances -/

theorem quotTy_instL (l : Level) : (quotTy (.param "u")).instL ["u"] [l] = quotTy l := rfl
theorem mkTy_instL (l : Level) : (mkTy (.param "u")).instL ["u"] [l] = mkTy l := rfl
theorem indTy_instL (l : Level) : (indTy (.param "u")).instL ["u"] [l] = indTy l := rfl
theorem soundTy_instL (l : Level) : (soundTy (.param "u")).instL ["u"] [l] = soundTy l := rfl
theorem liftTy_instL (l k : Level) : (liftTy (.param "u") (.param "v")).instL ["u", "v"] [l, k] = liftTy l k := rfl
theorem liftAuxTy_instL (l k : Level) : (liftAuxTy (.param "u") (.param "v")).instL ["v", "u"] [k, l] = liftAuxTy l k := rfl
theorem liftRhs_instL (l k : Level) : (liftRhs (.param "u") (.param "v")).instL ["v", "u"] [k, l] = liftRhs l k := rfl

/-! ## Lean's reduction rule for quotients, from con-leche's rules -/

/-- **`Quot.lift f h (Quot.mk r a)` reduces to the rule's right-hand side at the arguments**, by the unchanged fragment's δ and ι (`Red.iotaSlot`);
β takes that to `f a` (`liftRhs_red`).
The premises on the class are those ι asks of any constructor: its three arguments have the types its telescope asks for, its level is the
quotient's, and its parameters are `Quot.lift`'s. -/
theorem quot_lift_red [LevelOracle] {env : Env} {Γ : List Expr} (hl : env.find? "Quot.lift" = some liftCI)
    (hx : env.find? liftAux = some liftAuxCI) (hm : env.find? "Quot.mk" = some mkCI)
    {u v u' : Level} {α r β f h q α' r' a tα tr ta : Expr}
    (hq : Red env Γ q (mkAppN (.const "Quot.mk" [u']) [α', r', a]))
    (hα : Infer env Γ α' tα) (hα' : DefEq env Γ tα (.sort u'))
    (hr : Infer env Γ r' tr) (hr' : DefEq env Γ tr ((relTy 0).inst α'))
    (ha : Infer env Γ a ta) (ha' : DefEq env Γ ta (((Expr.bvar 1).inst α' 1).inst r'))
    (hu : Level.eqList [u'] [u] = true) (h1 : DefEq env Γ α' α) (h2 : DefEq env Γ r' r) :
    Red env Γ (mkAppN (.const "Quot.lift" [u, v]) [α, r, β, f, h, q]) (mkAppN (liftRhs u v) [α, r, β, f, h, a]) := by
  have hδ : Red env Γ (mkAppN (.const "Quot.lift" [u, v]) [α, r, β, f, h, q])
      (mkAppN (.const liftAux [v, u]) [α, r, β, f, h, q]) :=
    .appFn (.appFn (.appFn (.appFn (.appFn (.appFn (Red.delta (ls := [u, v]) hl rfl rfl))))))
  refine hδ.trans ?_
  have key := Red.iotaSlot (env := env) (Γ := Γ) (c := liftAux) (us := [v, u]) (ci := liftAuxCI) (numParams := 2)
    (numMotives := 1) (numMinors := 2) (numIndices := 0) (rules := [liftRule]) (args := [α, r, β, f, h, q])
    (cj := "Quot.mk") (usj := [u']) (cij := mkCI) (margs := [α', r', a]) (rl := liftRule)
    (tys' := [tα, tr, ta]) (I := "Quot") (lsI := [u'])
    (rps := [((α'.liftN 2).inst r' 1).inst a, (r'.liftN 1).inst a]) (ridx := [])
    hx rfl rfl rfl rfl hq rfl (List.mem_singleton.2 rfl) rfl rfl hm rfl rfl rfl rfl rfl rfl
    (by
      intro p hp
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact hα
      · exact hr
      · exact ha)
    (by
      intro p hp
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact hα'
      · exact hr'
      · exact ha')
    hu
    (by
      intro p hp
      simp only [List.take, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact h1
      · exact h2)
    rfl rfl rfl (by intro p hp; cases hp)
  exact key

/-- Lifting by one more than is needed, then filling one of the places, is lifting. -/
theorem liftN_inst (a : Expr) (n : Nat) : ∀ (e : Expr) (k j : Nat), j ≤ n → (e.liftN (n + 1) k).inst a (k + j) = e.liftN n k
  | .bvar i, k, j, hj => by
    simp only [liftN_bvar]
    split
    · simp only [inst_bvar]; rw [ite_eq_left (by omega)]
    · simp only [inst_bvar]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1
  | .sort _, _, _, _ => rfl
  | .const _ _, _, _, _ => rfl
  | .app f b, k, j, hj => by simp [liftN_inst a n f k j hj, liftN_inst a n b k j hj]
  | .lam A b, k, j, hj => by
    have h := liftN_inst a n b (k + 1) j hj
    rw [Nat.add_right_comm] at h
    simp [liftN_inst a n A k j hj, h]
  | .pi A B, k, j, hj => by
    have h := liftN_inst a n B (k + 1) j hj
    rw [Nat.add_right_comm] at h
    simp [liftN_inst a n A k j hj, h]
  | .letE T v b, k, j, hj => by
    have h := liftN_inst a n b (k + 1) j hj
    rw [Nat.add_right_comm] at h
    simp [liftN_inst a n T k j hj, liftN_inst a n v k j hj, h]

theorem liftN_zero' : ∀ (e : Expr) (k : Nat), e.liftN 0 k = e
  | .bvar i, k => by simp
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .app f a, k => by simp [liftN_zero' f k, liftN_zero' a k]
  | .lam A b, k => by simp [liftN_zero' A k, liftN_zero' b (k + 1)]
  | .pi A B, k => by simp [liftN_zero' A k, liftN_zero' B (k + 1)]
  | .letE T v b, k => by simp [liftN_zero' T k, liftN_zero' v k, liftN_zero' b (k + 1)]

/-- **And that reduces to `f a`**, by β. -/
theorem liftRhs_red [LevelOracle] {env : Env} {Γ : List Expr} {u v : Level} {α r β f h a : Expr} :
    Red env Γ (mkAppN (liftRhs u v) [α, r, β, f, h, a]) (.app f a) := by
  have hf : (((f.liftN 2).inst h 1).inst a : Expr) = f := by
    have h1 := liftN_inst h 1 f 0 1 (Nat.le_refl _)
    have h2 := liftN_inst a 0 f 0 0 (Nat.le_refl _)
    rw [Nat.zero_add] at h1 h2
    rw [h1, h2, liftN_zero']
  have key : Red env Γ (mkAppN (liftRhs u v) [α, r, β, f, h, a]) (.app (((f.liftN 2).inst h 1).inst a) (a.liftN 0)) :=
    .trans (.appFn (.appFn (.appFn (.appFn (.appFn .beta))))) (.trans (.appFn (.appFn (.appFn (.appFn .beta))))
      (.trans (.appFn (.appFn (.appFn .beta))) (.trans (.appFn (.appFn .beta)) (.trans (.appFn .beta) .beta))))
  rwa [hf, liftN_zero'] at key

end Fragment
