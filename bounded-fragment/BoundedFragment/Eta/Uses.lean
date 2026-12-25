/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment. New: what the rule `Eta.Red.etaStruct` is good for. All proved.
-/
import BoundedFragment.Eta.Rules

/-!
# The one rule gives Lean's three uses of structure eta

Derivations alone; nothing here is about a model. They show that `Eta.Red.etaStruct`, a reduction, needs no rule for comparisons beside it.
-/

namespace BoundedFragment.Eta
open Fragment
open BoundedFragment.Struct (typeAt projectors expand)

variable [LevelOracle] {env : Env} {Γ : List Expr}

/-- Applications to as many arguments, each equal to the other's. -/
theorem DefEq.spine : ∀ {as bs : List Expr} {f g : Expr}, DefEq env Γ f g → as.length = bs.length → (∀ p ∈ as.zip bs, DefEq env Γ p.1 p.2) →
    DefEq env Γ (.mkAppN f as) (.mkAppN g bs)
  | [], [], _, _, h, _, _ => h
  | [], _ :: _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _ => by simp at hl
  | a :: as, b :: bs, _, _, h, hl, hs => by
    rw [Expr.mkAppN_cons, Expr.mkAppN_cons]
    exact DefEq.spine (as := as) (bs := bs) (.app h (hs (a, b) (by simp))) (by simpa using hl) fun p hp => hs p (by simp [hp])

/-- **Lean's `try_eta_struct_core`**: `t ≡ c.{ls'} ps' f₀ … f_(n-1)`, if the levels and the parameters are equal and each projection of `t` is equal to the field. (`h` is the rule at `t`.) -/
theorem DefEq.ctor {S : IndSpec} {c : CtorSpec} {ls ls' : List Level} {ps ps' : List Expr} {us : List Level} {t : Expr} {fs : List Expr}
    (h : Red env Γ t (expand S c ls ps us t)) (hl : Level.eqList ls ls' = true) (hp : ps.length = ps'.length) (hps : ∀ p ∈ ps.zip ps', DefEq env Γ p.1 p.2)
    (hf : (projectors S c ls ps us).length = fs.length) (hfs : ∀ p ∈ (projectors S c ls ps us).zip fs, DefEq env Γ (.app p.1 t) p.2) :
    DefEq env Γ t (.mkAppN (.const c.name ls') (ps' ++ fs)) := by
  refine .redL h (DefEq.spine (.const hl) (by simp [hp, hf]) fun p hm => ?_)
  rw [List.zip_append hp, List.mem_append] at hm
  rcases hm with hm | hm
  · exact hps p hm
  · rw [List.zip_map_left, List.mem_map] at hm
    obtain ⟨q, hq, rfl⟩ := hm
    exact hfs q hq

/-- **Lean's `is_def_eq_unit_like`**: two terms of a type without fields are equal, if their types are. (`ha`, `hb` are the rule at the two terms: with no field, the expanded term is the constructor at the parameters.) -/
theorem DefEq.unitLike {S : IndSpec} {c : CtorSpec} {ls ls' : List Level} {ps ps' : List Expr} {a b : Expr}
    (ha : Red env Γ a (expand S c ls ps [] a)) (hb : Red env Γ b (expand S c ls' ps' [] b))
    (hl : Level.eqList ls ls' = true) (hp : ps.length = ps'.length) (hps : ∀ p ∈ ps.zip ps', DefEq env Γ p.1 p.2) : DefEq env Γ a b := by
  refine .symm (.redL hb (.symm (DefEq.ctor (us := []) (fs := []) ha hl hp hps rfl fun p hp => ?_)))
  exact absurd hp (by simp [projectors, Struct.projectorsFrom])

/-- **Lean's `to_cnstr_when_structure`**: a term whose head reduces to one of a structure type has the constructor in sight, as the ι rules ask of the major premise. -/
theorem Red.major {S : IndSpec} {c : CtorSpec} {ls : List Level} {ps : List Expr} {us : List Level} {t t' : Expr} (h : Red env Γ t t') (h' : Red env Γ t' (expand S c ls ps us t')) :
    ∃ margs, Red env Γ t (.mkAppN (.const c.name ls) margs) := ⟨_, .trans h h'⟩

end BoundedFragment.Eta
