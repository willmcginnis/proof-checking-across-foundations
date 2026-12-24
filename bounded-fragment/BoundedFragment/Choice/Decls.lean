/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: `nonemptySpec` and `choiceTy` restate the type `Nonempty` and the statement of `Classical.choice` of Lean's own library, Apache-2.0. The rest is ours.) Part of bounded-fragment 0.3.0. New: no copy of con-leche's text.
-/
import BoundedFragment.Axioms.LeansOwn

/-!
# Lean's `Classical.choice`, written out

`choiceTy`, `nonemptySpec`: the statement of `Classical.choice` and the inductive type `Nonempty` it speaks of
(`BoundedFragmentTests/ChoicePins.lean` compares them with Lean's own environment). Where it may stand is said in `Axioms/Given.lean`.

`Classical.choice` is stored as an assumption: a constant with a type and no value, that no rule of the fragment reduces. Lean's kernel treats it
the same way.
-/

namespace BoundedFragment
open Fragment

/-! ## `Nonempty` and `Classical.choice` -/

/-- `Nonempty.{u} α`. -/
abbrev nonemptyE (u : Level) (α : Expr) : Expr := .app (.const "Nonempty" [u]) α

/-- **Lean's `Nonempty`**: `class inductive Nonempty (α : Sort u) : Prop | intro (val : α) : Nonempty α`. Its recursor eliminates into propositions
only, so `e`, the name of an elimination level, is not used. -/
def nonemptySpec (u e : Name) : IndSpec where
  name := "Nonempty"
  lparams := [u]
  params := [.sort (.param u)]
  indices := []
  sort := .zero
  ctors := [⟨"Nonempty.intro", [.ordinary (.bvar 0)], []⟩]
  recName := "Nonempty.rec"
  large := false
  elim := e

/-- **Lean's `Nonempty` is stored in `E`**, whole; its level may have any name. -/
def LeansNonempty (E : Env) : Prop := ∃ u e, StoredBlock E (nonemptySpec u e)

/-- Is it? The names are read off what is stored. -/
def leansNonemptyB (E : Env) : Bool := decide (StoredBlock E (nonemptySpec (firstLParam E "Nonempty") (elimOf E "Nonempty")))

theorem leansNonemptyB_iff {E : Env} : leansNonemptyB E = true ↔ LeansNonempty E := by
  unfold leansNonemptyB
  rw [decide_eq_true_eq]
  refine ⟨fun h => ⟨_, _, h⟩, ?_⟩
  rintro ⟨u, e, h⟩
  have h1 : elimOf E "Nonempty" = e := by simp only [elimOf, show E.find? "Nonempty" = _ from h.1]; rfl
  have h2 : firstLParam E "Nonempty" = u := by simp only [firstLParam, show E.find? "Nonempty" = _ from h.1]; rfl
  rwa [h1, h2]

/-- **The statement of Lean's `Classical.choice`**: `{α : Sort u} → Nonempty α → α`. -/
def choiceTy (u : Level) : Expr := .pi (.sort u) (.pi (nonemptyE u (.bvar 0)) (.bvar 1))

/-- `Classical.choice`, as stored. -/
def choiceCI : ConstInfo := ⟨["u"], choiceTy (.param "u"), .assumed⟩

theorem choiceTy_instL (l : Level) : (choiceTy (.param "u")).instL ["u"] [l] = choiceTy l := rfl

/-- The types of the three constants of `Nonempty`. -/
theorem nonemptySpec_types (u e : Name) :
    (nonemptySpec u e).indInfo.type = .pi (.sort (.param u)) (.sort .zero) ∧
    ((nonemptySpec u e).ctorInfo ⟨"Nonempty.intro", [.ordinary (.bvar 0)], []⟩).type =
      .pi (.sort (.param u)) (.pi (.bvar 0) (nonemptyE (.param u) (.bvar 1))) ∧
    (nonemptySpec u e).recInfo.type = .pi (.sort (.param u)) (.pi (.pi (nonemptyE (.param u) (.bvar 0)) (.sort .zero))
      (.pi (.pi (.bvar 1) (.app (.bvar 1) (.app (.app (.const "Nonempty.intro" [.param u]) (.bvar 2)) (.bvar 0))))
        (.pi (nonemptyE (.param u) (.bvar 2)) (.app (.bvar 2) (.bvar 0))))) := ⟨rfl, rfl, rfl⟩

/-- **The statement of `Classical.choice` is a type**, by con-leche's rules. -/
theorem infer_choiceTy [LevelOracle] {E : Env} (h : LeansNonempty E) : ∃ v, Infer E [] choiceCI.type (.sort v) := by
  obtain ⟨u, e, h⟩ := h
  have h1 : ∀ Γ : List Expr, Infer E Γ (.const "Nonempty" [.param "u"]) (.pi (.sort (.param "u")) (.sort .zero)) := by
    intro Γ
    have h := Infer.const (Γ := Γ) (ls := [.param "u"]) h.1 rfl
    simpa [(nonemptySpec_types u e).1, show (nonemptySpec u e).name = "Nonempty" from rfl, show (nonemptySpec u e).indInfo.lparams = [u] from rfl, Level.subst, Level.lookupLevel] using h
  have hn : Infer E [.sort (.param "u")] (nonemptyE (.param "u") (.bvar 0)) (.sort .zero) :=
    infer_app_of (h1 _) (.bvar (A := .sort (.param "u")) rfl) rfl
  exact ⟨_, .pi .sort .refl (.pi hn .refl (.bvar (A := .sort (.param "u")) rfl) .refl) .refl⟩

end BoundedFragment
