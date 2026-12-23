/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
New in link 0.5.0: a closed theorem about a file of three declarations. 0.6.0: proved from con-leche's judgments, no longer
by evaluating the core's inside in Lean's kernel; that the check says yes is evaluated.
-/
import BoundedFragmentLink.EveryFile

/-!
# A file `Good` holds of, with no hypothesis

`tiny`: a definition with a level parameter, `idAt.{u} : ∀ α : Sort u, α → α := fun α a => a`; a definition
`IdProp : Prop := ∀ p : Prop, p → p`; and a theorem `idProp : ∀ p : Prop, p → p := fun p h => h`.

`tiny_good` is a theorem with no hypothesis: con-leche's check of the three declarations is written out by hand, and
`good_of_checks` does the rest. So `Good` is not a statement that never holds. (There is no inductive type in the file, so
the clauses about them say nothing here; `EveryFileTwo.lean` has a file with one.) That the check says yes to this file is evaluated below by Lean's interpreter
(`#guard`), which is a test and not a proof: the core keeps its environment in a hash map, and Lean's kernel cannot evaluate
a string's hash. On real files the yes is the compiled program's.
-/

namespace BoundedFragmentLinkTests.EveryFileTiny

open Fragment Checker.Translate ProvedCore BoundedFragmentLink

/-- `idAt.{u} : ∀ α : Sort u, α → α`. -/
def idAt : FConst := ⟨"idAt", ["u"], .pi (.sort (.param "u")) (.pi (.bvar 0) (.bvar 1))⟩
/-- `fun α a => a`. -/
def idAtV : Expr := .lam (.sort (.param "u")) (.lam (.bvar 0) (.bvar 0))
/-- `IdProp : Prop`. -/
def IdProp : FConst := ⟨"IdProp", [], .sort .zero⟩
/-- `∀ p : Prop, p → p`. -/
def IdPropV : Expr := .pi (.sort .zero) (.pi (.bvar 0) (.bvar 1))
/-- `idProp : ∀ p : Prop, p → p`. -/
def idProp : FConst := ⟨"idProp", [], .pi (.sort .zero) (.pi (.bvar 0) (.bvar 1))⟩
/-- `fun p h => h`. -/
def idPropV : Expr := .lam (.sort .zero) (.lam (.bvar 0) (.bvar 0))

/-- The file. -/
def tiny : List FDecl := [.defn idAt idAtV, .defn IdProp IdPropV, .thm idProp idPropV]

/-! ## con-leche's check, by hand -/

section

variable [o : LevelOracle]

-- stated for every level oracle on purpose, as in NoProofOfFalse.lean
set_option linter.concreteInstances false

/-- `∀ α : Sort u, α → α` is a type. -/
theorem type_ok (E : Fragment.Env) (u : Level) :
    Infer E [] (.pi (.sort u) (.pi (.bvar 0) (.bvar 1))) (.sort (.imax (.succ u) (.imax u u))) :=
  .pi .sort .refl (.pi (.bvar (A := .sort u) rfl) .refl (.bvar (A := .sort u) rfl) .refl) .refl

/-- `fun α a => a` has it. -/
theorem value_ok (E : Fragment.Env) (u : Level) :
    Infer E [] (.lam (.sort u) (.lam (.bvar 0) (.bvar 0))) (.pi (.sort u) (.pi (.bvar 0) (.bvar 1))) :=
  .lam .sort .refl (.lam (.bvar (A := .sort u) rfl) .refl (.bvar (A := .bvar 0) rfl))

/-- The level of `∀ p : Prop, p → p` is 0. -/
theorem level_zero : LevelOracle.eq (.imax (.succ .zero) (.imax .zero .zero)) .zero = true :=
  (LevelOracle.eq_iff _ _).2 fun φ => by simp [Level.eval, Level.imaxNat]

theorem checks : Checks Fragment.Env.empty (fileDecls tiny) := by
  refine .cons (d := .defn "idAt" ⟨idAt.lparams, idAt.type, .defn idAtV⟩) ?_
    (.cons (d := .defn "IdProp" ⟨IdProp.lparams, IdProp.type, .defn IdPropV⟩) ?_
      (.cons (d := .thm "idProp" ⟨idProp.lparams, idProp.type, .assumed⟩ idPropV) ?_ .nil))
  · exact ⟨rfl, ⟨_, _, type_ok _ _, .refl⟩, ⟨_, _, rfl, value_ok _ _, .refl, by decide⟩, by decide⟩
  · exact ⟨by decide, ⟨_, _, .sort (u := .zero), .refl⟩, ⟨_, _, rfl, type_ok _ _, .sort level_zero, by decide⟩, by decide⟩
  · exact ⟨rfl, ⟨by decide, ⟨_, _, type_ok _ _, .refl⟩, ⟨_, _, rfl, value_ok _ _, .refl, by decide⟩, by decide⟩,
      ⟨_, _, type_ok _ _, .refl, level_zero⟩⟩

end

/-- **A closed theorem**: what a yes says, for this file, with no hypothesis. -/
theorem tiny_good : Good 3 ZFSet.{3} tiny :=
  good_of_checks 3 ZFSet.{3} tiny (levelPairs tiny 1000) (fun o => @checks o)
    (fun _ _ _ h => by simp [tiny] at h) (fun _ _ _ h => by simp [tiny] at h) (by decide +kernel) (by decide +kernel)

-- the check says yes to it, at the bound 3 (evaluated, not proved)
#guard (checkFile verifyBounds tiny 1000 1000).bound? == some 3

end BoundedFragmentLinkTests.EveryFileTiny

#print axioms BoundedFragmentLinkTests.EveryFileTiny.tiny_good
