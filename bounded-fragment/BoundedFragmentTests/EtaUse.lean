/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment. A test: `Eta.ThmOk` (BoundedFragment/Eta/Checks.lean) accepts something.
-/
import BoundedFragment.Eta.Model
import BoundedFragment.Eta.Uses

/-!
# A theorem that structure eta proves

Where a type like Lean's `Unit` is stored (`U : Type`, one constructor `u`, no fields), the check with structure eta accepts `∀ (P : U → Prop) (a b : U), P a → P b` with the proof `fun P a b h => h`: Lean's `is_def_eq_unit_like`.
con-leche's rules have no rule that makes `P a` and `P b` equal for two variables. (That they accept no such proof is not proved here.)
-/

namespace BoundedFragment.Eta.Test
open Fragment

/-- `inductive U : Type | u`. -/
def unitSpec : IndSpec where
  name := "U"
  lparams := []
  params := []
  indices := []
  sort := .succ .zero
  ctors := [⟨"U.u", [], []⟩]
  recName := "U.rec"
  large := true
  elim := "v"

abbrev uT : Expr := .const "U" []
/-- `∀ (P : U → Prop) (a b : U), P a → P b`. -/
def statement : Expr := .pi (.pi uT (.sort .zero)) (.pi uT (.pi uT (.pi (.app (.bvar 2) (.bvar 1)) (.app (.bvar 3) (.bvar 1)))))
/-- `fun P a b h => h`. -/
def proof : Expr := .lam (.pi uT (.sort .zero)) (.lam uT (.lam uT (.lam (.app (.bvar 2) (.bvar 1)) (.bvar 0))))

variable [LevelOracle] {E : Env}

section
variable (hU : IsStructure E unitSpec ⟨"U.u", [], []⟩) {Γ : List Expr}
include hU

theorem infer_U : Infer E Γ uT (.sort (.succ .zero)) := .const (ci := unitSpec.indInfo) hU.type rfl

/-- Two members of `U` are equal: the new rule at each of them. -/
theorem members_equal {a b : Expr} (ha : Infer E Γ a uT) (hb : Infer E Γ b uT) : DefEq E Γ a b := by
  have h : ∀ {t : Expr}, Infer E Γ t uT → Red E Γ t (Struct.expand unitSpec ⟨"U.u", [], []⟩ [] [] [] t) := fun ht => by
    refine .etaStruct (us := []) (ss := []) hU rfl rfl rfl rfl ?_ (by simp) (.inl rfl) ht .refl rfl (by simp) (by simp)
    rw [Bool.eq_false_iff]
    intro h
    exact absurd ((LevelOracle.eq_iff _ _).1 h fun _ => 0) (by decide)
  exact DefEq.unitLike (h ha) (h hb) rfl rfl (by simp)

omit hU in
theorem infer_app {i j : Nat} (hi : Γ[i]? = some (.pi uT (.sort .zero))) (hj : Γ[j]? = some uT) : Infer E Γ (.app (.bvar i) (.bvar j)) (.sort .zero) :=
  .app (A := uT) (B := .sort .zero) (.bvar hi) .refl (.bvar hj) .refl

/-- **The check with structure eta accepts it.** -/
theorem accepted (hf : E.find? "t" = none) : ThmOk E "t" ⟨[], statement, .assumed⟩ proof := by
  have hP : ∀ {Γ : List Expr}, Infer E Γ (.pi uT (.sort .zero)) (.sort (.imax (.succ .zero) (.succ .zero))) := .pi (infer_U hU) .refl .sort .refl
  have hT : Infer E [] statement _ := .pi hP .refl (.pi (infer_U hU) .refl (.pi (infer_U hU) .refl (.pi (infer_app rfl rfl) .refl (infer_app rfl rfl) .refl) .refl) .refl) .refl
  refine ⟨rfl, ⟨hf, ⟨_, _, hT, .refl⟩, ⟨proof, _, rfl, .lam hP .refl (.lam (infer_U hU) .refl (.lam (infer_U hU) .refl (.lam (infer_app rfl rfl) .refl (.bvar rfl)))), ?_, by decide⟩, by decide⟩, ⟨_, _, hT, .refl, ?_⟩⟩
  · exact .pi .refl (.pi .refl (.pi .refl (.pi .refl (.app .refl (members_equal hU (.bvar (A := uT) rfl) (.bvar (A := uT) rfl))))))
  · exact (LevelOracle.eq_iff _ _).2 fun φ => by simp [Level.eval, Level.imaxNat]

end

end BoundedFragment.Eta.Test

/-- info: 'BoundedFragment.Eta.etaModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms BoundedFragment.Eta.etaModel
