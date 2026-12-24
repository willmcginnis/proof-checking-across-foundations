/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: `propextTy`, `iffSpec` and `eqSpec` restate the statement of `propext` and the types `Iff` and `Eq` of Lean's own library, Apache-2.0. The rest is ours.) Part of bounded-fragment 0.3.0. New: what "Lean's own" means for an axiom, written out as syntax. It imports only the
unchanged fragment (no set theory).
-/
import Fragment.Compare

/-!
# Lean's own axioms, written out

con-leche's fragment stores a constant that has a type and no value (`ConstKind.assumed`), but its check of a list of declarations
(`Checks`) accepts no such declaration on its own. Lean's kernel takes any axiom at its word. Between the two is `Given` (`Given.lean`): it says which
constants may be stored **without a proof**, in which environment. What it needs of `propext` is written out here: the statement, and the two inductive
types it speaks of. That a type is Lean's means that it is stored as Lean declares it (`StoredBlock`): not a type of that name, but that specification,
with its constructors and its recursor. The names of its level parameters are free, since they mean nothing. `Classical.choice` and `Nonempty` are
in `Choice/Decls.lean`, the quotient constants in `Quot/Decls.lean`.
-/

namespace BoundedFragment
open Fragment

/-- `Prop`. -/
abbrev P0 : Expr := .sort .zero

/-- `Iff a b`. -/
abbrev iffE (a b : Expr) : Expr := .app (.app (.const "Iff" []) a) b

/-- `@Eq.{u} α a b`. -/
abbrev eqE (u : Level) (α a b : Expr) : Expr := .app (.app (.app (.const "Eq" [u]) α) a) b

/-- **The statement of Lean's `propext`**: `∀ {a b : Prop}, (a ↔ b) → a = b`. -/
def propextTy : Expr :=
  .pi P0 (.pi P0 (.pi (iffE (.bvar 1) (.bvar 0)) (eqE (.succ .zero) P0 (.bvar 2) (.bvar 1))))

/-- **Lean's `Iff`**: `inductive Iff (a b : Prop) : Prop | intro (mp : a → b) (mpr : b → a)`, whose recursor eliminates into every
`Sort e`. (Parameters and fields are listed last first, as in con-leche's contexts.) -/
def iffSpec (e : Name) : IndSpec where
  name := "Iff"
  lparams := []
  params := [P0, P0]
  indices := []
  sort := .zero
  ctors := [⟨"Iff.intro", [.ordinary (.pi (.bvar 1) (.bvar 3)), .ordinary (.pi (.bvar 1) (.bvar 1))], []⟩]
  recName := "Iff.rec"
  large := true
  elim := e

/-- **Lean's `Eq`**: `inductive Eq {α : Sort u} (a : α) : α → Prop | refl : Eq a a`, whose recursor eliminates into every `Sort e`. -/
def eqSpec (u e : Name) : IndSpec where
  name := "Eq"
  lparams := [u]
  params := [.bvar 0, .sort (.param u)]
  indices := [.bvar 1]
  sort := .zero
  ctors := [⟨"Eq.refl", [], [.bvar 0]⟩]
  recName := "Eq.rec"
  large := true
  elim := e

/-- **The inductive type `S` is stored in `E`, whole**: its type former, every constructor and its recursor (with its rules), each as
con-leche generates it from the specification `S`. -/
def StoredBlock (E : Env) (S : IndSpec) : Prop :=
  E.find? S.name = some S.indInfo ∧ (∀ c ∈ S.ctors, E.find? c.name = some (S.ctorInfo c)) ∧ E.find? S.recName = some S.recInfo

instance (E : Env) (S : IndSpec) : Decidable (StoredBlock E S) := by unfold StoredBlock; infer_instance

/-- **Lean's `Iff` is stored in `E`**, whole; its elimination level may have any name. -/
def LeansIff (E : Env) : Prop := ∃ e, StoredBlock E (iffSpec e)

/-- **Lean's `Eq` is stored in `E`**, whole; its two levels, its own and its recursor's, may have any two names, but not the same: with one name
for both, `Eq.rec` would be another constant. (con-leche's check of a block refuses that too.) -/
def LeansEq (E : Env) : Prop := ∃ u e, e ≠ u ∧ StoredBlock E (eqSpec u e)

/-- The elimination level's name a stored block has (any name, if none is stored). -/
def elimOf (E : Env) (n : Name) : Name :=
  match E.find? n with
  | some ⟨_, _, .induct _ _ _ S⟩ => S.elim
  | _ => ""

/-- The first level parameter's name a stored constant has (any name, if it has none). -/
def firstLParam (E : Env) (n : Name) : Name := ((E.find? n).bind (·.lparams.head?)).getD ""

/-- Is Lean's `Iff` stored? The name of its elimination level is read off what is stored. -/
def leansIffB (E : Env) : Bool := decide (StoredBlock E (iffSpec (elimOf E "Iff")))

/-- Is Lean's `Eq` stored? The two names of its levels are read off what is stored. -/
def leansEqB (E : Env) : Bool :=
  decide (elimOf E "Eq" ≠ firstLParam E "Eq") && decide (StoredBlock E (eqSpec (firstLParam E "Eq") (elimOf E "Eq")))

theorem leansIffB_iff {E : Env} : leansIffB E = true ↔ LeansIff E := by
  unfold leansIffB
  rw [decide_eq_true_eq]
  refine ⟨fun h => ⟨_, h⟩, ?_⟩
  rintro ⟨e, h⟩
  have h1 : elimOf E "Iff" = e := by simp only [elimOf, show E.find? "Iff" = _ from h.1]; rfl
  rwa [h1]

theorem leansEqB_iff {E : Env} : leansEqB E = true ↔ LeansEq E := by
  unfold leansEqB
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  refine ⟨fun h => ⟨_, _, h⟩, ?_⟩
  rintro ⟨u, e, hne, h⟩
  have h1 : elimOf E "Eq" = e := by simp only [elimOf, show E.find? "Eq" = _ from h.1]; rfl
  have h2 : firstLParam E "Eq" = u := by simp only [firstLParam, show E.find? "Eq" = _ from h.1]; rfl
  rw [h1, h2]
  exact ⟨hne, h⟩

/-- `propext`, as stored. -/
def propextCI : ConstInfo := ⟨[], propextTy, .assumed⟩

/-- The statement of `propext` speaks of what is stored. -/
theorem propextCI_scoped {E : Env} (h2 : LeansIff E) (h3 : LeansEq E) : Expr.Scoped E propextCI.lparams 0 propextCI.type := by
  obtain ⟨_, h2⟩ := h2
  obtain ⟨_, _, _, h3⟩ := h3
  refine ⟨rfl, ?_, rfl⟩
  intro c hc
  have h4 : (E.find? "Iff").isSome := by rw [show E.find? "Iff" = _ from h2.1]; rfl
  have h5 : (E.find? "Eq").isSome := by rw [show E.find? "Eq" = _ from h3.1]; rfl
  simp only [propextCI, propextTy, P0, iffE, eqE, Expr.consts, List.nil_append, List.append_nil, List.mem_append, List.mem_singleton] at hc
  rcases hc with rfl | rfl
  · exact h4
  · exact h5

section
variable [LevelOracle] {E : Env}

theorem infer_app_of {Γ : List Expr} {f a A B R : Expr} (hf : Infer E Γ f (.pi A B)) (ha : Infer E Γ a A) (hR : R = B.inst a) :
    Infer E Γ (.app f a) R := hR ▸ .app hf .refl ha .refl

/-- The statement of `propext` is a proposition, by con-leche's rules. -/
theorem infer_propextTy {e u e' : Name} (hI : StoredBlock E (iffSpec e)) (hQ : StoredBlock E (eqSpec u e')) :
    ∃ v, Infer E [] propextTy (.sort v) := by
  have h1 : ∀ Γ : List Expr, Infer E Γ (.const "Iff" []) (.pi P0 (.pi P0 P0)) := fun Γ => .const (ls := []) hI.1 rfl
  have h2 : ∀ Γ : List Expr, Infer E Γ (.const "Eq" [.succ .zero]) (.pi (.sort (.succ .zero)) (.pi (.bvar 0) (.pi (.bvar 1) P0))) := by
    intro Γ
    have h := Infer.const (Γ := Γ) (ls := [.succ .zero]) hQ.1 rfl
    simpa [IndSpec.indInfo, IndSpec.indType, eqSpec, Expr.mkPis, Level.subst, Level.lookupLevel] using h
  have hiff : Infer E [P0, P0] (iffE (.bvar 1) (.bvar 0)) P0 :=
    infer_app_of (infer_app_of (h1 _) (.bvar (A := P0) rfl) rfl) (.bvar (A := P0) rfl) rfl
  have heq : Infer E [iffE (.bvar 1) (.bvar 0), P0, P0] (eqE (.succ .zero) P0 (.bvar 2) (.bvar 1)) P0 :=
    infer_app_of (infer_app_of (infer_app_of (h2 _) .sort rfl) (.bvar (A := P0) rfl) rfl) (.bvar (A := P0) rfl) rfl
  exact ⟨_, .pi .sort .refl (.pi .sort .refl (.pi hiff .refl heq .refl) .refl) .refl⟩

end

end BoundedFragment
