/- SPDX-License-Identifier: MIT OR Apache-2.0
Part of zf-stages 0.1.0, the package zf-stages/subject/ 0.1.0. -/
import ZfStagesSubject.Shape

/-!
# The shape check refuses what it must

Declarations on which `declsShapeB`, the check `firstSubject_shape` evaluates, says `false`, each beside a twin that
differs in the one respect that matters and is accepted. All by kernel evaluation. The shape says nothing about typing:
these declarations are not checked, only measured; their declared types are placeholders where nothing depends on them.
-/

namespace ZfStagesSubjectTests

open Fragment BoundedFragmentLink

/-! ## The shapes of terms -/

example : ZfStages.Val (.pi (.const "A" []) (.const "B" [])) := by decide +kernel
example : ¬ ZfStages.Val (.pi (.const "A" []) (.bvar 0)) := by decide +kernel
example : ZfStages.Typ (.pi (.const "A" []) (.bvar 0)) := by decide +kernel
example : ¬ ZfStages.Typ (.app (.const "f" []) (.pi (.const "A" []) (.bvar 0))) := by decide +kernel

/-! ## A definition that passes a varying `∀` as an argument -/

/-- `(h : α) → (t : List α) → motive (h :: t)`, under `motive` (variable 0) and `α` (variable 1). -/
def consPi : Expr :=
  .pi (.bvar 1) (.pi (.app (.const "List" [.param "u"]) (.bvar 2))
    (.app (.bvar 2) (.app (.app (.app (.const "List.cons" [.param "u"]) (.bvar 3)) (.bvar 1)) (.bvar 0))))

/-- `(motive : List α → Sort v)`, under `α`. -/
def motiveTy : Expr := .pi (.app (.const "List" [.param "u"]) (.bvar 0)) (.sort (.param "v"))

/-- `fun α motive => id ((h : α) → (t : List α) → motive (h :: t))`: the `∀` is an argument. -/
def passesPi : Decl :=
  .defn "passesPi" ⟨["u", "v"], .sort .zero,
    .defn (.lam (.sort (.succ (.param "u"))) (.lam motiveTy (.app (.const "id" []) consPi)))⟩

/-- The twin: `fun α motive (m : (h : α) → (t : List α) → motive (h :: t)) => id m`; the same `∀`, as a binder's type. -/
def bindsPi : Decl :=
  .defn "bindsPi" ⟨["u", "v"], .sort .zero,
    .defn (.lam (.sort (.succ (.param "u"))) (.lam motiveTy (.lam consPi (.app (.const "id" []) (.bvar 0)))))⟩

example : ZfStages.declsShapeB [passesPi] = false := by decide +kernel
example : ZfStages.declsShapeB [bindsPi] = true := by decide +kernel

/-! ## The family of all products -/

/-- `fun (A : Type) (B : A → Type) => (a : A) → B a`: a value for it needs a universe closed under dependent products. -/
def products : Decl :=
  .defn "products" ⟨[], .pi (.sort (.succ .zero)) (.pi (.pi (.bvar 0) (.sort (.succ .zero))) (.sort (.succ .zero))),
    .defn (.lam (.sort (.succ .zero)) (.lam (.pi (.bvar 0) (.sort (.succ .zero)))
      (.pi (.bvar 1) (.app (.bvar 1) (.bvar 0)))))⟩

/-- The twin: `fun (A B : Type) => A → B`. -/
def arrows : Decl :=
  .defn "arrows" ⟨[], .pi (.sort (.succ .zero)) (.pi (.sort (.succ .zero)) (.sort (.succ .zero))),
    .defn (.lam (.sort (.succ .zero)) (.lam (.sort (.succ .zero)) (.pi (.bvar 1) (.bvar 1))))⟩

example : ZfStages.declsShapeB [products] = false := by decide +kernel
example : ZfStages.declsShapeB [arrows] = true := by decide +kernel

/-! ## Blocks -/

/-- `Nat`, as a specification: accepted. -/
def natSpec : IndSpec :=
  { name := "Nat", lparams := [], params := [], indices := [], sort := .succ .zero,
    ctors := [⟨"zero", [], []⟩, ⟨"succ", [.reflexive [] []], []⟩], recName := "Nat.rec", large := true, elim := "u" }

/-- The dependent pairs `(fst : A) × B fst` over `A : Type` and `B : A → Type`, in the sort `s`. -/
def pairSpec (s : Level) : IndSpec :=
  { name := "Pair", lparams := [], params := [.pi (.bvar 0) (.sort (.succ .zero)), .sort (.succ .zero)],
    indices := [], sort := s,
    ctors := [⟨"mk", [.ordinary (.app (.bvar 1) (.bvar 0)), .ordinary (.bvar 1)], []⟩],
    recName := "Pair.rec", large := false, elim := "u" }

/-- The pairs `A × B` over `A B : Type`: the second field's type does not mention the first field. -/
def prodSpec : IndSpec :=
  { name := "Prod", lparams := [], params := [.sort (.succ .zero), .sort (.succ .zero)],
    indices := [], sort := .succ .zero,
    ctors := [⟨"mk", [.ordinary (.bvar 1), .ordinary (.bvar 1)], []⟩],
    recName := "Prod.rec", large := false, elim := "u" }

example : ZfStages.declsShapeB [.ind natSpec] = true := by decide +kernel
/-- Dependent pairs in `Type` are refused. -/
example : ZfStages.declsShapeB [.ind (pairSpec (.succ .zero))] = false := by decide +kernel
/-- At `Prop`, where size does not matter, the same block is accepted. -/
example : ZfStages.declsShapeB [.ind (pairSpec .zero)] = true := by decide +kernel
/-- The twin in `Type` without the dependency is accepted. -/
example : ZfStages.declsShapeB [.ind prodSpec] = true := by decide +kernel
/-- A hole is refused. -/
example : ZfStages.declsShapeB [.hole "h" [] (.sort .zero)] = false := by decide +kernel

/-! ## The whole subject -/

set_option maxHeartbeats 0 in
/-- The check reads the whole list: the first subject with one refused declaration after it is refused. -/
example : ZfStages.declsShapeB
    ((FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted) ++ [passesPi]) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
/-- What the subject's declarations store is not empty: 399 constants. -/
example : ((FirstSubject.decls.flatMap fun d => ProvedCore.toDecls d .accepted).flatMap Decl.stores).length = 399 := by
  decide +kernel

end ZfStagesSubjectTests
