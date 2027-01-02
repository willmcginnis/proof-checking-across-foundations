/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of finite-tower 0.4.0. A check, not part of the library: what the rules refuse, and one file that they accept and con-leche's refuse.
-/
import FiniteTower.Main

namespace FiniteTower.Refused
open FiniteTower Fragment TowerLib

section
variable [LevelOracle]

theorem red_sort {N : Nat} {adm : Name → List Nat → Prop} {E : Env} {Γ : List Expr} {u : Level} {e : Expr}
    (h : Red N adm E Γ (.sort u) e) : e = .sort u := by
  have spine (f : Expr) (args : List Expr) (hne : f ≠ .sort u) : f.mkAppN args ≠ .sort u := by
    induction args generalizing f with
    | nil => exact hne
    | cons a args ih => exact ih (.app f a) (by intro he; cases he)
  suffices Expr.sort u = .sort u → e = .sort u from this rfl
  apply Red.recOn h
    (motive_1 := fun _ a b _ => a = .sort u → b = .sort u) (motive_2 := fun _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ => True) (motive_4 := fun _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ => True) (motive_6 := fun _ _ _ _ => True)
    (refl := fun he => he) (trans := fun _ _ l r he => r (l he))
  all_goals
    intros
    first
    | exact True.intro
    | rename_i he; cases he
    | rename_i he; exact absurd he (spine _ _ (by intro hc; cases hc))

/-- No list that contains a theorem `∀ p : Prop, p` is accepted, at any N (0 included, by `nothing_within_zero`), whatever stands beside it. -/
theorem every_proposition_refused {N : Nat} (hN : N ≠ 0) (elims : Name → Nat → Prop) (pre post : List Decl) (c : Name) (v : Expr) :
    ¬ TowerChecks N elims (pre ++ .thm c ⟨[], .pi (.sort .zero) (.bvar 0), .assumed⟩ v :: post) := fun h =>
  not_every_proposition hN h c ⟨[], .pi (.sort .zero) (.bvar 0), .assumed⟩ v (by simp) rfl

/-- `N ≠ 0` hides nothing: within 0 levels only the empty list passes. -/
theorem no_infer_zero {adm : Name → List Nat → Prop} : ∀ (e T : Expr), ¬ Infer 0 adm Env.empty [] e T
  | .bvar i, T, h => by cases h with | bvar h => simp at h
  | .sort u, T, h => by
    cases h with
    | sort a b => have := a (fun _ => 0); have := b (fun _ => 0); simp [num, Level.eval] at this; omega
  | .const c ls, T, h => by cases h with | const h => simp at h
  | .app f a, T, h => by cases h with | app h => exact no_infer_zero f _ h
  | .lam A b, T, h => by cases h with | lam h => exact no_infer_zero A _ h
  | .pi A b, T, h => by cases h with | pi h => exact no_infer_zero A _ h
  | .letE A v b, T, h => by cases h with | letE h => exact no_infer_zero A _ h

theorem nothing_within_zero {elims : Name → Nat → Prop} : ∀ ds, TowerChecks 0 elims ds → ds = []
  | [], _ => rfl
  | d :: ds, h => by
    cases h with
    | cons hd _ =>
      cases d with
      | defn c ci => obtain ⟨_, _, ⟨_, _, h, _⟩, _⟩ := hd; exact (no_infer_zero _ _ h).elim
      | thm c ci v => obtain ⟨_, ⟨_, _, ⟨_, _, h, _⟩, _⟩, _⟩ := hd; exact (no_infer_zero _ _ h).elim
      | ind S => obtain ⟨_, _, _, _, _, ⟨_, h⟩, _⟩ := hd; exact (no_infer_zero _ _ h).elim
      | hole => exact hd.elim

/-- `inductive Bad : Type | mk (f : Bad → Prop)`. -/
def badSpec : IndSpec :=
  { name := "Bad", lparams := [], params := [], indices := [], sort := num 1,
    ctors := [⟨"Bad.mk", [.ordinary (.pi (.const "Bad" []) (.sort .zero))], []⟩], recName := "Bad.rec", large := true, elim := "u" }

/-- A block that breaks positivity is refused, in every environment and at every N. -/
theorem not_positive_refused {N : Nat} {adm : Name → List Nat → Prop} (E : Env) : ¬ IndOk N adm E badSpec := by
  rintro ⟨_, _, _, hf, hs, _⟩
  have h0 : E.find? "Bad" = none := hf "Bad" (by simp [badSpec])
  have h := (hs.2.2.2.1 _ (List.mem_singleton.mpr rfl)).1 0 _ rfl
  have := h.2.1 "Bad" (by simp [Expr.consts])
  rw [h0] at this; cases this

/-- `inductive Box : Type | mk (A : Type)`: a field above the type's own sort. -/
def boxSpec : IndSpec :=
  { name := "Box", lparams := [], params := [], indices := [], sort := num 1,
    ctors := [⟨"Box.mk", [.ordinary (.sort (num 1))], []⟩], recName := "Box.rec", large := true, elim := "u" }

/-- Refused at every N. -/
theorem high_field_refused {N : Nat} {adm : Name → List Nat → Prop} (E : Env) : ¬ IndOk N adm E boxSpec := by
  rintro ⟨_, _, _, _, _, _, hc, _⟩
  obtain ⟨_, hfld, _⟩ := hc _ (List.mem_singleton.mpr rfl)
  obtain ⟨s, v, hi, hr, hb, _⟩ := hfld 0 (.sort (num 1)) rfl
  cases hi with
  | sort lt _ =>
    cases red_sort hr
    have l := lt (fun _ => 0)
    rcases hb with h | h
    · have := (LevelOracle.eq_iff _ _).1 h (fun _ => 0); simp [boxSpec, num, Level.eval] at this
    · have := (LevelOracle.le_iff _ _).1 h (fun _ => 0); simp [boxSpec, num, Level.eval] at this l; omega

/-- `inductive W : Type | sup (f : D → W)` over a type `D : Type` of the same sort. -/
def wSpec : IndSpec :=
  { name := "W", lparams := [], params := [], indices := [], sort := num 1,
    ctors := [⟨"W.sup", [.reflexive [.const "D" []] []], []⟩], recName := "W.rec", large := true, elim := "u" }

/-- The strict level limit for a function-valued recursive field: refused at every N (Lean and con-leche accept such a block). -/
theorem wide_branching_refused {N : Nat} {adm : Name → List Nat → Prop} (E : Env) (k : ConstKind) (hD : E.find? "D" = some ⟨[], .sort (num 1), k⟩) :
    ¬ IndOk N adm E wSpec := by
  rintro ⟨_, _, _, _, _, _, hc, _⟩
  obtain ⟨_, _, ht⟩ := hc _ (List.mem_singleton.mpr rfl)
  obtain ⟨s, w, hi, hr, hb⟩ := ht 0 _ _ rfl 0 (.const "D" []) rfl
  cases hi with
  | const hf _ _ =>
    have : (wSpec.envInd E).find? "D" = some ⟨[], .sort (num 1), k⟩ := by
      rw [IndSpec.envInd, Env.find?_add]; simpa [wSpec] using hD
    rw [this] at hf; cases hf
    cases red_sort hr
    rcases hb with h | h
    · have := (LevelOracle.eq_iff _ _).1 h (fun _ => 0); simp [wSpec, num, Level.eval] at this
    · have := h (fun _ => 0); simp [wSpec, num, Level.eval, Level.subst] at this

/-- `def X : Type 1 := Prop`. -/
def highProp : List Decl := [.defn "X" ⟨[], .sort (num 2), .defn (.sort .zero)⟩]

/-- These rules accept a file that con-leche's own rules refuse: cumulativity, `SubTy`. -/
theorem high_prop_accepted : TowerChecks 3 (fun _ _ => False) highProp :=
  .cons ⟨rfl, rfl, ⟨_, _, .sort (w := num 3) (fun _ => Nat.lt_succ_self 2) (fun _ => Nat.le_refl _), .refl⟩,
    ⟨_, _, rfl, .sort (w := num 2) (fun _ => by simp [num, Level.eval]) (fun _ => by simp [num, Level.eval]), .of .refl, rfl⟩, rfl⟩ .nil

theorem lred_sort {E : Env} {Γ : List Expr} {u : Level} {e : Expr} (h : Fragment.Red E Γ (.sort u) e) : e = .sort u := by
  have spine (f : Expr) (args : List Expr) (hne : f ≠ .sort u) : f.mkAppN args ≠ .sort u := by
    induction args generalizing f with
    | nil => exact hne
    | cons a args ih => exact ih (.app f a) (by intro he; cases he)
  suffices Expr.sort u = .sort u → e = .sort u from this rfl
  apply Fragment.Red.recOn h
    (motive_1 := fun _ a b _ => a = .sort u → b = .sort u) (motive_2 := fun _ _ _ _ => True)
    (motive_3 := fun _ _ _ _ => True) (motive_4 := fun _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ => True)
    (refl := fun he => he) (trans := fun _ _ l r he => r (l he))
  all_goals
    intros
    first
    | exact True.intro
    | rename_i he; cases he
    | rename_i he; exact absurd he (spine _ _ (by intro hc; cases hc))

theorem ldefeq_sort {E : Env} {Γ : List Expr} {a b : Expr} (h : Fragment.DefEq E Γ a b) :
    ∀ u v, a = .sort u → b = .sort v → u.eval (fun _ => 0) = v.eval (fun _ => 0) := by
  apply Fragment.DefEq.recOn h
    (motive_1 := fun _ _ _ _ => True)
    (motive_2 := fun _ a b _ => ∀ u v, a = .sort u → b = .sort v → u.eval (fun _ => 0) = v.eval (fun _ => 0))
    (motive_3 := fun _ a b _ => ∀ u v, a = .sort u → b = .sort v → u.eval (fun _ => 0) = v.eval (fun _ => 0))
    (motive_4 := fun _ _ _ _ _ => True)
    (motive_5 := fun _ _ _ _ => True)
  case redL => intro _ _ _ _ hr _ _ ih u v h1 h2; subst h1; exact ih u v (lred_sort hr) h2
  case symm => intro _ _ _ _ ih u v h1 h2; exact (ih v u h2 h1).symm
  case sort => intro _ _ _ hq u v h1 h2; cases h1; cases h2; exact (LevelOracle.eq_iff _ _).1 hq _
  case proofIrrel =>
    intro _ a ta tta b tb ttb u' v' ha hta hr hz _ _ _ _ _ _ _ _ _ _ u v h1 h2
    subst h1; cases ha; cases hta; cases lred_sort hr
    have := (LevelOracle.eq_iff _ _).1 hz (fun _ => 0); simp [Level.eval] at this
  all_goals
    intros
    first
    | exact True.intro
    | (rename_i h1 h2; first | (cases h1; done) | (cases h2; done) | (subst h1; cases h2; rfl))
    | (rename_i ih u v h1 h2; exact ih u v h1 h2)

/-- con-leche's rules refuse it. So neither kind of yes implies the other: `high_refused` in `ExampleFirst.lean` is the other direction, within 3 levels. -/
theorem high_prop_refused_by_con_leche : ¬ Fragment.Checks Env.empty highProp := by
  intro h
  cases h with
  | cons h _ =>
    obtain ⟨_, _, ⟨v, T, hk, hi, hd, _⟩, _⟩ := h
    cases hk; cases hi
    have := ldefeq_sort hd _ _ rfl rfl
    simp [num, Level.eval] at this
end

#print axioms every_proposition_refused
#print axioms nothing_within_zero
#print axioms not_positive_refused
#print axioms high_field_refused
#print axioms wide_branching_refused
#print axioms high_prop_accepted
#print axioms high_prop_refused_by_con_leche

end FiniteTower.Refused
