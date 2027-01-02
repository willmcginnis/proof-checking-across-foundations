/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of finite-tower 0.4.0. A third example.
-/
import FiniteTower.Main

/-!
# Kinds of blocks that the first two examples do not have

An equality with parameters, an index and elimination of a proposition into higher sorts (K), and a type of trees whose field is a function into the type.
Both are accepted within 4 levels, eliminating into `Prop`, `Sort 1` and `Sort 2` (`wider_checks`), and so have a model (`wider_model`).
-/

namespace FiniteTower.Wider
open FiniteTower Fragment TowerLib

/-- `inductive D : Type`, no constructor. -/
def dSpec : IndSpec := { name := "D", lparams := [], params := [], indices := [], sort := num 1, ctors := [], recName := "D.rec", large := true, elim := "u" }
/-- `inductive EqP (A : Type) (a : A) : A → Prop | refl : EqP A a a`. -/
def eqSpec : IndSpec :=
  { name := "EqP", lparams := [], params := [.bvar 0, .sort (num 1)], indices := [.bvar 1], sort := .zero,
    ctors := [⟨"EqP.refl", [], [.bvar 0]⟩], recName := "EqP.rec", large := true, elim := "u" }
/-- `inductive Tree : Type 1 | node (f : D → Tree)`. -/
def treeSpec : IndSpec :=
  { name := "Tree", lparams := [], params := [], indices := [], sort := num 2,
    ctors := [⟨"Tree.node", [.reflexive [.const "D" []] []], []⟩], recName := "Tree.rec", large := true, elim := "u" }

def file : List Decl := [.ind dSpec, .ind eqSpec, .ind treeSpec]
/-- Elimination levels 0, 1, 2 for all three. -/
def els (_ : Name) (k : Nat) : Prop := k ≤ 2


section
variable [LevelOracle]

/-- The number of a level without parameters. -/
def lv : Level → Option Nat
  | .zero => some 0
  | .succ l => (lv l).map (· + 1)
  | _ => none

theorem lv_eval : ∀ {u : Level} {n : Nat}, lv u = some n → ∀ φ, u.eval φ = n
  | .zero, n, h, φ => by cases h; rfl
  | .succ l, n, h, φ => by
    simp only [lv, Option.map_eq_some_iff] at h
    obtain ⟨m, hm, rfl⟩ := h
    simp [Level.eval, lv_eval hm φ]
  | .max _ _, _, h, _ => by cases h
  | .imax _ _, _, h, _ => by cases h
  | .param _, _, h, _ => by cases h

/-- A small inferencer (no reduction, no λ): enough for generated types whose motive is a variable. -/
def ty (E : Env) : List Expr → Expr → Option Expr
  | Γ, .bvar i => (Γ[i]?).map (·.liftN (i + 1))
  | _, .sort u => match lv u with
    | some n => if n + 1 ≤ 4 then some (.sort (num (n + 1))) else none
    | none => none
  | _, .const c ls => match E.find? c with
    | some ci => if ls.length = ci.lparams.length ∧ ls = [] then some (ci.type.instL ci.lparams ls) else none
    | none => none
  | Γ, .app f a => match ty E Γ f, ty E Γ a with
    | some (.pi A B), some A' => if A' = A then some (B.inst a) else none
    | _, _ => none
  | Γ, .pi A B => match ty E Γ A, ty E (A :: Γ) B with
    | some (.sort u), some (.sort v) => match lv u, lv v with
      | some m, some n =>
        if m ≤ 4 then if n = 0 then some (.sort (num 0)) else if max (m + 1) n ≤ 4 then some (.sort (num (max (m + 1) n))) else none else none
      | _, _ => none
    | _, _ => none
  | _, _ => none

theorem num_eval (n : Nat) (φ : Name → Nat) : (num n).eval φ = n := Infer.typing_eval_num ..

theorem ty_sound {E : Env} : ∀ (e : Expr) (Γ : List Expr) (T : Expr), ty E Γ e = some T → Infer 4 (admits els) E Γ e T
  | .bvar i, Γ, T, h => by
    simp only [ty, Option.map_eq_some_iff] at h
    obtain ⟨A, hA, rfl⟩ := h; exact .bvar hA
  | .sort u, Γ, T, h => by
    simp only [ty] at h
    split at h
    · rename_i n hn
      split at h
      · cases h
        exact .sort (fun φ => by rw [lv_eval hn, num_eval]; omega) (fun φ => by rw [num_eval, num_eval]; assumption)
      · cases h
    · cases h
  | .const c ls, Γ, T, h => by
    simp only [ty] at h
    split at h
    · rename_i ci hc
      split at h
      · rename_i hl; cases h; exact .const hc hl.1 (fun φ => .inl (by rw [hl.2]; rfl))
      · cases h
    · cases h
  | .app f a, Γ, T, h => by
    simp only [ty] at h
    split at h
    · rename_i A B A' hf ha
      split at h
      · rename_i he; subst he; cases h; exact .app (ty_sound f Γ _ hf) .refl (ty_sound a Γ _ ha) (.of .refl)
      · cases h
    · cases h
  | .pi A B, Γ, T, h => by
    simp only [ty] at h
    split at h
    · rename_i u v hA hB
      split at h
      · rename_i m n hm hn
        split at h
        · split at h
          · cases h
            refine .pi (ty_sound A Γ _ hA) .refl (ty_sound B _ _ hB) .refl fun φ => ?_
            rw [lv_eval hm, lv_eval hn, num_eval]; omega
          · split at h
            · cases h
              refine .pi (ty_sound A Γ _ hA) .refl (ty_sound B _ _ hB) .refl fun φ => ?_
              rw [lv_eval hm, lv_eval hn, num_eval]; omega
            · cases h
        · cases h
      · cases h
    · cases h
  | .lam _ _, _, _, h => by cases h
  | .letE _ _ _, _, _, h => by cases h

theorem ok {E : Env} {Γ : List Expr} {e : Expr} (h : (ty E Γ e).isSome = true) : ∃ T, Infer 4 (admits els) E Γ e T := by
  obtain ⟨T, h⟩ := Option.isSome_iff_exists.mp h; exact ⟨T, ty_sound _ _ _ h⟩

abbrev E1 := dSpec.install Env.empty
abbrev E2 := eqSpec.install E1

theorem dOk : IndOk 4 (admits els) Env.empty dSpec := by
  refine ⟨rfl, rfl, by decide, fun _ _ => rfl, ?_, ok (by decide), ?_, fun _ _ => by decide, .inr ⟨0, rfl, Nat.zero_le _⟩, ?_⟩
  · simp [IndSpec.Scoped, IndSpec.NestScoped, dSpec, num, Level.paramsIn]
  · intro c hc; cases hc
  · intro vals hl ha
    rcases ha with rfl | ⟨k, rfl, hk⟩
    · cases hl
    change k ≤ 2 at hk
    refine ⟨?_, fun c hc => by cases hc⟩
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    all_goals exact ok (by decide)

theorem eqOk : IndOk 4 (admits els) E1 eqSpec := by
  refine ⟨rfl, rfl, by decide, ?_, ?_, ok (by decide), ?_, fun _ _ => by decide, .inr ⟨0, rfl, Nat.zero_le _⟩, ?_⟩
  · intro m hm
    change m ∈ ["EqP", "EqP.rec", "EqP.refl"] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> rfl
  · refine ⟨?_, ?_, rfl, ?_, by simp [eqSpec], List.nodup_nil, by simp [IndSpec.NestScoped, eqSpec]⟩
    · intro i A h
      match i, h with
      | 0, h => cases h; exact ⟨rfl, by simp [Expr.consts], rfl⟩
      | 1, h => cases h; exact ⟨rfl, by simp [Expr.consts], rfl⟩
    · intro i A h
      match i, h with
      | 0, h => cases h; exact ⟨rfl, by simp [Expr.consts], rfl⟩
    · intro c hc
      cases List.mem_singleton.mp hc
      refine ⟨by simp, by simp, rfl, ?_⟩
      intro e he; cases List.mem_singleton.mp he; exact ⟨rfl, by simp [Expr.consts], rfl⟩
  · intro c hc
    cases List.mem_singleton.mp hc
    exact ⟨⟨_, num 0, ty_sound _ _ (.sort (num 0)) (by decide), .refl⟩, by simp [IndSpec.fieldCtx], by simp⟩
  · intro vals hl ha
    rcases ha with rfl | ⟨k, rfl, hk⟩
    · cases hl
    change k ≤ 2 at hk
    refine ⟨?_, fun c hc => ?_⟩
    · obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      all_goals exact ok (by decide)
    · cases List.mem_singleton.mp hc
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      all_goals exact ok (by decide)

theorem treeOk : IndOk 4 (admits els) E2 treeSpec := by
  have hpos : treeSpec.NeverProp := (LevelOracle.le_iff _ _).2 fun _ => by simp [treeSpec, num, Level.eval]
  refine ⟨rfl, rfl, by decide, ?_, ?_, ok (by decide), ?_, fun _ h => absurd hpos h, .inr ⟨0, rfl, Nat.zero_le _⟩, ?_⟩
  · intro m hm
    change m ∈ ["Tree", "Tree.rec", "Tree.node"] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> rfl
  · refine ⟨by simp [treeSpec], by simp [treeSpec], rfl, ?_, by simp [treeSpec], List.nodup_nil, by simp [IndSpec.NestScoped, treeSpec]⟩
    intro c hc
    cases List.mem_singleton.mp hc
    refine ⟨?_, ?_, rfl, by simp⟩
    · intro i f h
      match i, h with
      | 0, h =>
        cases h
        refine ⟨?_, rfl, by simp⟩
        intro t A h
        match t, h with
        | 0, h => cases h; exact ⟨rfl, by intro c hc; simp [Expr.consts] at hc; subst hc; rfl, rfl⟩
    · intro i f h
      match i, h with
      | 0, h => cases h; intro i f h; simp at h
  · intro c hc
    cases List.mem_singleton.mp hc
    refine ⟨⟨_, num 3, ty_sound _ _ (.sort (num 3)) (by decide), .refl⟩, ?_, ?_⟩
    · intro i A h
      match i, h with
      | 0, h =>
        cases h
        exact ⟨_, num 2, ty_sound _ _ (.sort (num 2)) (by decide), .refl, .inr ((LevelOracle.le_iff _ _).2 fun _ => Nat.le_refl _), fun _ h => absurd hpos h⟩
    · intro i tele es h
      match i, h with
      | 0, h =>
        cases h
        intro t A h
        match t, h with
        | 0, h => cases h; exact ⟨_, num 1, ty_sound _ _ (.sort (num 1)) (by decide), .refl, .inr fun φ => by simp [treeSpec, num, Level.eval]⟩
  · intro vals hl ha
    rcases ha with rfl | ⟨k, rfl, hk⟩
    · cases hl
    change k ≤ 2 at hk
    refine ⟨?_, fun c hc => ?_⟩
    · obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      all_goals exact ok (by decide)
    · cases List.mem_singleton.mp hc
      obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      all_goals exact ok (by decide)

/-- A block with parameters, an index and K, and one with a function-valued recursive field, are accepted within 4 levels, eliminating up to `Type 1`. -/
theorem wider_checks : TowerChecks 4 els file := .cons dOk (.cons eqOk (.cons treeOk .nil))

/-- And so the file has a model. -/
theorem wider_model : letI := towerIndLib 4 (by decide)
    ∃ M : Name → List Nat → Tower.V 4, IsModel (Tower.V 4) (admits els) M (constantsOf file) := tower_model (by decide) wider_checks
end

end FiniteTower.Wider
