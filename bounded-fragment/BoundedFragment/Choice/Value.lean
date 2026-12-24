/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment 0.3.0. New (not a copy).
-/
import BoundedFragment.Axioms.Layer
import BoundedFragment.Quot.Model
import BoundedFragment.Choice.Decls

/-!
# `Classical.choice` in the bounded model

Its set at the level value `n` is the function that takes a set `A` in `Sort n` and a member of `Nonempty A` to a member of `A`, picked by the choice
of the logic this proof is made in (`choiceS`).

* `nonempty_inhabited`: in every model of an environment that stores Lean's `Nonempty`, `Nonempty A` has a member only if `A` has one. It is read off
  the types of the three stored constants (the recursor at the motive "`A` has a member");
* `choice_ok`: so the set is a member of the statement of `Classical.choice`;
* `choice_step`: a model extends by the axiom. Same shape as `quot_step` and `sound_step`.

**At which level values**: at every `n` at which the axiom is covered; a covered use has `n` below the bound (`choice_levels`), and every `n` below the
bound can be covered (`BoundedFragmentTests/ChoicePins.lean`). `n = 0`, choice from a proposition, is among them.
-/

namespace BoundedFragment
open Fragment
open BoundedFragment.SetLib

universe u

section Sets
variable {V : Type u} [SetLib V]

open Classical in
/-- A member of `A`, if it has one. -/
noncomputable def chosen (A : V) : V := if h : ∃ a, a ∈ˢ A then h.choose else pt

theorem chosen_mem {A : V} (h : ∃ a, a ∈ˢ A) : chosen A ∈ˢ A := by
  unfold chosen
  rw [dite_eq_left h]
  exact h.choose_spec

/-- **The set of `Classical.choice`**, for `N` the sets of `Nonempty`. -/
noncomputable def choiceS (N : List Nat → V) : List Nat → V
  | [n] => lamV (typeU n) fun A => lamV (app (N [n]) A) fun _ => chosen A
  | _ => pt

/-- **What is used of `Nonempty`** at the level value `n`. -/
structure NonemptySem (N : V) (n : Nat) : Prop where
  ty : N ∈ˢ piV (typeU n) fun _ => typeU 0
  inh : ∀ A, A ∈ˢ typeU n → ∀ t, t ∈ˢ app N A → ∃ a, a ∈ˢ A

/-- **`Classical.choice`** is a member of its type. -/
theorem choice_ok {M : Name → List Nat → V} {φ : Name → Nat} {ρ : Nat → V} {l : Level}
    (hN : NonemptySem (M "Nonempty" [l.eval φ]) (l.eval φ)) (hb : l.eval φ ≤ bound (V := V)) :
    TyOk M φ ρ (choiceTy l) ∧ choiceS (M "Nonempty") [l.eval φ] ∈ˢ interp M φ ρ (choiceTy l) := by
  constructor
  · refine .pi (.sort hb) fun A hA => .pi ⟨?_, .inl (mem_typeU_zero.1 (app_mem_piV hN.ty hA))⟩ fun _ _ => .bvar (IsTy_of_mem_typeU hA)
    exact wd_app (f := .const "Nonempty" [l]) (a := .bvar 0) trivial trivial hN.ty (IsTy_typeU _ hb) hA
  · exact lamV_mem (fun A hA => lamV_mem (fun t ht => chosen_mem (hN.inh A hA t ht)) fun _ _ => IsTy_of_mem_typeU hA) fun _ _ => IsTy_piV

end Sets

section Steps
variable {V : Type u} [IndLib V] {adm : Name → List Nat → Prop}

/-- Wherever `Nonempty` is covered, its constructor and its recursor are. -/
def NonemptyAdm (adm : Name → List Nat → Prop) : Prop := ∀ n, adm "Nonempty" [n] → adm "Nonempty.intro" [n] ∧ adm "Nonempty.rec" [n]

/-- **Lean's `Nonempty A` has a member only if `A` has one**, in every model, read off the types of its three constants. -/
theorem nonempty_inhabited {E : Env} (m : EnvModel V adm E) (hN : LeansNonempty E) (ha : NonemptyAdm adm) {n : Nat} (hn : adm "Nonempty" [n]) :
    NonemptySem (m.M "Nonempty" [n]) n := by
  obtain ⟨u, e, h₁, h₂, h₃⟩ := hN
  replace h₂ := h₂ _ (List.mem_singleton_self _)
  obtain ⟨a₂, a₃⟩ := ha n hn
  obtain ⟨e₁, e₂, e₃⟩ := nonemptySpec_types u e
  have t₁ := (m.modelOf_mem h₁ [n] rfl hn).1
  have t₂ := (m.modelOf_mem h₂ [n] rfl a₂).1
  have t₃ := (m.modelOf_mem h₃ [n] rfl a₃).1
  rw [e₁] at t₁
  rw [e₂] at t₂
  rw [e₃] at t₃
  have v : ∀ p : Name, valOf [p] [n] p = n := fun p => by simp [valOf]
  have p₁ : (nonemptySpec u e).indInfo.lparams = [u] := rfl
  have p₂ : ((nonemptySpec u e).ctorInfo ⟨"Nonempty.intro", [.ordinary (.bvar 0)], []⟩).lparams = [u] := rfl
  have p₃ : (nonemptySpec u e).recInfo.lparams = [u] := rfl
  simp only [interp_pi, interp_app, interp_const, interp_sort, interp_bvar, cons, List.map_cons, List.map_nil, Level.eval_param,
    Level.eval_zero, p₁, p₂, p₃, v] at t₁ t₂ t₃
  refine ⟨t₁, fun A hA t ht => ?_⟩
  have hin : ∀ a, a ∈ˢ A → app (app (m.M "Nonempty.intro" [n]) A) a ∈ˢ app (m.M "Nonempty" [n]) A := by
    intro a h
    have i₁ := app_mem_piV t₂ hA
    exact app_mem_piV i₁ h
  -- the recursor at the motive "`A` has a member"
  have hmot : lamV (app (m.M "Nonempty" [n]) A) (fun _ => truthVal (∃ a, a ∈ˢ A)) ∈ˢ piV (app (m.M "Nonempty" [n]) A) fun _ => (typeU 0 : V) :=
    lamV_mem (fun _ _ => mem_typeU_zero.2 (truthVal_mem_univ_zero _)) fun _ _ => IsTy_typeU 0 (Nat.zero_le _)
  have s₀ := app_mem_piV t₃ hA
  have s₁ := app_mem_piV s₀ hmot
  have s₂ := app_mem_piV s₁ (a := pt) (pt_mem_piV_of fun a h => by
    rw [app_lamV (hin a h)]
    exact ⟨.inl (truthVal_mem_univ_zero _), pt_mem_truthVal ⟨a, h⟩⟩)
  have s₃ := app_mem_piV s₂ ht
  simp only [app_lamV ht] at s₃
  exact of_mem_truthVal s₃

/-- A covered use of `Classical.choice` has its level value below the bound, and `Nonempty` is covered there. -/
theorem choice_levels {N : Nat} (h : CIBelow adm N "Classical.choice" choiceCI) {n : Nat} (hn : adm "Classical.choice" [n]) :
    n < N ∧ adm "Nonempty" [n] := by
  have h1 := (h (fun _ => 0) [.ofNat n] rfl (by simpa [Level.eval_ofNat] using hn)).1
  rw [show choiceCI.type.instL choiceCI.lparams [.ofNat n] = choiceTy (.ofNat n) from rfl] at h1
  simp only [choiceTy, below_pi, below_app, below_sort, below_const, List.map_cons, List.map_nil, Level.eval_ofNat] at h1
  exact ⟨h1.1, h1.2.1.1⟩

/-- **`Classical.choice` has a model**: a model of an environment that stores Lean's `Nonempty` extends by the axiom, with the set above at every level
value it is covered at. -/
theorem choice_step {E : Env} (hs : Env.Scoped E) (hN : LeansNonempty E) (ha : NonemptyAdm adm) (hfresh : E.find? "Classical.choice" = none)
    (hlev : CIBelow adm (SetLib.bound (V := V)) "Classical.choice" choiceCI) (m : BlockModel V adm E) (hh : Holds adm E m.M) :
    ∃ m' : BlockModel V adm (E.add "Classical.choice" choiceCI), AgreeOn E m.M m'.M ∧ Env.Scoped (E.add "Classical.choice" choiceCI) ∧
      Holds adm (E.add "Classical.choice" choiceCI) m'.M ∧ ∀ ls, m'.M "Classical.choice" ls = choiceS (m.M "Nonempty") ls := by
  have hsome : (E.find? "Nonempty").isSome := by obtain ⟨u, e, h, -⟩ := hN; rw [show E.find? "Nonempty" = _ from h]; rfl
  obtain ⟨m', h1, h2, h3, h4⟩ := step_const (c := "Classical.choice") (ci := choiceCI) hs m hh hfresh
    (scoped_of ["Nonempty"] ⟨rfl, rfl, rfl⟩ (by simpa using hsome))
    (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) (fun _ h => by cases h) (choiceS (m.M "Nonempty"))
    (fun φ ρ ls hls hadm => by
      match ls, hls with
      | [l], _ =>
        obtain ⟨h1, h2⟩ := choice_levels hlev hadm
        exact choice_ok (nonempty_inhabited m.toEnvModel hN ha h2) (Nat.le_of_lt h1))
    (fun _ h => by cases h) (fun _ _ _ _ _ _ _ _ h => by cases h)
  exact ⟨m', h1, h3, h4, h2⟩

end Steps

end BoundedFragment
