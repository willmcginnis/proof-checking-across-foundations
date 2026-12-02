/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.1.0 (2026-11-29); blocks as `Decl.ind` (2026-11-30).
-/
import ProvedCore.Check
import Fragment.Compare
import Fragment.Main

/-!
# End to end, through the fragment's own theorems

* `run_model`: when the run accepts every declaration (so it stores no
  hole), the fragment declarations it stands for `Checks` from the empty
  environment, and the fragment's `model_exists` gives them a model in
  every set theory `V` with the fragment's libraries (`IndLib V`); and
  every inductive block of the input is stored as `Decl.ind` of the
  specification read off its records, which match the generated ones
  (`run_blocks_faithful`).
* `run_model_solution`: with holes (blocks and declarations whose
  check was declined), the fragment's comparison theorem
  (`solution_model_exists`, `Compare.lean`): if some list of
  declarations the fragment `Checks` (a "solution", for example the same
  file with its inductive blocks checked) justifies every hole, the
  run's declarations have a model.

Both are conditional on a `V` with `[IndLib V]`. Neither con-leche's
fragment at the pinned commit nor this development supplies an instance:
until one is given they say nothing about any particular set theory.
-/

namespace ProvedCore

open Fragment SetLib IndLib

universe w

/-- A level oracle exists (classically). The core consults none, so its
judgements hold at this one as at every other. -/
@[instance_reducible] noncomputable def classicalOracle : LevelOracle where
  le a b := @decide (∀ φ : Name → Nat, Level.eval φ a ≤ Level.eval φ b) (Classical.propDecidable _)
  eq a b := @decide (∀ φ : Name → Nat, Level.eval φ a = Level.eval φ b) (Classical.propDecidable _)
  le_iff a b := by simp
  eq_iff a b := by simp

section

variable [LevelOracle]

/-- A hole with a justification is what the fragment's challenge check
accepts (`ChallengeChecks.hole`). -/
theorem ChecksH.toChallenge {ES EC E : Env} {ds : List Decl} (hc : ChecksH E ds)
    (hj : ∀ c ps T, Decl.hole c ps T ∈ ds → Justified EC ES c) : ChallengeChecks ES EC E ds := by
  revert hj
  induction hc with
  | nil => intro _; exact .nil
  | @cons E d ds h1 _ ih =>
    intro hj
    have ih' := ih fun c ps T hm => hj c ps T (List.mem_cons_of_mem _ hm)
    cases d with
    | defn _ _ => exact .cons h1 ih'
    | thm _ _ _ => exact .cons h1 ih'
    | ind _ => exact .cons h1 ih'
    | hole c ps T => exact .hole h1.1 h1.2 (hj c ps T (List.mem_cons_self ..)) ih'

end

/-- An accepted item stands for no hole. -/
theorem fragDecls_no_hole {st : St} (h : ∀ it ∈ st.items, it.outcome = .accepted) :
    ∀ c ps T, Decl.hole c ps T ∉ st.fragDecls := by
  intro c ps T hm
  unfold St.fragDecls at hm
  obtain ⟨it, hit, hm⟩ := List.mem_flatMap.mp hm
  unfold itemDecls at hm
  rw [h it hit] at hm
  cases hs : it.src with
  | defn _ _ => rw [hs] at hm; simp [toDecls] at hm
  | thm _ _ => rw [hs] at hm; simp [toDecls] at hm
  | induct types ctors recs =>
    rw [hs] at hm
    cases hS : specOfE types ctors recs with
    | ok S => rw [toDecls_ind hS] at hm; simp at hm
    | error e =>
      have h0 : toDecls (.induct types ctors recs) .accepted = [] := by simp only [toDecls, hS]
      rw [h0] at hm
      simp at hm

/-- **Every declaration accepted**: the run's declarations `Checks` (the
fragment's judgement, no holes), and so have a model in every `V` with
the fragment's libraries (`model_exists`). -/
theorem run_checks (decls : List Checker.Translate.FDecl) (budget : Nat) [LevelOracle]
    (h : ∀ it ∈ (run decls budget).items, it.outcome = .accepted) :
    Checks Env.empty (run decls budget).fragDecls :=
  (run_checksH decls budget inferInstance).toChecks (fragDecls_no_hole h)

/-- All items accepted: the fragment declarations are the input's own,
declaration by declaration. -/
theorem flatMap_accepted : ∀ (items : List Item), (∀ it ∈ items, it.outcome = .accepted) →
    items.flatMap itemDecls = (items.map Item.src).flatMap (fun d => toDecls d .accepted)
  | [], _ => rfl
  | it :: rest, h => by
    have h1 : it.outcome = .accepted := h it (List.mem_cons_self ..)
    have ih := flatMap_accepted rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.flatMap_cons, List.map_cons, ih]
    simp only [itemDecls, h1]

/-- **Every input block is stored as the block its records describe.**
With every handled declaration accepted, each inductive block of the
input has a specification read off its records (`specOfE` succeeds, so
`toDecls` stores it as `Decl.ind S`, never as nothing), and its records
agree with the constants the fragment generates from that specification
on the fields `BlockMatches` names (not every field: the type record's
`numIndices` is never compared, as in 0.3.2 and Lean). -/
theorem run_blocks_faithful (decls : List Checker.Translate.FDecl) (budget : Nat)
    (h : ∀ it ∈ (run decls budget).items, it.outcome = .accepted) :
    ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ decls →
      ∃ S, specOfE types ctors recs = .ok S ∧ BlockMatches types ctors recs S := by
  intro types ctors recs hm
  rw [← run_all_items decls budget h] at hm
  obtain ⟨it, hit, hsrc⟩ := List.mem_map.mp hm
  have hf := (run decls budget).hfaith it hit
  rw [hsrc, h it hit] at hf
  exact hf

/-- **The top theorem, no holes.** If the proved core accepts every
declaration it handles, then it handled the whole input, and the input's
declarations, read as the fragment's (`toDecls · .accepted`: a
definition as `Decl.defn`, a theorem as `Decl.thm`, its statement stored
as an assumption, an inductive block as `Decl.ind` of the specification
read off its records), pass the fragment's `Checks` from the empty
environment, at every level oracle; and every inductive block of the
input is stored as `Decl.ind S`, never dropped: its specification `S` is
read off its records (`specOfE` succeeds) and its records agree with the
constants the fragment generates from `S` on the fields `BlockMatches`
names. -/
theorem run_accepts (decls : List Checker.Translate.FDecl) (budget : Nat)
    (h : ∀ it ∈ (run decls budget).items, it.outcome = .accepted) (o : LevelOracle) :
    @Checks o Env.empty (decls.flatMap fun d => toDecls d .accepted) ∧
      ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ decls →
        ∃ S, specOfE types ctors recs = .ok S ∧ BlockMatches types ctors recs S := by
  refine ⟨?_, run_blocks_faithful decls budget h⟩
  have e := flatMap_accepted (run decls budget).items h
  rw [run_all_items decls budget h] at e
  rw [← e]
  exact @run_checks decls budget o h

/-- ... and so they have a model in every `V` with the fragment's
libraries (`model_exists`); and, as in `run_accepts`, every inductive
block of the input is stored as `Decl.ind S` of the specification read
off its records, which match the generated ones. -/
theorem run_model (V : Type w) [IndLib V] (decls : List Checker.Translate.FDecl) (budget : Nat)
    (h : ∀ it ∈ (run decls budget).items, it.outcome = .accepted) :
    (∃ M : Name → List Nat → V, IsModel V M (constantsOf (decls.flatMap fun d => toDecls d .accepted))) ∧
      ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ decls →
        ∃ S, specOfE types ctors recs = .ok S ∧ BlockMatches types ctors recs S := by
  letI : LevelOracle := classicalOracle
  exact ⟨model_exists V (run_accepts decls budget h classicalOracle).1, run_blocks_faithful decls budget h⟩

/-- **With holes**: given a list of declarations the fragment `Checks`
(a solution) that justifies every hole of the run's declarations, the
run's declarations have a model in every `V` with the fragment's
libraries (`solution_model_exists`). The run's declarations are those of
the declarations the run handled: the whole input when it handled every
declaration, but only a prefix of the input when the run stopped at a
reject, unlike `run_accepts`, which covers the whole input. -/
theorem run_model_solution (V : Type w) [IndLib V] [LevelOracle]
    (decls : List Checker.Translate.FDecl) (budget : Nat) {dsS : List Decl}
    (hS : Checks Env.empty dsS)
    (hJ : ∀ c ps T, Decl.hole c ps T ∈ (run decls budget).fragDecls →
      Justified (applyAll (run decls budget).fragDecls Env.empty) (applyAll dsS Env.empty) c) :
    ∃ M : Name → List Nat → V, IsModel V M (constantsOf (run decls budget).fragDecls) :=
  solution_model_exists V hS ((run_checksH decls budget inferInstance).toChallenge hJ)

end ProvedCore
