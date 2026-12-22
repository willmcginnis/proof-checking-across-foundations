/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.1.0 (2026-11-29); blocks as `Decl.ind` (2026-11-30).
0.6.1 (2026-12-21): docstrings only (what the records agree with, and that the annotations' identity
is a separate theorem); no statement or proof changed.
0.7.0 (2026-12-21): `run_annotation_names`; the paragraph on `IndLib` corrected; no other statement changed.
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
  specification read off its records. What is stored, and what the model
  is a model of, is the block generated from that specification; the
  file's records agree with it, the recursor's type and rules only after
  the consumed annotations are removed from the generated ones
  (`run_blocks_faithful`, `BlockMatches`).
* (0.5.0) `run_blocks_annotations`: with every declaration accepted,
  every annotation each block's comparison consumed (`BlockMatches`
  compares the recursor up to them) is stored, in the environment of
  the declarations before the block, as the identity on its type
  argument (`annIdentB`). This is a separate theorem: neither
  `BlockMatches` nor `run_model` says it. That the file's own recursor
  type is therefore definitionally equal to the stored one is argued
  (unfold the identity) and proved
  nowhere.
* (0.7.0) `run_annotation_names`: with every declaration accepted, the
  input declares each of Lean's four annotation names (`outParam`,
  `semiOutParam`, `optParam`, `autoParam`), if at all, by a definition
  whose value is the identity `annIdentValB` admits; never by a theorem or
  a block. What Lean's kernel does with those names is not stated in Lean
  here (`InductSpec.lean`, "The four names, judged where they are
  declared").
* `run_model_solution`: with holes (blocks and declarations whose
  check was declined), the fragment's comparison theorem
  (`solution_model_exists`, `Compare.lean`): if some list of
  declarations the fragment `Checks` (a "solution", for example the same
  file with its inductive blocks checked) justifies every hole, the
  run's declarations have a model.

Both model theorems (`run_model`, `run_model_solution`) are conditional on
a `V` with `[IndLib V]`. Neither con-leche's fragment at the pinned commit nor this package
supplies an instance, so on their own they say nothing about any particular set
theory. The bounded result does without that hypothesis: the package
`bounded-chain/` states a weaker class, `IndLibB N V`, with universes only
up to a bound `N`, and gives it instances in Mathlib's `ZFSet` with no
hypothesis (`N` = 3 and 4); the package `bounded-fragment/link/` proves a
model theorem for `run` over that class (`run_model_bounded`,
`run_model_bounded_covered`), which speaks of each constant only at the
level valuations a list `A` gives, and only when its check of the level
bounds on the input (`levelCensus`) succeeds.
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

/-- **Every input block's records agree with the block stored for it.**
With every handled declaration accepted, each inductive block of the
input has a specification read off its records (`specOfE` succeeds, so
`toDecls` stores it as `Decl.ind S`, never as nothing), and its records
agree with the constants the fragment generates from that specification,
which are what is stored, on the fields `BlockMatches` names (not every
field: the type record's `numIndices` is never compared, as in 0.3.2 and
Lean), the recursor's type and rules only after the consumed annotations
are removed from the generated ones. That each consumed annotation is
stored as the identity is `run_blocks_annotations`, not said here. -/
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

/-- (EndToEnd.lean) With every declaration accepted: each block's consumed annotations are identities in the
environment of the declarations before it. -/
theorem run_blocks_annotations (decls : List Checker.Translate.FDecl) (budget : Nat)
    (h : ∀ it ∈ (run decls budget).items, it.outcome = .accepted) :
    ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ decls →
      ∃ S before after, specOfE types ctors recs = .ok S ∧
        decls = before ++ Checker.Translate.FDecl.induct types ctors recs :: after ∧
        ∀ n ∈ annConsumedRec S,
          annIdentB (applyAll (before.flatMap fun d => toDecls d .accepted) Env.empty).find? n = true := by
  intro types ctors recs hm
  have hall := run_all_items decls budget h
  rw [← hall] at hm
  obtain ⟨it, hit, hsrc⟩ := List.mem_map.mp hm
  obtain ⟨pre, post, hitems⟩ := List.append_of_mem hit
  obtain ⟨S, hS, ha⟩ := accepted_block_annotations decls budget hitems hsrc (h it hit)
  have hpre : ∀ x ∈ pre, x.outcome = .accepted := fun x hx => h x (by rw [hitems]; simp [hx])
  refine ⟨S, pre.map Item.src, post.map Item.src, hS, ?_, ?_⟩
  · rw [← hall, hitems, List.map_append, List.map_cons, hsrc]
  · rw [← flatMap_accepted pre hpre]
    exact ha

/-- (0.7.0) **With every declaration accepted, an annotation name is declared only as the identity.** For each
declaration `d` of the input and each name `n` it declares (`declaredNames`: its own, or for a block its type former's,
constructors' and recursor's), if `n` is one of Lean's four annotation names (`annArity n = some a`), then `d` is a
definition of `n`, and its value is the identity `annIdentValB` admits at the arity `a`, at the definition's own level
parameters, in the environment of the declarations before it. -/
theorem run_annotation_names (decls : List Checker.Translate.FDecl) (budget : Nat)
    (h : ∀ it ∈ (run decls budget).items, it.outcome = .accepted) :
    ∀ d ∈ decls, ∀ n ∈ declaredNames d, ∀ a, annArity n = some a →
      ∃ c v before after, d = Checker.Translate.FDecl.defn c v ∧ c.name = n ∧ decls = before ++ d :: after ∧
        annIdentValB (applyAll (before.flatMap fun d => toDecls d .accepted) Env.empty).find? c.lparams a v = true := by
  intro d hd n hn a hna
  have hall := run_all_items decls budget h
  rw [← hall] at hd
  obtain ⟨it, hit, hsrc⟩ := List.mem_map.mp hd
  obtain ⟨pre, post, hitems⟩ := List.append_of_mem hit
  rw [← hsrc] at hn
  obtain ⟨c, v, hs, hcn, hv⟩ := accepted_annotation_names decls budget hitems (h it hit) n hn a hna
  have hpre : ∀ x ∈ pre, x.outcome = .accepted := fun x hx => h x (by rw [hitems]; simp [hx])
  refine ⟨c, v, pre.map Item.src, post.map Item.src, hsrc.symm.trans hs, hcn, ?_, ?_⟩
  · rw [← hall, hitems, List.map_append, List.map_cons, hsrc]
  · rw [← flatMap_accepted pre hpre]
    exact hv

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
names, the recursor's type and rules only after the consumed annotations
are removed from the generated ones. -/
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
off its records, and the records agree with the block generated from `S`,
the recursor's type and rules only after the consumed annotations are
removed from the generated ones. The model is a model of the generated
block. That each consumed annotation is stored as the identity on its type
argument is a separate theorem (`run_blocks_annotations`); that the file's
recursor type is definitionally equal to the stored one is argued
(unfold the identity), proved nowhere. -/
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
