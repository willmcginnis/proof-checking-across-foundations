/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import ProvedCore.Check

/-!
# Consumed annotations are identities: the fact by evaluation, not from the run

`ProvedCore.run_blocks_annotations` says, of an accepted run, that every annotation name a block's recursor
comparison consumes (`ProvedCore.annConsumedRec`) is stored, in the environment of the declarations before the
block, as the identity on its type argument (`ProvedCore.annIdentB`). Neither the judgments nor `BlockMatches` say
it. It is a fact about concrete declarations that a Boolean decides: `annotationsIdentB` walks the list with the
environment and asks it block by block, and `annotations_identity_of` turns `true` into the conclusion the link package states.
No Mathlib here.
-/

namespace KernelAcceptanceLink

open Checker.Translate (FDecl)

/-- In the environment `E`: when the declaration is a block, its specification reads and each annotation name
consumed from it is stored in `E` as the identity. Nothing is asked of a definition or a theorem. -/
def blockIdentB (E : Fragment.Env) : FDecl → Bool
  | .induct types ctors recs =>
    match ProvedCore.specOfE types ctors recs with
    | .ok S => (ProvedCore.annConsumedRec S).all fun n => ProvedCore.annIdentB E.find? n
    | .error _ => false
  | .defn _ _ => true
  | .thm _ _ => true

/-- `blockIdentB` for every declaration of the list, each in the environment the declarations before it leave,
starting from `E`. -/
def annotationsIdentB (E : Fragment.Env) : List FDecl → Bool
  | [] => true
  | d :: ds => blockIdentB E d && annotationsIdentB (Fragment.applyAll (ProvedCore.toDecls d .accepted) E) ds

theorem applyAll_append_list : ∀ (xs ys : List Fragment.Decl) (E : Fragment.Env),
    Fragment.applyAll (xs ++ ys) E = Fragment.applyAll ys (Fragment.applyAll xs E)
  | [], _, _ => rfl
  | x :: xs, ys, E => applyAll_append_list xs ys (x.apply E)

/-- `annotationsIdentB` for the rest `ds` of a list, in the environment the declarations `before` it leave, gives
the conclusion of `ProvedCore.run_blocks_annotations` for the blocks of `ds`, about the whole list. -/
theorem annotations_identity_from : ∀ (ds before : List FDecl),
    annotationsIdentB (Fragment.applyAll (before.flatMap fun d => ProvedCore.toDecls d .accepted)
      Fragment.Env.empty) ds = true →
    ∀ types ctors recs, FDecl.induct types ctors recs ∈ ds →
      ∃ S pre post, ProvedCore.specOfE types ctors recs = .ok S ∧
        before ++ ds = pre ++ FDecl.induct types ctors recs :: post ∧
        ∀ n ∈ ProvedCore.annConsumedRec S,
          ProvedCore.annIdentB (Fragment.applyAll (pre.flatMap fun d => ProvedCore.toDecls d .accepted)
            Fragment.Env.empty).find? n = true
  | [], _, _, _, _, _, hm => by simp at hm
  | d :: ds, before, h, types, ctors, recs, hm => by
    rw [annotationsIdentB, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rcases List.mem_cons.mp hm with hd | hm
    · subst hd
      cases hS : ProvedCore.specOfE types ctors recs with
      | ok S =>
        simp only [blockIdentB, hS] at h1
        exact ⟨S, before, ds, rfl, rfl, fun n hn => List.all_eq_true.mp h1 n hn⟩
      | error e => simp [blockIdentB, hS] at h1
    · have h3 : annotationsIdentB (Fragment.applyAll
          ((before ++ [d]).flatMap fun d => ProvedCore.toDecls d .accepted) Fragment.Env.empty) ds = true := by
        rw [List.flatMap_append, applyAll_append_list, List.flatMap_singleton]
        exact h2
      obtain ⟨S, pre, post, hS, hl, ha⟩ := annotations_identity_from ds (before ++ [d]) h3 types ctors recs hm
      exact ⟨S, pre, post, hS, by rw [← hl, List.append_assoc]; rfl, ha⟩

/-- **The conclusion of `ProvedCore.run_blocks_annotations` for `decls`, from one evaluation in place of
acceptance by the run.** -/
theorem annotations_identity_of (decls : List FDecl) (h : annotationsIdentB Fragment.Env.empty decls = true) :
    ∀ types ctors recs, FDecl.induct types ctors recs ∈ decls →
      ∃ S before after, ProvedCore.specOfE types ctors recs = .ok S ∧
        decls = before ++ FDecl.induct types ctors recs :: after ∧
        ∀ n ∈ ProvedCore.annConsumedRec S,
          ProvedCore.annIdentB (Fragment.applyAll (before.flatMap fun d => ProvedCore.toDecls d .accepted)
            Fragment.Env.empty).find? n = true :=
  annotations_identity_from decls [] h

end KernelAcceptanceLink
