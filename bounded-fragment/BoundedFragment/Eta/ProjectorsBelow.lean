/-
SPDX-License-Identifier: MIT OR Apache-2.0
New in bounded-fragment. The proof of `ProjectorsBelowStatement`.
-/
import BoundedFragment.Eta.ProjectorsBelowStatement

/-!
# The projections of a structure name no higher sort than its type does

Induction along the list of projectors (`go`), each made from the ones before it (`one`). What it takes from the environment: the constructor's and the recursor's types are within the bound where the structure is, and the
structure's own sort is below it.
-/

namespace BoundedFragment
open Fragment

section
variable {adm : Name → List Nat → Prop} {N : Nat} {φ : Name → Nat}

/-- The first domain of a term within the bound is. (`h0`: of anything but a `∀` it is `Prop`.) -/
theorem below_domOf (h0 : 0 < N) : ∀ (o : Option Expr), (∀ e, o = some e → Below adm N φ e) → Below adm N φ (Struct.domOf o)
  | none, _ => h0
  | some (.pi _ _), h => (h _ rfl).1
  | some (.bvar _), _ => h0
  | some (.sort _), _ => h0
  | some (.const _ _), _ => h0
  | some (.app _ _), _ => h0
  | some (.lam _ _), _ => h0
  | some (.letE _ _ _), _ => h0

/-- So are its first `n` domains. -/
theorem below_doms : ∀ (n : Nat) (e : Expr), Below adm N φ e → ∀ d ∈ Struct.doms n e, Below adm N φ d
  | 0, _, _ => by simp [Struct.doms]
  | n + 1, .pi A B, h => by
    intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact h.1
    · exact below_doms n B h.2 d hd
  | _ + 1, .bvar _, _ => by simp [Struct.doms]
  | _ + 1, .sort _, _ => by simp [Struct.doms]
  | _ + 1, .const _ _, _ => by simp [Struct.doms]
  | _ + 1, .app _ _, _ => by simp [Struct.doms]
  | _ + 1, .lam _ _, _ => by simp [Struct.doms]
  | _ + 1, .letE _ _ _, _ => by simp [Struct.doms]

/-- A function is, if its binders' types and its body are. -/
theorem below_foldr_lam {b : Expr} (hb : Below adm N φ b) : ∀ ds : List Expr, (∀ d ∈ ds, Below adm N φ d) → Below adm N φ (ds.foldr Expr.lam b)
  | [], _ => hb
  | d :: ds, h => ⟨h d (by simp), below_foldr_lam hb ds fun x hx => h x (by simp [hx])⟩

/-- What stands at the end of a `∀` telescope is, if all of it is. -/
theorem below_mkPis_end : ∀ (Γ : List Expr) (b : Expr), Below adm N φ (Expr.mkPis Γ b) → Below adm N φ b
  | [], _, h => h
  | _ :: Γ, _, h => (below_mkPis_end Γ _ h).2

end

/-- **Where a structure's type is within the bound, its projectors are.** -/
theorem projectors_below : ProjectorsBelowStatement := by
  intro adm N env hE hcov S c hS φ ls ps us hls _ _ hty hle _
  obtain ⟨hc, hpsB⟩ := (below_mkAppN _ _).1 hty
  have hadm : adm S.name (ls.map (Level.eval φ)) := hc
  have hsort : Level.eval φ (S.sort.subst S.lparams ls) < N := by
    have h : Below adm N φ (S.indType.instL S.lparams ls) := type_below_of_find hE hS.type hls hadm
    rw [below_instL] at h
    rw [Level.eval_subst]
    exact below_mkPis_end _ _ h
  have h0 : 0 < N := by omega
  obtain ⟨hctors, hrec⟩ := hcov S hS.type _ hadm
  have hcadm : adm c.name (ls.map (Level.eval φ)) := hctors c (by rw [hS.ctors]; simp)
  have hCT : Below adm N φ ((S.ctorType c).instL S.lparams ls) := type_below_of_find hE hS.ctor hls hcadm
  -- the type of the next field
  have field : ∀ done : List Expr, (∀ q ∈ done, Below adm N φ q) → Below adm N φ (Struct.fieldOfVar S c ls ps done) := by
    intro done hd
    refine below_domOf h0 _ fun e he => below_piResidual _ _ _ hCT (fun a ha => ?_) he
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
      exact (below_liftN _ _ _).2 (hpsB p hp)
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
      exact ⟨(below_liftN _ _ _).2 (hd q hq), trivial⟩
  -- one projector, given the ones before it
  have one : ∀ (u : Level) (done : List Expr), Level.eval φ u < N → (∀ q ∈ done, Below adm N φ q) → Below adm N φ (Struct.projector S c ls ps u done) := by
    intro u done hu hd
    have hm : Below adm N φ (Struct.motive S c ls ps done) := ⟨hty, field done hd⟩
    have hr : adm S.recName ((Struct.recLevels S ls u).map (Level.eval φ)) := by
      have := hrec _ hu
      unfold Struct.recLevels
      split <;> simp_all
    have hrl : (Struct.recLevels S ls u).length = S.recLparams.length := by
      unfold Struct.recLevels IndSpec.recLparams
      split <;> simp [hls]
    have hRT : Below adm N φ (S.recType.instL S.recLparams (Struct.recLevels S ls u)) := type_below_of_find hE hS.recursor hrl hr
    refine (below_mkAppN _ _).2 ⟨hr, fun a ha => ?_⟩
    rcases List.mem_append.1 ha with ha | ha
    · exact hpsB a ha
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl
      · exact hm
      · refine below_foldr_lam (b := .bvar _) (adm := adm) (N := N) (φ := φ) (below_bvar.2 trivial) _ (below_doms _ _ (below_domOf h0 _ fun e he => below_piResidual _ _ _ hRT (fun a ha => ?_) he))
        rcases List.mem_append.1 ha with ha | ha
        · exact hpsB a ha
        · rw [List.mem_singleton.1 ha]; exact hm
  -- all of them
  have go : ∀ (us : List Level) (done : List Expr), (∀ u ∈ us, Level.eval φ u < N) → (∀ q ∈ done, Below adm N φ q) → ∀ q ∈ Struct.projectorsFrom S c ls ps us done, Below adm N φ q := by
    intro us
    induction us with
    | nil => intro done _ hd; exact hd
    | cons u us ih =>
      intro done hu hd
      refine ih _ (fun v hv => hu v (by simp [hv])) fun q hq => ?_
      rcases List.mem_append.1 hq with hq | hq
      · exact hd q hq
      · rw [List.mem_singleton.1 hq]; exact one u done (hu u (by simp)) hd
  exact go us [] (fun u hu => Nat.lt_of_le_of_lt (hle u hu) hsort) (by simp)

end BoundedFragment
