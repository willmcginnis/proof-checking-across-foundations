/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
New in link 0.6.0: why `Good` was changed (0.5.0's was never published). The construction was made to refute 0.5.0's.
-/
import BoundedFragmentLink.EveryFile
import ProvedCore.EndToEnd
import BoundedFragment.Holds

/-!
# A file with a refutable theorem, and what 0.5.0's statement said of it

The file: `inductive Two : Type | a | b`, then `theorem bad : ∀ P : Two → Prop, P Two.a → P Two.b := Two.a`. The statement
says `a = b`; the proof is junk, and the program rejects the file.

* `old_good_of_refutable`: every clause 0.5.0's `Good` had holds of this file (`OldGood`, its text). Its model was asked
  about each constant only at the level values the check had listed, so about `Two.rec` only at level 0: enough for a model
  with one element for `a` and `b` (`M`). So 0.5.0's theorem did not say that an accepted file has no such theorem.
* `not_good`: the present `Good` fails of this file, at every bound and in every `V`, because `bad` states a
  `FalseStatement`.
* `rec_covered`: and that model is one no longer: in every accepted file with this type, `Two.rec` is covered at level 1.

`MustFail/EveryFileDegenerate.lean` tries the old construction for the present `Good`, and fails.
-/

namespace BoundedFragmentLinkTests.EveryFileDegenerate
open Fragment Checker.Translate ProvedCore

def two : Expr := .const "Two" []
def ka : Expr := .const "Two.a" []
def kb : Expr := .const "Two.b" []
def T : FIndType := ⟨⟨"Two", [], .sort (.succ .zero)⟩, 0, 0, ["Two.a", "Two.b"]⟩
def ca : FCtor := ⟨⟨"Two.a", [], two⟩, "Two", 0, 0, some 0, some "Two"⟩
def cb : FCtor := ⟨⟨"Two.b", [], two⟩, "Two", 0, 0, some 1, some "Two"⟩
def mot : Expr := .pi two (.sort (.param "u"))
def recTy : Expr := .pi mot (.pi (.app (.bvar 0) ka) (.pi (.app (.bvar 1) kb) (.pi two (.app (.bvar 3) (.bvar 0)))))
def rhs (i : Nat) : Expr := .lam mot (.lam (.app (.bvar 0) ka) (.lam (.app (.bvar 1) kb) (.bvar i)))
def r : FRec := ⟨⟨"Two.rec", ["u"], recTy⟩, 0, 1, 2, 0, false, [⟨"Two.a", 0, rhs 1⟩, ⟨"Two.b", 0, rhs 0⟩]⟩
/-- `∀ P : Two → Prop, P Two.a → P Two.b`: `Two.a = Two.b`, spelled out. -/
def eqTy : Expr := .pi (.pi two (.sort .zero)) (.pi (.app (.bvar 0) ka) (.app (.bvar 1) kb))
def bad : FConst := ⟨"bad", [], eqTy⟩
/-- `inductive Two : Type | a | b` and `theorem bad : ∀ P : Two → Prop, P a → P b := Two.a`. -/
def decls : List FDecl := [.induct [T] [ca, cb] [r], .thm bad ka]

def S : IndSpec := ⟨⟨"Two", [], [], [], .succ .zero, [⟨"Two.a", [], []⟩, ⟨"Two.b", [], []⟩], "Two.rec", true, "u"⟩, none⟩

def okS : Except Fail IndSpec → Bool
  | .ok s => decide (s = S)
  | .error _ => false

theorem hS : specOfE [T] [ca, cb] [r] = .ok S := by
  have h : okS (specOfE [T] [ca, cb] [r]) = true := by decide +kernel
  cases h1 : specOfE [T] [ca, cb] [r] with
  | ok s => rw [h1] at h; simp only [okS, decide_eq_true_eq] at h; rw [h]
  | error e => rw [h1] at h; simp [okS] at h

theorem hF : fileDecls decls = [.ind S, .thm "bad" ⟨[], eqTy, .assumed⟩ ka] := by
  simp only [fileDecls, decls, List.flatMap_cons, List.flatMap_nil, toDecls, bad]; rfl

/-- The levels pass at the bound 3, and the constants are asked at these pairs only: no `Two.rec` at 1. -/
theorem lev : levelsBelow 3 (levelPairs decls 1000) (fileDecls decls) = true := by rw [levelPairs, hF]; decide +kernel
theorem pairs : levelPairs decls 1000 =
    [("Two", []), ("Two.a", []), ("Two.b", []), ("Two.rec", [0]), ("bad", [])] ∨
    ("Two.rec", [1]) ∉ levelPairs decls 1000 := by right; rw [levelPairs, hF]; decide +kernel

theorem hB : BlockMatches [T] [ca, cb] [r] S := by
  refine ⟨T, r, rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, rfl, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro c hc
  simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨ca, by simp [ca, cb], rfl, by decide +kernel⟩
  · exact ⟨cb, by simp [ca, cb], rfl, by decide +kernel⟩
theorem hAnn : annConsumedRec S = [] := by decide +kernel

universe w

section

open BoundedFragment BoundedFragment.SetLib BoundedFragment.IndLib
variable {V : Type w} [BoundedFragment.IndLib V]

/-- `Two` is `{pt}`, everything else is `pt`: `Two.a` and `Two.b` are one element. -/
def M (c : Name) (_ : List Nat) : V := if c = "Two" then one else pt

theorem pt_mem_piV {A : V} {B : V → V} (h : ∀ x, x ∈ˢ A → (pt : V) ∈ˢ B x) (hB : ∀ x, x ∈ˢ A → IsTy (B x)) :
    (pt : V) ∈ˢ piV A B := by
  have h1 := lamV_mem (F := fun _ => pt) h hB
  rwa [lamV_eq_pt fun _ _ => rfl] at h1

theorem truth {m x : V} (hm : m ∈ˢ piV one (fun _ => typeU 0)) (hx : x ∈ˢ (one : V)) : app m x ∈ˢ univ 0 :=
  mem_typeU_zero.1 (app_mem_piV hm hx)
theorem hpt : (pt : V) ∈ˢ one := mem_one.2 rfl

theorem rhs_pt (φ : Name → Nat) (h0 : φ "u" = 0) (i : Nat) (hi : i = 0 ∨ i = 1) (ρ : Nat → V) :
    BoundedFragment.interp M φ ρ (rhs i) = pt := by
  simp only [rhs, mot, two, ka, kb, interp_lam, interp_pi, interp_sort, interp_const, interp_app, interp_bvar, Level.eval, h0, M,
    Fragment.cons, ite_true, show ("Two.a" : Name) ≠ "Two" by decide, show ("Two.b" : Name) ≠ "Two" by decide, ite_false]
  refine lamV_eq_pt fun m hm => lamV_eq_pt fun x hx => lamV_eq_pt fun y hy => ?_
  rcases hi with rfl | rfl
  · exact eq_pt_of_mem_univ_zero (truth hm hpt) hy
  · exact eq_pt_of_mem_univ_zero (truth hm hpt) hx

theorem appList_pt : ∀ l : List V, appList (pt : V) l = pt
  | [] => rfl
  | x :: l => by rw [appList_cons, app_pt]; exact appList_pt l

theorem model (hb : 1 ≤ bound (V := V)) :
    BoundedFragment.IsModel V (fun c vs => (c, vs) ∈ levelPairs decls 1000) M (constantsOf (fileDecls decls)) := by
  rintro c ci ⟨d, hd, hm⟩ vals hl hadm
  have hz : ∀ v, ("Two.rec", [v]) ∈ levelPairs decls 1000 → v = 0 := by
    intro v hv
    have h : (levelPairs decls 1000).all (fun p => !decide (p.1 = "Two.rec") || decide (p.2 = [0])) = true := by
      rw [levelPairs, hF]; decide +kernel
    simpa using List.all_eq_true.1 h _ hv
  rw [hF] at hd
  have hs : (Decl.ind S).stores = [("Two.rec", S.recInfo), ("Two.b", S.ctorInfo ⟨"Two.b", [], []⟩),
    ("Two.a", S.ctorInfo ⟨"Two.a", [], []⟩), ("Two", S.indInfo)] := by decide +kernel
  have ht : (Decl.thm "bad" ⟨[], eqTy, .assumed⟩ ka).stores = [("bad", ⟨[], eqTy, .assumed⟩)] := by decide +kernel
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · rw [hs] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- the recursor
      have hrT : S.recInfo.type = recTy := by decide +kernel
      have hlp : S.recInfo.lparams = ["u"] := by decide +kernel
      have hkd : S.recInfo.kind = .recursor 0 1 2 0 [⟨"Two.a", 0, rhs 1, none, false⟩, ⟨"Two.b", 0, rhs 0, none, false⟩] := by
        decide +kernel
      rw [hlp] at hl
      obtain ⟨v, rfl⟩ : ∃ v, vals = [v] := List.length_eq_one_iff.1 hl
      have h0 := hz v hadm; subst h0
      have hu : valOf ["u"] [0] "u" = 0 := by decide +kernel
      rw [hlp, hrT, hkd]
      have hMr : (M "Two.rec" [0] : V) = pt := by simp [M]
      refine ⟨?_, ?_⟩
      · rw [hMr]
        simp only [recTy, mot, two, ka, kb, interp_pi, interp_sort, interp_const, interp_app, interp_bvar, Level.eval, hu, M,
          Fragment.cons, ite_true, show ("Two.a" : Name) ≠ "Two" by decide, show ("Two.b" : Name) ≠ "Two" by decide, ite_false]
        refine pt_mem_piV (fun m hm => ?_) fun _ _ => IsTy_piV
        refine pt_mem_piV (fun x hx => ?_) fun _ _ => IsTy_piV
        refine pt_mem_piV (fun y hy => ?_) fun _ _ => IsTy_piV
        refine pt_mem_piV (fun t ht => ?_) fun t ht => Or.inl (truth hm ht)
        have e : x = pt := eq_pt_of_mem_univ_zero (truth hm hpt) hx
        rw [mem_one.1 ht, ← e]; exact e ▸ hx
      · intro i rl hi
        rw [hMr]
        have hrl : BoundedFragment.interp M (valOf ["u"] [0]) base rl.rhs = (pt : V) := by
          rcases i with _ | _ | i
          · simp at hi; subst hi; exact rhs_pt _ hu 1 (.inr rfl) _
          · simp at hi; subst hi; exact rhs_pt _ hu 0 (.inl rfl) _
          · simp at hi
        intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        rw [hrl, appList_pt, appList_pt]
    · refine ⟨?_, trivial⟩
      show (M "Two.b" vals : V) ∈ˢ M "Two" []
      simp [M, hpt]
    · refine ⟨?_, trivial⟩
      show (M "Two.a" vals : V) ∈ˢ M "Two" []
      simp [M, hpt]
    · refine ⟨?_, trivial⟩
      show (M "Two" vals : V) ∈ˢ typeU 1
      simp only [M, ite_true]
      exact (mem_typeU_pos (by decide)).2 ⟨univ_mono (Nat.zero_le 1) hb one_mem_univ_zero, Or.inl one_mem_univ_zero⟩
  · rw [ht] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    refine ⟨?_, trivial⟩
    have hMb : (M "bad" vals : V) = pt := by simp [M]
    rw [hMb]
    simp only [eqTy, two, ka, kb, interp_pi, interp_sort, interp_const, interp_app, interp_bvar, Level.eval, M,
      Fragment.cons, ite_true, show ("Two.a" : Name) ≠ "Two" by decide, show ("Two.b" : Name) ≠ "Two" by decide, ite_false]
    refine pt_mem_piV (fun P hP => ?_) fun _ _ => IsTy_piV
    refine pt_mem_piV (fun x hx => ?_) fun _ _ => Or.inl (truth hP hpt)
    exact (eq_pt_of_mem_univ_zero (truth hP hpt) hx) ▸ hx

/-- **Every clause 0.5.0's `Good` had**, for the file with the refutable theorem. -/
theorem old_clauses (hb : 1 ≤ bound (V := V)) :
    (∃ M : Name → List Nat → V, BoundedFragment.IsModel V (fun c vs => (c, vs) ∈ levelPairs decls 1000) M (constantsOf (fileDecls decls))) ∧
    (∀ c ci, constantsOf (fileDecls decls) c ci → (c, ci.lparams.map fun _ => 0) ∈ levelPairs decls 1000) ∧
    (∀ c v, FDecl.thm c v ∈ decls → c.type ≠ .pi (.sort .zero) (.bvar 0)) ∧
    (∀ c v, FDecl.thm c v ∈ decls → ∀ F ∈ emptyTypes decls, c.type ≠ .const F []) ∧
    (∀ d ∈ decls, ∃ x, toDecls d .accepted = [x]) ∧
    (∀ types ctors recs, FDecl.induct types ctors recs ∈ decls →
      ∃ S, specOfE types ctors recs = .ok S ∧ Decl.ind S ∈ fileDecls decls ∧ BlockMatches types ctors recs S) ∧
    (∀ types ctors recs, FDecl.induct types ctors recs ∈ decls →
      ∃ S before after, specOfE types ctors recs = .ok S ∧ decls = before ++ FDecl.induct types ctors recs :: after ∧
        ∀ n ∈ annConsumedRec S, annIdentB (applyAll (fileDecls before) Env.empty).find? n = true) := by
  have hthm : ∀ c v, FDecl.thm c v ∈ decls → c.type = eqTy := by
    intro c v h; simp only [decls, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, FDecl.thm.injEq] at h
    rw [h.1]; rfl
  refine ⟨⟨M, model hb⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro c ci ⟨d, hd, hm⟩
    have h := lev
    simp only [levelsBelow, Bool.and_eq_true] at h
    exact BoundedFragment.mem_of_trieMem (BoundedFragment.all_censusTrie _) (List.all_eq_true.1 (List.all_eq_true.1 h.2 d hd) (c, ci) hm)
  · intro c v h; rw [hthm c v h]; decide
  · intro c v h F hF; have : emptyTypes decls = [] := by decide +kernel
    rw [this] at hF; simp at hF
  · intro d hd
    simp only [decls, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl
    · exact ⟨_, toDecls_ind hS⟩
    · exact ⟨_, rfl⟩
  · intro types ctors recs h
    simp only [decls, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, FDecl.induct.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨S, hS, by rw [hF]; simp, hB⟩
  · intro types ctors recs h
    simp only [decls, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, FDecl.induct.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨S, [], [.thm bad ka], hS, rfl, by rw [hAnn]; simp⟩

end

/-! ## 0.5.0's statement, and the present one -/

open BoundedFragmentLink

/-- 0.5.0's `Good`, its text: the model is asked at the pairs the check listed (`levelPairs`). -/
structure OldGood (N : Nat) (V : Type w) [BoundedChain.IndLibB N V] (decls : List FDecl) (levelBudget : Nat) : Prop where
  model : ∃ M : Name → List Nat → V,
    @BoundedFragment.IsModel V (BoundedFragment.IndLib.ofIndLibB N V).toSetLib
      (fun c vs => (c, vs) ∈ levelPairs decls levelBudget) M (constantsOf (fileDecls decls))
  covered : ∀ c ci, constantsOf (fileDecls decls) c ci → (c, ci.lparams.map fun _ => 0) ∈ levelPairs decls levelBudget
  no_false : ∀ c v, FDecl.thm c v ∈ decls → c.type ≠ .pi (.sort .zero) (.bvar 0)
  no_own_false : ∀ c v, FDecl.thm c v ∈ decls → ∀ F ∈ emptyTypes decls, c.type ≠ .const F []
  none_skipped : ∀ d ∈ decls, ∃ x, toDecls d .accepted = [x]
  blocks : ∀ types ctors recs, FDecl.induct types ctors recs ∈ decls →
    ∃ S, specOfE types ctors recs = .ok S ∧ Decl.ind S ∈ fileDecls decls ∧ BlockMatches types ctors recs S
  annotations : ∀ types ctors recs, FDecl.induct types ctors recs ∈ decls →
    ∃ S before after, specOfE types ctors recs = .ok S ∧ decls = before ++ FDecl.induct types ctors recs :: after ∧
      ∀ n ∈ annConsumedRec S, annIdentB (applyAll (fileDecls before) Env.empty).find? n = true

/-- **0.5.0's statement holds of a file whose theorem is refutable.** -/
theorem old_good_of_refutable (N : Nat) (V : Type w) [BoundedChain.IndLibB N V] (hN : 1 ≤ N) :
    OldGood N V decls 1000 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := @old_clauses V (BoundedFragment.IndLib.ofIndLibB N V) hN
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- `Two.a` and `Two.b` are apart. -/
theorem apart : Apart (fileDecls decls) ka kb :=
  members_apart (S := S) (j := 0) (k := 1) (c := ⟨"Two.a", [], []⟩) (d := ⟨"Two.b", [], []⟩) (by rw [hF]; simp) rfl
    (fun φ => by simp [S, Level.eval]) rfl rfl (by decide) rfl rfl

/-- **The present statement fails of it**, at every bound, in every `V`. -/
theorem not_good (N : Nat) (V : Type w) [BoundedChain.IndLibB N V] : ¬ Good N V decls := fun g =>
  g.no_false bad ka (.inl (by simp [decls])) (.leibniz (A := two) apart)

/-- In every file `Good` holds of that has the type `Two`, `Two.rec` is covered at level 1, where it tells `a` from `b`. -/
theorem rec_covered {N : Nat} {V : Type w} [BoundedChain.IndLibB N V] (hN : 1 < N) {ds : List FDecl}
    (g : Good N V ds) (hS : Decl.ind S ∈ fileDecls ds) : Covered ds N "Two.rec" [1] :=
  g.covered_rec S hS [] (g.covered "Two" S.indInfo ⟨_, hS, (mem_stores_plain rfl).2 (.inr (.inr rfl))⟩) 1 hN

end BoundedFragmentLinkTests.EveryFileDegenerate

#print axioms BoundedFragmentLinkTests.EveryFileDegenerate.old_good_of_refutable
#print axioms BoundedFragmentLinkTests.EveryFileDegenerate.not_good
