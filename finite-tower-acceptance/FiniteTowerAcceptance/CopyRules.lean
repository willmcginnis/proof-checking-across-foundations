/-
SPDX-License-Identifier: MIT OR Apache-2.0
-/
import FiniteTowerAcceptance.Copied
import FiniteTower.Relabel

set_option autoImplicit false

namespace FiniteTowerAcceptance.CopyRules
open Fragment FiniteTower ProvedCore Checker.Translate

-- A single lookup supplies all three projections of the witness.
inductive Table where
  | leaf
  | node (key : Nat) (entry : Copied) (left right : Table)

def Table.find (k : Nat) : Table → Copied
  | .leaf => ⟨"", "", [], false⟩
  | .node n e l r => if k == n then e else if k < n then l.find k else r.find k

def witness (b p : Nat) (t : Table) : Copies :=
  let f := fun s => t.find (KernelAcceptance.nkey b p s)
  ⟨fun s => (f s).old, fun s => (f s).vals, fun s => (f s).elim⟩

def Entry (K : Copies) (c c' : Name) (vs : List Nat) (e : Bool) : Prop :=
  c = K.origin c' ∧ K.vals c' = vs ∧ K.elim c' = e

theorem entry (b p : Nat) (t : Table) (c c' : Name) (vs : List Nat) (e : Bool) (k : Nat)
    (hk : KernelAcceptance.nkey b p c' = k) (h : t.find k = ⟨c', c, vs, e⟩) :
    Entry (witness b p t) c c' vs e := by
  simp [Entry, witness, hk, h]

-- Only the zero status of each parameter matters. All ones and all zeros
-- give the two extreme valuations for this test.
private theorem zeroOf (φ ψ : Name → Nat) (h : ∀ n, φ n = 0 → ψ n = 0) (u : Level) :
    u.eval φ = 0 → u.eval ψ = 0 := by
  induction u with
  | zero => exact id
  | param n => exact h n
  | succ a => simp
  | max a b ha hb =>
    simp only [Level.eval_max]
    omega
  | imax a b _ hb =>
    simp only [Level.eval_imax, Level.imaxNat_eq_zero_iff]
    exact hb

def sameProp (φ : Name → Nat) (u v : Level) : Bool :=
  if u.eval φ = 0 then v.eval (fun _ => 1) == 0 else v.eval (fun _ => 0) != 0

theorem sameProp_ok (φ : Name → Nat) (u v : Level) (h : sameProp φ u v = true) : SameProp φ u v := by
  intro ψ
  unfold sameProp at h
  split at h
  · rename_i hu
    exact ⟨fun _ => zeroOf (fun _ => 1) ψ (by simp) v (eq_of_beq h), fun _ => hu⟩
  · rename_i hu
    have hv : v.eval (fun _ => 0) ≠ 0 := by simpa using h
    exact ⟨fun a => (hu a).elim, fun a => (hv (zeroOf ψ (fun _ => 0) (by simp) v a)).elim⟩

theorem ordinaryUse (K : Copies) (φ : Name → Nat) (c c' : Name) (vs : List Nat) (ls : List Level)
    (h : Entry K c c' vs false) (hs : ls.map (Level.eval φ) = vs) :
    ExprCopy K φ (.const c ls) (.const c' []) := by
  rw [h.1]
  apply ExprCopy.const
  simp [SameUse, h.2.2, h.2.1, hs]

theorem elimUse (K : Copies) (φ : Name → Nat) (c c' : Name) (vs : List Nat) (ls : List Level) (u v : Level)
    (h : Entry K c c' vs true) (hs : ls.map (Level.eval φ) = vs) (hp : SameProp φ u v) :
    ExprCopy K φ (.const c (u :: ls)) (.const c' [v]) := by
  rw [h.1]
  apply ExprCopy.const
  unfold SameUse
  rw [h.2.2, ite_eq_left rfl]
  exact ⟨u, v, rfl, rfl, hp, hs.trans h.2.1.symm⟩

theorem eachNil (α : Type) (R : α → α → Prop) : Each R [] [] := by simp [Each]

theorem eachCons (α : Type) (R : α → α → Prop) (x y : α) (xs ys : List α)
    (h : R x y) (t : Each R xs ys) : Each R (x :: xs) (y :: ys) := by
  refine ⟨congrArg Nat.succ t.1, ?_⟩
  intro p hp
  rw [List.zip_cons_cons, List.mem_cons] at hp
  rcases hp with rfl | hp
  · exact h
  · exact t.2 p hp

theorem reflexive (K : Copies) (φ : Name → Nat) (a b xs ys : List Expr)
    (h : Each (ExprCopy K φ) a b) (t : Each (ExprCopy K φ) xs ys) :
    FieldCopy K φ (.reflexive a xs) (.reflexive b ys) := ⟨h, t⟩

def CtorCopy (K : Copies) (φ : Name → Nat) (vs : List Nat) (c d : CtorSpec) : Prop :=
  Entry K c.name d.name vs false ∧ Each (FieldCopy K φ) c.fields d.fields ∧ Each (ExprCopy K φ) c.idx d.idx

theorem ctor (K : Copies) (φ : Name → Nat) (vs : List Nat) (c d : CtorSpec)
    (h : Entry K c.name d.name vs false) (hf : Each (FieldCopy K φ) c.fields d.fields)
    (hi : Each (ExprCopy K φ) c.idx d.idx) : CtorCopy K φ vs c d := ⟨h, hf, hi⟩

theorem block (K : Copies) (S T : IndSpec) (vs : List Nat)
    (h : Entry K S.name T.name vs false) (hr : Entry K S.recName T.recName vs S.large)
    (hn : S.nest = none) (hn' : T.nest = none) (ht : T.lparams = [])
    (hl : vs.length = S.lparams.length) (he : T.large = S.large)
    (hs : SameProp (valOf S.lparams vs) S.sort T.sort)
    (hp : Each (ExprCopy K (valOf S.lparams vs)) S.params T.params)
    (hi : Each (ExprCopy K (valOf S.lparams vs)) S.indices T.indices)
    (hc : Each (CtorCopy K (valOf S.lparams vs) vs) S.ctors T.ctors) :
    DeclCopy K (.ind S) (.ind T) := by
  change IndCopy K S T
  unfold IndCopy
  rw [h.2.1]
  refine ⟨hn, hn', ht, h.1, h.2.2, hl, hr.1, hr.2.1, hr.2.2, he, hs, hp, hi, hc.1, ?_⟩
  intro p hmem
  obtain ⟨hnm, hf, hx⟩ := hc.2 p hmem
  exact ⟨hnm.1, hnm.2.1, hnm.2.2, hf, hx⟩

theorem definitionCopy (K : Copies) (c c' : Name) (ps : List Name) (vs : List Nat) (A B x y : Expr)
    (h : Entry K c c' vs false) (hl : vs.length = ps.length)
    (ht : ExprCopy K (valOf ps vs) A B) (hv : ExprCopy K (valOf ps vs) x y) :
    DeclCopy K (.defn c ⟨ps, A, .defn x⟩) (.defn c' ⟨[], B, .defn y⟩) := by
  dsimp only [DeclCopy]
  rw [h.2.1]
  exact ⟨h.1, h.2.2, rfl, hl, ht, x, y, rfl, rfl, hv⟩

theorem theoremCopy (K : Copies) (c c' : Name) (ps : List Name) (vs : List Nat) (A B x y : Expr)
    (h : Entry K c c' vs false) (hl : vs.length = ps.length)
    (ht : ExprCopy K (valOf ps vs) A B) (hv : ExprCopy K (valOf ps vs) x y) :
    DeclCopy K (.thm c ⟨ps, A, .assumed⟩ x) (.thm c' ⟨[], B, .assumed⟩ y) := by
  dsimp only [DeclCopy]
  rw [h.2.1]
  exact ⟨h.1, h.2.2, rfl, hl, rfl, rfl, ht, hv⟩

-- Link each record once, even when it has several copies.
theorem fileNil : fileOf [] = [] := rfl

theorem fileCons (f : FDecl) (fs : List FDecl) (d : Decl) (ds : List Decl)
    (h : toDecls f .accepted = [d]) (t : fileOf fs = ds) : fileOf (f :: fs) = d :: ds := by
  unfold fileOf at *
  rw [List.flatMap_cons, h, List.singleton_append, t]

-- Consecutive membership proofs share the inclusion of the current suffix.
def Inside (xs ys : List Decl) : Prop := ∀ d ∈ xs, d ∈ ys

theorem insideSelf (xs : List Decl) : Inside xs xs := fun _ h => h

theorem insideTail (d : Decl) (ds xs : List Decl) (h : Inside (d :: ds) xs) : Inside ds xs :=
  fun _ hd => h _ (List.mem_cons_of_mem _ hd)

theorem insideHead (d : Decl) (ds xs : List Decl) (h : Inside (d :: ds) xs) : d ∈ xs :=
  h _ List.mem_cons_self

def Covered (R : Decl → Decl → Prop) (xs ys : List Decl) : Prop :=
  ∀ x ∈ xs, ∃ y ∈ ys, R x y

theorem coveredNil (R : Decl → Decl → Prop) (ys : List Decl) : Covered R [] ys := by simp [Covered]

theorem coveredCons (R : Decl → Decl → Prop) (x y : Decl) (xs ys : List Decl)
    (hy : y ∈ ys) (h : R x y) (t : Covered R xs ys) : Covered R (x :: xs) ys := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl | hd
  · exact ⟨y, hy, h⟩
  · exact t d hd

def backward (K : Copies) (y x : Decl) := DeclCopy K x y

theorem finish (K : Copies) (fs gs : List FDecl) (xs ys : List Decl)
    (hf : fileOf fs = xs) (hg : fileOf gs = ys)
    (h : Covered (backward K) ys xs) (t : Covered (DeclCopy K) xs ys) : Relabels (fileOf fs) (fileOf gs) := by
  rw [hf, hg]
  exact ⟨K, h, t⟩

end FiniteTowerAcceptance.CopyRules
