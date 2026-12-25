/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core (2026-11-30): list helpers for the block check and ι.
-/
import ProvedCore.Basics

/-!
# Checking every element of a list, with the facts

The fragment states its list premises in three shapes: by membership
(`∀ c ∈ S.ctors, …`, `IndSpec.Ok`), by position
(`∀ i A, (S.fieldCtx c.fields)[i]? = some A → …`, `IndSpec.Ok`), and
along a zip (`∀ p ∈ margs.zip tys', Infer env Γ p.1 p.2`, `Red.iotaSlot`).
The collectors here run a per-element step in the core's monad and
return the fact in the first two shapes; `collect` maps a step that
returns a value with its fact and returns the zip shape. A step that
fails fails the whole collection; the `?` variants take a step that may
answer `none` (it did not apply) and answer `none` too. The lemmas at
the end move between the zip shape, `Forall2`, and the shape with the
level oracle outermost (`Der`, `DerEq`: `∀ o, …`).
-/

namespace ProvedCore

open Fragment

variable [Switch]

variable {E : Env}

/-! ## By membership -/

/-- Every element passes its step: `∀ x ∈ xs, P x`. -/
def allMem {α : Type} {P : α → Prop} : (xs : List α) → (∀ x ∈ xs, CM E (PLift (P x))) →
    CM E (PLift (∀ x ∈ xs, P x))
  | [], _ => pure ⟨fun _ h => by simp at h⟩
  | x :: xs, k => do
    let ⟨hx⟩ ← k x (by simp)
    let ⟨hs⟩ ← allMem xs (fun y hy => k y (by simp [hy]))
    pure ⟨fun y hy => by
      rcases List.mem_cons.mp hy with h | h
      · subst h; exact hx
      · exact hs y h⟩

/-- `allMem` with a step that may not apply: `none` as soon as one
element's step answers `none`. -/
def allMem? {α : Type} {P : α → Prop} : (xs : List α) → (∀ x ∈ xs, CM E (Option (PLift (P x)))) →
    CM E (Option (PLift (∀ x ∈ xs, P x)))
  | [], _ => pure (some ⟨fun _ h => by simp at h⟩)
  | x :: xs, k => do
    match ← k x (by simp) with
    | none => pure none
    | some ⟨hx⟩ =>
      match ← allMem? xs (fun y hy => k y (by simp [hy])) with
      | none => pure none
      | some ⟨hs⟩ => pure (some ⟨fun y hy => by
          rcases List.mem_cons.mp hy with h | h
          · subst h; exact hx
          · exact hs y h⟩)

/-! ## By position -/

def allIdxGo {α : Type} : (P : Nat → α → Prop) → (xs : List α) →
    (∀ i x, xs[i]? = some x → CM E (PLift (P i x))) → CM E (PLift (∀ i x, xs[i]? = some x → P i x))
  | _, [], _ => pure ⟨fun _ _ h => by simp at h⟩
  | P, x :: xs, k => do
    let ⟨h0⟩ ← k 0 x (by simp)
    let ⟨hs⟩ ← allIdxGo (fun i y => P (i + 1) y) xs (fun i y hy => k (i + 1) y (by simpa using hy))
    pure ⟨fun i y hy => by
      cases i with
      | zero =>
        simp at hy
        subst hy
        exact h0
      | succ i => exact hs i y (by simpa using hy)⟩

/-- Every position passes its step: `∀ i x, xs[i]? = some x → P i x`. -/
def allIdx {α : Type} {P : Nat → α → Prop} (xs : List α)
    (k : ∀ i x, xs[i]? = some x → CM E (PLift (P i x))) : CM E (PLift (∀ i x, xs[i]? = some x → P i x)) :=
  allIdxGo P xs k

def allIdxGo? {α : Type} : (P : Nat → α → Prop) → (xs : List α) →
    (∀ i x, xs[i]? = some x → CM E (Option (PLift (P i x)))) →
    CM E (Option (PLift (∀ i x, xs[i]? = some x → P i x)))
  | _, [], _ => pure (some ⟨fun _ _ h => by simp at h⟩)
  | P, x :: xs, k => do
    match ← k 0 x (by simp) with
    | none => pure none
    | some ⟨h0⟩ =>
      match ← allIdxGo? (fun i y => P (i + 1) y) xs (fun i y hy => k (i + 1) y (by simpa using hy)) with
      | none => pure none
      | some ⟨hs⟩ => pure (some ⟨fun i y hy => by
          cases i with
          | zero =>
            simp at hy
            subst hy
            exact h0
          | succ i => exact hs i y (by simpa using hy)⟩)

/-- `allIdx` with a step that may not apply. -/
def allIdx? {α : Type} {P : Nat → α → Prop} (xs : List α)
    (k : ∀ i x, xs[i]? = some x → CM E (Option (PLift (P i x)))) :
    CM E (Option (PLift (∀ i x, xs[i]? = some x → P i x))) :=
  allIdxGo? P xs k

/-! ## Along a zip -/

omit [Switch] in
theorem forall_zip_cons {α β : Type} {R : α → β → Prop} {a : α} {t : β} {as : List α}
    {ts : List β} (h : R a t) (hs : ∀ q ∈ as.zip ts, R q.1 q.2) :
    ∀ q ∈ (a :: as).zip (t :: ts), R q.1 q.2 := by
  intro q hq
  rw [List.zip_cons_cons, List.mem_cons] at hq
  rcases hq with hq | hq
  · subst hq; exact h
  · exact hs q hq

/-- Map a step over a list, keeping each result's fact: the results
have the list's length, and the fact holds along the zip. With
`R x t := ∀ o, @Infer o env Γ x t` this is the shape of `Red.iotaSlot`'s
`∀ p ∈ margs.zip tys', Infer env Γ p.1 p.2` with the oracle inside;
`forall_zip_oracle` moves it out. -/
def collect {α β : Type} {R : α → β → Prop} : (xs : List α) → (∀ x ∈ xs, CM E {t : β // R x t}) →
    CM E {ts : List β // ts.length = xs.length ∧ ∀ q ∈ xs.zip ts, R q.1 q.2}
  | [], _ => pure ⟨[], rfl, fun _ h => by simp at h⟩
  | x :: xs, k => do
    let ⟨t, ht⟩ ← k x (by simp)
    let ⟨ts, hl, hs⟩ ← collect xs (fun y hy => k y (by simp [hy]))
    pure ⟨t :: ts, by simp [hl], forall_zip_cons ht hs⟩

omit [Switch] in
theorem forall_zip_nil_left {α β : Type} {R : α → β → Prop} (ts : List β) :
    ∀ q ∈ ([] : List α).zip ts, R q.1 q.2 := by
  simp

omit [Switch] in
theorem forall_zip_nil_right {α β : Type} {R : α → β → Prop} (as : List α) :
    ∀ q ∈ as.zip ([] : List β), R q.1 q.2 := by
  simp

omit [Switch] in
theorem forall_zip_cons_iff {α β : Type} {R : α → β → Prop} {a : α} {t : β} {as : List α}
    {ts : List β} :
    (∀ q ∈ (a :: as).zip (t :: ts), R q.1 q.2) ↔ R a t ∧ ∀ q ∈ as.zip ts, R q.1 q.2 := by
  constructor
  · intro h
    refine ⟨h (a, t) (by simp), fun q hq => h q ?_⟩
    rw [List.zip_cons_cons]
    exact List.mem_cons.mpr (Or.inr hq)
  · intro ⟨h, hs⟩
    exact forall_zip_cons h hs

/-! ## The level oracle outermost

The core's facts quantify over every oracle first (`Der`, `DerEq`);
the fragment's list premises sit under one oracle. -/

omit [Switch] in
/-- Pull the oracle out of a membership fact. -/
theorem forall_mem_oracle {γ : Type} {P : LevelOracle → γ → Prop} {l : List γ}
    (h : ∀ q ∈ l, ∀ o, P o q) : ∀ o, ∀ q ∈ l, P o q :=
  fun o q hq => h q hq o

omit [Switch] in
/-- Push the oracle into a membership fact. -/
theorem mem_forall_oracle {γ : Type} {P : LevelOracle → γ → Prop} {l : List γ}
    (h : ∀ o, ∀ q ∈ l, P o q) : ∀ q ∈ l, ∀ o, P o q :=
  fun q hq o => h o q hq

omit [Switch] in
/-- `collect`'s zip fact with the oracle moved out: the shape
`∀ o, ∀ q ∈ as.zip ts, @Infer o env Γ q.1 q.2` of `inferAll`. -/
theorem forall_zip_oracle {α β : Type} {R : LevelOracle → α → β → Prop} {as : List α}
    {ts : List β} (h : ∀ q ∈ as.zip ts, ∀ o, R o q.1 q.2) : ∀ o, ∀ q ∈ as.zip ts, R o q.1 q.2 :=
  fun o q hq => h q hq o

omit [Switch] in
theorem oracle_zip_nil_left {α β : Type} {R : LevelOracle → α → β → Prop} (ts : List β) :
    ∀ o, ∀ q ∈ ([] : List α).zip ts, R o q.1 q.2 :=
  fun _ => forall_zip_nil_left ts

omit [Switch] in
theorem oracle_zip_cons {α β : Type} {R : LevelOracle → α → β → Prop} {a : α} {t : β}
    {as : List α} {ts : List β} (h : ∀ o, R o a t) (hs : ∀ o, ∀ q ∈ as.zip ts, R o q.1 q.2) :
    ∀ o, ∀ q ∈ (a :: as).zip (t :: ts), R o q.1 q.2 :=
  fun o => forall_zip_cons (h o) (hs o)

omit [Switch] in
/-- A list of pairs (`defEqPairs`), empty. -/
theorem oracle_pairs_nil {α β : Type} {R : LevelOracle → α → β → Prop} :
    ∀ o, ∀ q ∈ ([] : List (α × β)), R o q.1 q.2 :=
  fun _ _ h => by simp at h

omit [Switch] in
/-- A list of pairs (`defEqPairs`), one more pair. -/
theorem oracle_pairs_cons {α β : Type} {R : LevelOracle → α → β → Prop} {p : α × β}
    {ps : List (α × β)} (h : ∀ o, R o p.1 p.2) (hs : ∀ o, ∀ q ∈ ps, R o q.1 q.2) :
    ∀ o, ∀ q ∈ p :: ps, R o q.1 q.2 := by
  intro o q hq
  rcases List.mem_cons.mp hq with hq | hq
  · subst hq; exact h o
  · exact hs o q hq

/-! ## `Forall2` and the zip -/

omit [Switch] in
theorem Forall2.length_eq {α : Type} {rel : α → α → Prop} :
    ∀ {as bs : List α}, Forall2 rel as bs → as.length = bs.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [Forall2.length_eq h]

omit [Switch] in
theorem Forall2.forall_zip {α : Type} {rel : α → α → Prop} :
    ∀ {as bs : List α}, Forall2 rel as bs → ∀ q ∈ as.zip bs, rel q.1 q.2
  | _, _, .nil => forall_zip_nil_left _
  | _, _, .cons h hs => forall_zip_cons h (Forall2.forall_zip hs)

omit [Switch] in
theorem Forall2.of_forall_zip {α : Type} {rel : α → α → Prop} :
    ∀ {as bs : List α}, as.length = bs.length → (∀ q ∈ as.zip bs, rel q.1 q.2) → Forall2 rel as bs
  | [], [], _, _ => .nil
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | _ :: _, _ :: _, hl, h =>
    have h' := forall_zip_cons_iff.mp h
    .cons h'.1 (Forall2.of_forall_zip (by simpa using hl) h'.2)

end ProvedCore
