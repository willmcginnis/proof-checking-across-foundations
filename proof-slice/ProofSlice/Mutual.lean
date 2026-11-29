/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the proof slice, proof-slice 0.1.0 (2026-11-29).
-/
import ProofSlice.Reduce

/-!
# One step further: inference and equality by congruence, mutually

The real core's `infer` and `defEq` call each other: λ-congruence
(`DefEq.lam`) needs the two bodies' inferred types, the fragment's
"certification tax" (`Rules.lean`, `DefEq.lam`), and application needs
`defEq`. Here both are written twice:

* style (b), proof-carrying: `inferC` returns `{T // Der …}` and
  `isDefEqC` returns `Option (PLift (DerEq …))`;
* style (a), prove afterwards: `inferD` returns a type and `defEqD` a
  `Bool`, and `soundD` proves both by one mutual fuel induction.

Equality: equal terms (`DefEq.refl`); otherwise both sides to head
normal form (`whnf`), then at the heads: sorts by the sound level test,
constants by name and levels, variables by index, and congruence for
application, Π and λ (`DefEq.app`, `DefEq.pi`, `DefEq.lam`), wrapped in
`DefEq.redL` and `DefEq.symm` (`defEq_of_whnf`, `Reduce.lean`). No η, no
proof irrelevance, no lazy δ (δ is done eagerly by `whnf`), no ι.
-/

namespace ProofSlice

open Fragment

/-- A sound level-list test: pairwise `levelEqS`. -/
def levelsEqS : List Level → List Level → Bool
  | [], [] => true
  | u :: us, v :: vs => levelEqS u v && levelsEqS us vs
  | [], _ :: _ => false
  | _ :: _, [] => false

theorem eqList_of_levelsEqS [LevelOracle] :
    ∀ {ls ls' : List Level}, levelsEqS ls ls' = true → Level.eqList ls ls' = true
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [levelsEqS, Bool.and_eq_true] at h
    simp [Level.eqList, oracle_eq_of_levelEqS h.1, eqList_of_levelsEqS h.2]
  | [], _ :: _, h => by simp [levelsEqS] at h
  | _ :: _, [], h => by simp [levelsEqS] at h

/-! ## Style (b): proof-carrying -/

mutual

/-- Inference, proof-carrying, with `isDefEqC` for the argument check. -/
def inferC (env : Env) : Nat → (Γ : List Expr) → (e : Expr) → Option {T // Der env Γ e T}
  | 0, _, _ => none
  | _ + 1, Γ, .bvar i =>
    match h : Γ[i]? with
    | some A => some ⟨A.liftN (i + 1), fun _ => .bvar h⟩
    | none => none
  | _ + 1, _, .sort u => some ⟨.sort (.succ u), fun _ => .sort⟩
  | _ + 1, _, .const c ls =>
    match h : env.find? c with
    | some ci =>
      if hl : ls.length = ci.lparams.length then
        some ⟨ci.type.instL ci.lparams ls, fun _ => .const h hl⟩
      else none
    | none => none
  | n + 1, Γ, .app f a =>
    match inferC env n Γ f with
    | some ⟨tf, hf⟩ =>
      match hw : whnf env n tf with
      | .pi A B =>
        match inferC env n Γ a with
        | some ⟨ta, ha⟩ =>
          match isDefEqC env n Γ ta A with
          | some ⟨hd⟩ =>
            some ⟨B.inst a, fun o => .app (hf o) (red_of_whnf_eq hw) (ha o) (hd o)⟩
          | none => none
        | none => none
      | _ => none
    | none => none
  | n + 1, Γ, .lam A b =>
    match inferC env n Γ A with
    | some ⟨s, hs⟩ =>
      match hu : whnf env n s with
      | .sort _ =>
        match inferC env n (A :: Γ) b with
        | some ⟨bt, hb⟩ => some ⟨.pi A bt, fun o => .lam (hs o) (red_of_whnf_eq hu) (hb o)⟩
        | none => none
      | _ => none
    | none => none
  | n + 1, Γ, .pi A B =>
    match inferC env n Γ A with
    | some ⟨s, hs⟩ =>
      match hu : whnf env n s with
      | .sort u =>
        match inferC env n (A :: Γ) B with
        | some ⟨t, ht⟩ =>
          match hv : whnf env n t with
          | .sort v =>
            some ⟨.sort (.imax u v),
              fun o => .pi (hs o) (red_of_whnf_eq hu) (ht o) (red_of_whnf_eq hv)⟩
          | _ => none
        | none => none
      | _ => none
    | none => none
  | n + 1, Γ, .letE T v b =>
    match inferC env n Γ T with
    | some ⟨s, hs⟩ =>
      match hu : whnf env n s with
      | .sort _ =>
        match inferC env n Γ v with
        | some ⟨tv, hv⟩ =>
          match isDefEqC env n Γ tv T with
          | some ⟨hd⟩ =>
            match inferC env n Γ (b.inst v) with
            | some ⟨B, hB⟩ =>
              some ⟨B, fun o => .letE (hs o) (red_of_whnf_eq hu) (hv o) (hd o) (hB o)⟩
            | none => none
          | none => none
        | none => none
      | _ => none
    | none => none

/-- Definitional equality, proof-carrying. -/
def isDefEqC (env : Env) : Nat → (Γ : List Expr) → (a b : Expr) → Option (PLift (DerEq env Γ a b))
  | 0, _, _, _ => none
  | n + 1, Γ, a, b =>
    if h : a = b then some ⟨fun _ => by subst h; exact .refl⟩ else
    match hwa : whnf env n a, hwb : whnf env n b with
    | .sort u, .sort v =>
      if hl : levelEqS u v = true then
        some ⟨fun _ => defEq_of_whnf hwa hwb (.sort (oracle_eq_of_levelEqS hl))⟩
      else none
    | .const c ls, .const c' ls' =>
      if hc : c = c' then
        if hl : levelsEqS ls ls' = true then
          some ⟨fun _ => by subst hc; exact defEq_of_whnf hwa hwb (.const (eqList_of_levelsEqS hl))⟩
        else none
      else none
    | .bvar i, .bvar j =>
      if hij : i = j then some ⟨fun _ => by subst hij; exact defEq_of_whnf hwa hwb .refl⟩ else none
    | .app f₁ a₁, .app f₂ a₂ =>
      match isDefEqC env n Γ f₁ f₂, isDefEqC env n Γ a₁ a₂ with
      | some ⟨hf⟩, some ⟨ha⟩ => some ⟨fun o => defEq_of_whnf hwa hwb (.app (hf o) (ha o))⟩
      | _, _ => none
    | .pi A₁ B₁, .pi A₂ B₂ =>
      match isDefEqC env n Γ A₁ A₂, isDefEqC env n (A₂ :: Γ) B₁ B₂ with
      | some ⟨hA⟩, some ⟨hB⟩ => some ⟨fun o => defEq_of_whnf hwa hwb (.pi (hA o) (hB o))⟩
      | _, _ => none
    | .lam A₁ b₁, .lam A₂ b₂ =>
      -- `DefEq.lam`: the domains, the bodies, and the bodies' types (the certification tax)
      match isDefEqC env n Γ A₁ A₂, isDefEqC env n (A₂ :: Γ) b₁ b₂,
          inferC env n (A₂ :: Γ) b₁, inferC env n (A₂ :: Γ) b₂ with
      | some ⟨hA⟩, some ⟨hb⟩, some ⟨t₁, ht₁⟩, some ⟨t₂, ht₂⟩ =>
        match isDefEqC env n (A₂ :: Γ) t₁ t₂ with
        | some ⟨ht⟩ =>
          some ⟨fun o => defEq_of_whnf hwa hwb (.lam (hA o) (hb o) (ht₁ o) (ht₂ o) (ht o))⟩
        | none => none
      | _, _, _, _ => none
    | _, _ => none

end

theorem inferC_sound [LevelOracle] {env : Env} {n : Nat} {Γ : List Expr} {e : Expr}
    {x : {T // Der env Γ e T}} (_ : inferC env n Γ e = some x) : Infer env Γ e x.1 :=
  x.2 inferInstance

theorem isDefEqC_sound [LevelOracle] {env : Env} {n : Nat} {Γ : List Expr} {a b : Expr}
    {p : PLift (DerEq env Γ a b)} (_ : isDefEqC env n Γ a b = some p) : DefEq env Γ a b :=
  p.down inferInstance

/-! ## Style (a): prove afterwards -/

mutual

/-- Inference, a plain function, with `defEqD` for the argument check. -/
def inferD (env : Env) : Nat → List Expr → Expr → Option Expr
  | 0, _, _ => none
  | _ + 1, Γ, .bvar i =>
    match Γ[i]? with
    | some A => some (A.liftN (i + 1))
    | none => none
  | _ + 1, _, .sort u => some (.sort (.succ u))
  | _ + 1, _, .const c ls =>
    match env.find? c with
    | some ci => if ls.length = ci.lparams.length then some (ci.type.instL ci.lparams ls) else none
    | none => none
  | n + 1, Γ, .app f a =>
    match inferD env n Γ f with
    | some tf =>
      match whnf env n tf with
      | .pi A B =>
        match inferD env n Γ a with
        | some ta => if defEqD env n Γ ta A then some (B.inst a) else none
        | none => none
      | _ => none
    | none => none
  | n + 1, Γ, .lam A b =>
    match inferD env n Γ A with
    | some s =>
      match whnf env n s with
      | .sort _ =>
        match inferD env n (A :: Γ) b with
        | some bt => some (.pi A bt)
        | none => none
      | _ => none
    | none => none
  | n + 1, Γ, .pi A B =>
    match inferD env n Γ A with
    | some s =>
      match whnf env n s with
      | .sort u =>
        match inferD env n (A :: Γ) B with
        | some t =>
          match whnf env n t with
          | .sort v => some (.sort (.imax u v))
          | _ => none
        | none => none
      | _ => none
    | none => none
  | n + 1, Γ, .letE T v b =>
    match inferD env n Γ T with
    | some s =>
      match whnf env n s with
      | .sort _ =>
        match inferD env n Γ v with
        | some tv => if defEqD env n Γ tv T then inferD env n Γ (b.inst v) else none
        | none => none
      | _ => none
    | none => none

/-- Definitional equality, a plain function. -/
def defEqD (env : Env) : Nat → List Expr → Expr → Expr → Bool
  | 0, _, _, _ => false
  | n + 1, Γ, a, b =>
    if a = b then true else
    match whnf env n a, whnf env n b with
    | .sort u, .sort v => levelEqS u v
    | .const c ls, .const c' ls' => decide (c = c') && levelsEqS ls ls'
    | .bvar i, .bvar j => decide (i = j)
    | .app f₁ a₁, .app f₂ a₂ => defEqD env n Γ f₁ f₂ && defEqD env n Γ a₁ a₂
    | .pi A₁ B₁, .pi A₂ B₂ => defEqD env n Γ A₁ A₂ && defEqD env n (A₂ :: Γ) B₁ B₂
    | .lam A₁ b₁, .lam A₂ b₂ =>
      match inferD env n (A₂ :: Γ) b₁, inferD env n (A₂ :: Γ) b₂ with
      | some t₁, some t₂ =>
        defEqD env n Γ A₁ A₂ && defEqD env n (A₂ :: Γ) b₁ b₂ && defEqD env n (A₂ :: Γ) t₁ t₂
      | _, _ => false
    | _, _ => false

end

section ProofsD

variable [LevelOracle] {env : Env}

/-- The mutual induction hypothesis at fuel `n`. -/
abbrev SoundD (env : Env) (n : Nat) : Prop :=
  (∀ {Γ : List Expr} {e T : Expr}, inferD env n Γ e = some T → Infer env Γ e T) ∧
  (∀ {Γ : List Expr} {a b : Expr}, defEqD env n Γ a b = true → DefEq env Γ a b)

theorem soundD_infer {n : Nat} (ih : SoundD env n) {Γ : List Expr} {e T : Expr}
    (h : inferD env (n + 1) Γ e = some T) : Infer env Γ e T := by
  cases e with
  | bvar _ =>
    simp only [inferD] at h
    split at h
    · rename_i _ hA
      cases h
      exact .bvar hA
    · cases h
  | sort _ =>
    simp only [inferD] at h
    cases h
    exact .sort
  | const _ _ =>
    simp only [inferD] at h
    split at h
    · rename_i _ hci
      split at h
      · rename_i hl
        cases h
        exact .const hci hl
      · cases h
    · cases h
  | app _ _ =>
    simp only [inferD] at h
    split at h
    · rename_i _ htf
      split at h
      · rename_i _ _ hw
        split at h
        · rename_i _ hta
          split at h
          · rename_i hd
            cases h
            exact .app (ih.1 htf) (red_of_whnf_eq hw) (ih.1 hta) (ih.2 hd)
          · cases h
        · cases h
      · cases h
    · cases h
  | lam _ _ =>
    simp only [inferD] at h
    split at h
    · rename_i _ hs
      split at h
      · rename_i _ hu
        split at h
        · rename_i _ hbt
          cases h
          exact .lam (ih.1 hs) (red_of_whnf_eq hu) (ih.1 hbt)
        · cases h
      · cases h
    · cases h
  | pi _ _ =>
    simp only [inferD] at h
    split at h
    · rename_i _ hs
      split at h
      · rename_i _ hu
        split at h
        · rename_i _ ht
          split at h
          · rename_i _ hv
            cases h
            exact .pi (ih.1 hs) (red_of_whnf_eq hu) (ih.1 ht) (red_of_whnf_eq hv)
          · cases h
        · cases h
      · cases h
    · cases h
  | letE _ _ _ =>
    simp only [inferD] at h
    split at h
    · rename_i _ hs
      split at h
      · rename_i _ hu
        split at h
        · rename_i _ htv
          split at h
          · rename_i hd
            exact .letE (ih.1 hs) (red_of_whnf_eq hu) (ih.1 htv) (ih.2 hd) (ih.1 h)
          · cases h
        · cases h
      · cases h
    · cases h

theorem soundD_defEq {n : Nat} (ih : SoundD env n) {Γ : List Expr} {a b : Expr}
    (h : defEqD env (n + 1) Γ a b = true) : DefEq env Γ a b := by
  simp only [defEqD] at h
  split at h
  · rename_i hab
    subst hab
    exact .refl
  · generalize hwa : whnf env n a = a' at h
    generalize hwb : whnf env n b = b' at h
    refine defEq_of_whnf hwa hwb ?_
    cases a' <;> cases b' <;> simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true] at h
    case sort.sort u v => exact .sort (oracle_eq_of_levelEqS h)
    case const.const c ls c' ls' =>
      obtain ⟨rfl, hl⟩ := h
      exact .const (eqList_of_levelsEqS hl)
    case bvar.bvar i j =>
      subst h
      exact .refl
    case app.app f₁ a₁ f₂ a₂ => exact .app (ih.2 h.1) (ih.2 h.2)
    case pi.pi A₁ B₁ A₂ B₂ => exact .pi (ih.2 h.1) (ih.2 h.2)
    case lam.lam A₁ b₁ A₂ b₂ =>
      cases ht₁ : inferD env n (A₂ :: Γ) b₁ with
      | none => rw [ht₁] at h; simp at h
      | some t₁ =>
        cases ht₂ : inferD env n (A₂ :: Γ) b₂ with
        | none => rw [ht₁, ht₂] at h; simp at h
        | some t₂ =>
          rw [ht₁, ht₂] at h
          simp only [Bool.and_eq_true] at h
          obtain ⟨⟨hA, hb⟩, ht⟩ := h
          exact .lam (ih.2 hA) (ih.2 hb) (ih.1 ht₁) (ih.1 ht₂) (ih.2 ht)

end ProofsD

/-- **Style (a), mutual, the theorem**: both functions' answers are
derivations, by one fuel induction. -/
theorem soundD [LevelOracle] (env : Env) : ∀ n, SoundD env n
  | 0 => ⟨fun h => by simp [inferD] at h, fun h => by simp [defEqD] at h⟩
  | n + 1 => ⟨soundD_infer (soundD env n), soundD_defEq (soundD env n)⟩

end ProofSlice
