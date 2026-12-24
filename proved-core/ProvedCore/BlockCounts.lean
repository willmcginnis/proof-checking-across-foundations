/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.12.1 (2026-12-23). New: the numbers that a block's records state, and the block that was read off them.
-/
import ProvedCore.InductSpec

/-!
# The numbers a block's records state

`specOfE` reads a block (`IndSpec`) off an inductive record. `specOfE_counts`: the type's number of parameters, the recursor's number of indices and each constructor's number of fields are those of the block that was read:
the records that state others are refused there.
-/

namespace ProvedCore

open Fragment
open Checker.Translate (FIndType FCtor FRec FRule)

namespace InductSpec

theorem ef_bind {α β : Type} {x : EF α} {f : α → EF β} {b : β} : (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => constructor
               · intro h; cases h
               · rintro ⟨a, h, -⟩; cases h
  | ok a => constructor
            · intro h; exact ⟨a, rfl, h⟩
            · rintro ⟨a', h, h'⟩; cases h; exact h'

/-- A test that ends the reading when it fails (`unless c do x`), and what comes after it. -/
theorem ef_unless {β : Type} {c : Prop} [Decidable c] {x : EF PUnit} {f : PUnit → EF β} {b : β} (hx : ∀ u, x ≠ .ok u)
    (h : (if c then f ⟨⟩ else x >>= f) = .ok b) : c ∧ f ⟨⟩ = .ok b := by
  split at h
  · rename_i hc; exact ⟨hc, h⟩
  · obtain ⟨a, h, -⟩ := ef_bind.1 h
    exact absurd h (hx a)

theorem eReject_ne {α : Type} (m : String) (a : α) : (eReject m : EF α) ≠ .ok a := by intro h; cases h
theorem eDecline_ne {α : Type} (m : String) (a : α) : (eDecline m : EF α) ≠ .ok a := by intro h; cases h

theorem fieldsLoop_length (I : Name) (lvls : List Level) (nP nI : Nat) : ∀ (Ds : List Expr) (k : Nat) (acc : List Field) (p : Option Fail) (r : List Field × Option Fail),
    (fieldsLoop (m := EF) (pure ()) I lvls nP nI k Ds acc p) = .ok r → r.1.length = acc.length + Ds.length
  | [], k, acc, p, r, h => by cases h; rfl
  | D :: Ds, k, acc, p, r, h => by
    rw [fieldsLoop] at h
    obtain ⟨x, -, h⟩ := ef_bind.1 h
    cases x with
    | ok f => have := fieldsLoop_length I lvls nP nI Ds _ _ _ r h; simp at this ⊢; omega
    | error f => have := fieldsLoop_length I lvls nP nI Ds _ _ _ r h; simp at this ⊢; omega

theorem ctorSpec_fields {I : Name} {lvls : List Level} {fp : List Expr} {nP nI j : Nat} {cr : FCtor} {s : CtorSpec}
    (h : ctorSpec (m := EF) (pure ()) I lvls fp nP nI j cr = .ok s) : s.fields.length = cr.numFields := by
  unfold ctorSpec at h
  obtain ⟨⟨doms, body⟩, -, h⟩ := ef_bind.1 h
  obtain ⟨h1, h⟩ := ef_unless (eReject_ne _) h
  obtain ⟨-, h⟩ := ef_unless (eReject_ne _) h
  have h1 : cr.numFields + nP = doms.length := by simpa using h1
  -- the claims `cidx` and `induct`, if they are made
  cases hc : cr.cidx <;> cases hi : cr.claimedInduct <;> simp only [hc, hi] at h
  case' none.some => obtain ⟨-, h⟩ := ef_unless (eReject_ne _) h
  case' some.none => obtain ⟨-, h⟩ := ef_unless (eReject_ne _) h
  case' some.some => obtain ⟨-, h⟩ := ef_unless (eReject_ne _) h; obtain ⟨-, h⟩ := ef_unless (eReject_ne _) h
  all_goals
    obtain ⟨x, -, h⟩ := ef_bind.1 h
    split at h
    all_goals
      obtain ⟨p₁, -, h⟩ := ef_bind.1 h
      obtain ⟨y, -, h⟩ := ef_bind.1 h
      split at h
      all_goals
        obtain ⟨z, -, h⟩ := ef_bind.1 h
        obtain ⟨⟨fs, p₃⟩, h2, h⟩ := ef_bind.1 h
        have h3 := fieldsLoop_length _ _ _ _ _ _ _ _ _ h2
        cases p₃ with
        | some f => cases h
        | none =>
          cases h
          simp only [List.length_nil, List.length_drop] at h3
          show fs.length = _
          omega

/-- A block with one constructor is read off that constructor's record. -/
theorem ctorLoop_one {I : Name} {ps : List Name} {lvls : List Level} {fp : List Expr} {nP nI : Nat} {cs : List FCtor} {cn : Name} {j : Nat} {r : List CtorSpec × Option Fail}
    (h : ctorLoop (m := EF) (pure ()) I ps lvls fp nP nI cs [(cn, j)] [] none = .ok r) (hr : r.2 = none) :
    ∃ cr c, cs.find? (·.c.name == cn) = some cr ∧ r.1 = [c] ∧ c.fields.length = cr.numFields := by
  rw [ctorLoop] at h
  split at h
  · rename_i cr hf
    obtain ⟨-, h⟩ := ef_unless (eReject_ne _) h
    obtain ⟨-, h⟩ := ef_unless (eDecline_ne _) h
    obtain ⟨x, hx, h⟩ := ef_bind.1 h
    cases x with
    | error f => cases h; cases hr
    | ok c =>
      cases h
      refine ⟨cr, c, hf, rfl, ctorSpec_fields (j := j) (I := I) (lvls := lvls) (fp := fp) (nP := nP) (nI := nI) ?_⟩
      revert hx
      show soft (m := EF) _ = _ → _
      cases ctorSpec (m := EF) (pure ()) I lvls fp nP nI j cr with
      | ok a => intro h; cases h; rfl
      | error f => intro h; cases f <;> cases h
  · exact absurd h (eReject_ne _ _)

theorem blockSpec_counts {t : FIndType} {cs : List FCtor} {r : FRec} {S : IndBase} (h : blockSpec (m := EF) (pure ()) t cs r = .ok S) :
    S.params.length = t.numParams ∧ S.indices.length = r.numIndices ∧
      ∀ cn, t.ctors = [cn] → ∃ cr c, cs.find? (·.c.name == cn) = some cr ∧ S.ctors = [c] ∧ c.fields.length = cr.numFields := by
  unfold blockSpec at h
  obtain ⟨⟨doms, body⟩, -, h⟩ := ef_bind.1 h
  dsimp only at h
  split at h
  · obtain ⟨h1, h⟩ := ef_unless (eReject_ne _) h
    obtain ⟨-, h⟩ := ef_unless (eReject_ne _) h
    obtain ⟨-, h⟩ := ef_unless (eReject_ne _) h
    obtain ⟨-, h⟩ := ef_unless (eDecline_ne _) h
    obtain ⟨-, h⟩ := ef_unless (eReject_ne _) h
    obtain ⟨-, h⟩ := ef_unless (eReject_ne _) h
    obtain ⟨-, h⟩ := ef_unless (eReject_ne _) h
    obtain ⟨h2, h⟩ := ef_unless (eReject_ne _) h
    obtain ⟨⟨large, elim⟩, -, h⟩ := ef_bind.1 h
    obtain ⟨⟨specs, pend⟩, h3, h⟩ := ef_bind.1 h
    cases pend with
    | some f => cases h
    | none =>
      cases h
      have h1 : t.numParams ≤ doms.length := by simpa using h1
      have h2 : r.numIndices = doms.length - t.numParams := by simpa using h2
      refine ⟨by simp; omega, by simp [h2], fun cn hcn => ?_⟩
      rw [hcn] at h3
      exact ctorLoop_one h3 rfl
  · exact absurd h (eDecline_ne _ _)

end InductSpec

/-- **The numbers a block's records state are those of the block read off them.** -/
theorem specOfE_counts {t : FIndType} {cs : List FCtor} {r : FRec} {S : IndSpec} (h : specOfE [t] cs [r] = .ok S) :
    S.nP = t.numParams ∧ S.nI = r.numIndices ∧
      ∀ cn, t.ctors = [cn] → ∃ cr c, cs.find? (·.c.name == cn) = some cr ∧ S.ctors = [c] ∧ c.fields.length = cr.numFields := by
  unfold specOfE at h
  cases hb : InductSpec.specBase (m := Except Fail) (pure ()) [t] cs [r] with
  | error e => rw [hb] at h; cases h
  | ok b =>
    rw [hb] at h
    cases h
    unfold InductSpec.specBase at hb
    dsimp only at hb
    split at hb
    · exact InductSpec.blockSpec_counts hb
    · exact absurd hb (InductSpec.eReject_ne _ _)

end ProvedCore
