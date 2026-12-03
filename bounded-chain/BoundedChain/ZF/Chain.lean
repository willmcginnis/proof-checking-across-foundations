/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-chain.

-/
import BoundedChain.ZF.Chain3

/-!
# Bounded universe chains in `ZFSet`, generic in the bound

`IsChain N c` says that `c : ℕ → ZFSet.{w}` is a universe chain up to the bound `N`: `c 0` is the
set of truth values `univ0`, each `c n` with `1 ≤ n ≤ N` is a stage (`IsStage`: transitive,
closed under pairing, union, power set, images, containing ω), and each `c n` with `n < N` is a
member of `c (n + 1)`. Above `N` nothing is asked.

* `isChain_zero`: the chain of length 0, in any `ZFSet.{w}`;
* `liftChain N c` and `isChain_lift : IsChain N c → IsChain (N + 1) (liftChain N c)`: one Lean
  universe up, `univ0` at 0, the copies `lift1 (c n)` at `1 … N`, the embedded lower universe
  `U.{w}` at `N + 1`, `∅` above. So a chain of length `N` exists in `ZFSet.{u+N}` for each
  numeral `N`, by `N` steps;
* `isChain_chain3 : IsChain 3 chain3`, `chain4 := liftChain 3 chain3` in `ZFSet.{u+4}`,
  `isChain_chain4 : IsChain 4 chain4`;
* the chain laws the bounded classes ask, for any chain: `IsChain.mono` (cumulativity up to the
  bound), `IsChain.mem_of_lt`, `IsChain.trans` (positive stages are transitive), `IsChain.mem_zero`,
  `IsChain.pt_not_mem_zero`, `IsChain.sep_mem` (separation, also at index 0).
-/

namespace Route3

open ZFSet

universe u w

/-- A universe chain in `ZFSet.{w}` up to the bound `N`. -/
structure IsChain (N : ℕ) (c : ℕ → ZFSet.{w}) : Prop where
  /-- `c 0` is the set of truth values, the subsets of `{pt3}`. -/
  zero : c 0 = univ0
  /-- The positive indices up to the bound are stages. -/
  stage : ∀ n, 1 ≤ n → n ≤ N → IsStage (c n)
  /-- Below the bound, each index is a member of the next. -/
  mem_succ : ∀ n, n < N → c n ∈ c (n + 1)

namespace IsChain

variable {N : ℕ} {c : ℕ → ZFSet.{w}}

theorem stageOf (hc : IsChain N c) {n : ℕ} (h0 : n ≠ 0) (hn : n ≤ N) : IsStage (c n) :=
  hc.stage n (by omega) hn

theorem step (hc : IsChain N c) {n : ℕ} (hn : n < N) {x : ZFSet.{w}} (hx : x ∈ c n) :
    x ∈ c (n + 1) :=
  (hc.stage (n + 1) (by omega) (by omega)).trans (hc.mem_succ n hn) hx

/-- Cumulativity up to the bound. -/
theorem mono (hc : IsChain N c) {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ N) {x : ZFSet.{w}}
    (hx : x ∈ c m) : x ∈ c n := by
  induction hmn with
  | refl => exact hx
  | step hle ih => exact hc.step (by omega) (ih (by omega))

/-- A lower index is a member of a higher one, up to the bound. -/
theorem mem_of_lt (hc : IsChain N c) {m n : ℕ} (hmn : m < n) (hn : n ≤ N) : c m ∈ c n :=
  hc.mono (m := m + 1) (by omega) hn (hc.mem_succ m (by omega))

/-- The positive stages up to the bound are transitive. -/
theorem trans (hc : IsChain N c) {n : ℕ} (h0 : n ≠ 0) (hn : n ≤ N) {A x : ZFSet.{w}}
    (hA : A ∈ c n) (hx : x ∈ A) : x ∈ c n :=
  (hc.stageOf h0 hn).trans hA hx

theorem mem_zero (hc : IsChain N c) {T : ZFSet.{w}} : T ∈ c 0 ↔ ∀ z, z ∈ T → z = pt3 := by
  rw [hc.zero]
  exact mem_univ0

theorem pt_not_mem_zero (hc : IsChain N c) : (pt3 : ZFSet.{w}) ∉ c 0 := by
  rw [hc.zero]
  exact pt3_not_mem_univ0

/-- Separation up to the bound, index 0 included. -/
theorem sep_mem (hc : IsChain N c) {n : ℕ} {A : ZFSet.{w}} {P : ZFSet.{w} → Prop} (hn : n ≤ N)
    (hA : A ∈ c n) : ZFSet.sep P A ∈ c n := by
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    rw [hc.mem_zero] at hA ⊢
    intro z hz
    exact hA z (ZFSet.mem_sep.1 hz).1
  · exact (hc.stage n (by omega) hn).sep_mem P hA

end IsChain

/-- The chain of length 0: only the truth values. -/
theorem isChain_zero : IsChain 0 (fun _ => (univ0 : ZFSet.{w})) where
  zero := rfl
  stage := fun _ h1 h0 => absurd h0 (by omega)
  mem_succ := fun n h => absurd h (Nat.not_lt_zero n)

/-! ## One Lean universe up -/

/-- The chain `c` (bound `N`, in `ZFSet.{w}`) carried one Lean universe up and extended by one
stage: `univ0` at 0, `lift1 (c n)` at `1 … N`, the embedded lower universe `U.{w}` at `N + 1`,
`∅` above. -/
noncomputable def liftChain (N : ℕ) (c : ℕ → ZFSet.{w}) (n : ℕ) : ZFSet.{w+1} :=
  if n = 0 then univ0 else if n ≤ N then lift1 (c n) else if n = N + 1 then U.{w} else ∅

section lift

variable {N : ℕ} {c : ℕ → ZFSet.{w}}

theorem liftChain_zero : liftChain N c 0 = univ0 := by
  unfold liftChain
  rw [ite_eq_left (rfl : (0 : ℕ) = 0)]

theorem liftChain_of_le {n : ℕ} (h1 : 1 ≤ n) (h : n ≤ N) : liftChain N c n = lift1 (c n) := by
  have h0 : ¬ (n = 0) := by omega
  unfold liftChain
  rw [ite_eq_right h0, ite_eq_left h]

theorem liftChain_top : liftChain N c (N + 1) = U.{w} := by
  have h0 : ¬ (N + 1 = 0) := by omega
  have h1 : ¬ (N + 1 ≤ N) := by omega
  unfold liftChain
  rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left (rfl : N + 1 = N + 1)]

theorem liftChain_stage (hc : IsChain N c) :
    ∀ n, 1 ≤ n → n ≤ N + 1 → IsStage (liftChain N c n) := by
  intro n h1 h2
  by_cases h : n ≤ N
  · rw [liftChain_of_le h1 h]
    exact isStage_lift1 (hc.stage n h1 h)
  · have e : n = N + 1 := by omega
    rw [e, liftChain_top]
    exact isStage_U

/-- **The step**: a chain of length `N` in `ZFSet.{w}` gives one of length `N + 1` in
`ZFSet.{w+1}`. -/
theorem isChain_lift (hc : IsChain N c) : IsChain (N + 1) (liftChain N c) where
  zero := liftChain_zero
  stage := liftChain_stage hc
  mem_succ := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      rw [liftChain_zero]
      exact (liftChain_stage hc 1 (Nat.le_refl 1) (by omega)).univ0_mem
    · by_cases h : n + 1 ≤ N
      · have e1 : liftChain N c n = lift1 (c n) := liftChain_of_le (by omega) (by omega)
        have e2 : liftChain N c (n + 1) = lift1 (c (n + 1)) := liftChain_of_le (by omega) h
        rw [e1, e2]
        exact lift1_mem_lift1.2 (hc.mem_succ n (by omega))
      · have e : n = N := by omega
        rw [e]
        have e1 : liftChain N c N = lift1 (c N) := liftChain_of_le (by omega) (Nat.le_refl N)
        rw [e1, liftChain_top]
        exact lift1_mem_U _

end lift

/-! ## The chains of length 3 and 4 -/

/-- The moved `chain3` (`ZF/Chain3.lean`) is a chain up to 3, in `ZFSet.{u+3}`. -/
theorem isChain_chain3 : IsChain 3 chain3.{u} where
  zero := rfl
  stage := chain3_stage
  mem_succ := chain3_mem_succ

/-- The chain up to 4, in `ZFSet.{u+4}`: `chain3` carried one Lean universe up, by the step. -/
noncomputable def chain4 : ℕ → ZFSet.{u+4} := liftChain 3 chain3.{u}

theorem isChain_chain4 : IsChain 4 chain4.{u} := isChain_lift isChain_chain3

/-- At `u = 0`: four stages above the truth values in `ZFSet.{4} : Type 5`. -/
example : IsChain 4 chain4.{0} := isChain_chain4

end Route3
