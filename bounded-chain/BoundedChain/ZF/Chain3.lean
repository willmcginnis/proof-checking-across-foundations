/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-chain.

-/
import BoundedChain.ZF.Stage

/-!
# The bounded chain `univ 0 … univ 3` for the first subject

Part of bounded-chain: the bounded classes' instance in `ZFSet`
(`BoundedChain/ZF/Instance.lean`) rests on this chain (`univ` of `instUnivLibB3` is `chain3`).
Written first as a scratch experiment. With
the subject's census (top stage index N = 3,
this project's level census script, not published), the chain the bounded class needs is `univ 0 … univ 3`. Here it
is, in `ZFSet.{u+3}` (so `ZFSet.{3} : Type 4` at `u = 0`), with the chain laws of con-leche's
`SetLib`/`UnivLib` restricted to the bound:

* `univ 0` is the set of subsets of `{pt}`, `pt := {{∅}}` (`mem_univ0`, `pt3_not_mem_univ0`);
* `univ 1`, `univ 2`, `univ 3` are the copies of `ZFSet.{u}`, `ZFSet.{u+1}`, `ZFSet.{u+2}`, each a
  stage (`chain3_stage`: transitive, pairing, union, power set, images, ω; separation derived);
* each is a member of the next below the bound (`chain3_mem_succ`), and they are cumulative
  below the bound (`chain3_mono`);
* separation at `univ 0` (`chain3_sep0`), the one closure law the class states at `n = 0`.

Above the bound, `univ n := ∅`: the bounded class states no law there.

Moved here from a scratch directory when
`bounded-chain/BoundedChain/ZF/` was added: declarations and the namespace
`Route3` unchanged; the import renamed; the trailing axioms-printing commands removed
(the build script prints axioms instead).
-/

namespace Route3

open ZFSet

universe u w

/-- The point, `{{∅}}`. -/
noncomputable def pt3 : ZFSet.{w} := {{∅}}

/-- The truth values: the subsets of `{pt}`, that is `∅` and `{pt}`. -/
noncomputable def univ0 : ZFSet.{w} := {∅, {pt3}}

theorem mem_univ0 {T : ZFSet.{w}} : T ∈ univ0 ↔ ∀ z ∈ T, z = pt3 := by
  unfold univ0
  rw [ZFSet.mem_pair]
  constructor
  · rintro (rfl | rfl) z hz
    · exact absurd hz (ZFSet.notMem_empty z)
    · exact ZFSet.mem_singleton.1 hz
  · intro h
    by_cases hp : pt3 ∈ T
    · right
      ext z
      rw [ZFSet.mem_singleton]
      constructor
      · exact h z
      · intro e
        rw [e]
        exact hp
    · left
      ext z
      constructor
      · intro hz
        exact absurd (by rw [← h z hz]; exact hz) hp
      · intro hz
        exact absurd hz (ZFSet.notMem_empty z)

theorem pt3_not_mem_univ0 : (pt3 : ZFSet.{w}) ∉ univ0 := by
  intro hp
  have h1 : ({∅} : ZFSet.{w}) = {{∅}} := mem_univ0.1 hp {∅} (ZFSet.mem_singleton.2 rfl)
  have h2 : (∅ : ZFSet.{w}) = {∅} := ZFSet.singleton_inj.1 h1
  have h3 : (∅ : ZFSet.{w}) ∈ ({∅} : ZFSet.{w}) := ZFSet.mem_singleton.2 rfl
  rw [← h2] at h3
  exact ZFSet.notMem_empty _ h3

theorem IsStage.empty_mem {S : ZFSet.{w}} (h : IsStage S) : (∅ : ZFSet.{w}) ∈ S := by
  have e : ZFSet.sep (fun _ => False) vomega = (∅ : ZFSet.{w}) := by
    ext z
    simp
  rw [← e]
  exact h.sep_mem _ h.omega

theorem IsStage.sing_mem {S : ZFSet.{w}} (h : IsStage S) {a : ZFSet.{w}} (ha : a ∈ S) :
    ({a} : ZFSet.{w}) ∈ S := by
  rw [← ZFSet.pair_eq_singleton]
  exact h.pair ha ha

theorem IsStage.univ0_mem {S : ZFSet.{w}} (h : IsStage S) : (univ0 : ZFSet.{w}) ∈ S :=
  h.pair h.empty_mem (h.sing_mem (h.sing_mem (h.sing_mem h.empty_mem)))

/-- The chain `univ 0 … univ 3` in `ZFSet.{u+3}`; `∅` above the bound. -/
noncomputable def chain3 : ℕ → ZFSet.{u+3}
  | 0 => univ0
  | 1 => lift1 (lift1 U.{u})
  | 2 => lift1 U.{u+1}
  | 3 => U.{u+2}
  | _ => ∅

theorem chain3_stage : ∀ n : ℕ, 1 ≤ n → n ≤ 3 → IsStage (chain3.{u} n)
  | 0, h, _ => absurd h (by omega)
  | 1, _, _ => isStage_lift1 (isStage_lift1 isStage_U)
  | 2, _, _ => isStage_lift1 isStage_U
  | 3, _, _ => isStage_U
  | n + 4, _, h => absurd h (by omega)

theorem chain3_mem_succ : ∀ n : ℕ, n < 3 → chain3.{u} n ∈ chain3.{u} (n + 1)
  | 0, _ => (chain3_stage 1 (by omega) (by omega)).univ0_mem
  | 1, _ => lift1_mem_lift1.2 (lift1_mem_U _)
  | 2, _ => lift1_mem_U _
  | n + 3, h => absurd h (by omega)

theorem chain3_step {n : ℕ} (hn : n < 3) {x : ZFSet.{u+3}} (hx : x ∈ chain3.{u} n) :
    x ∈ chain3.{u} (n + 1) :=
  (chain3_stage (n + 1) (by omega) (by omega)).trans (chain3_mem_succ n hn) hx

theorem chain3_mono {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ 3) {x : ZFSet.{u+3}}
    (hx : x ∈ chain3.{u} m) : x ∈ chain3.{u} n := by
  induction hmn with
  | refl => exact hx
  | step hle ih => exact chain3_step (by omega) (ih (by omega))

theorem chain3_mem_zero {T : ZFSet.{u+3}} : T ∈ chain3.{u} 0 ↔ ∀ z ∈ T, z = pt3 := mem_univ0

theorem chain3_pt_not_mem_zero : (pt3 : ZFSet.{u+3}) ∉ chain3.{u} 0 := pt3_not_mem_univ0

theorem chain3_sep0 {A : ZFSet.{u+3}} (hA : A ∈ chain3.{u} 0) (p : ZFSet.{u+3} → Prop) :
    ZFSet.sep p A ∈ chain3.{u} 0 := by
  rw [chain3_mem_zero] at hA ⊢
  intro z hz
  exact hA z (ZFSet.mem_sep.1 hz).1

/-- The chain for the first subject at `u = 0`: four stages in `ZFSet.{3} : Type 4`. -/
example : IsStage (chain3.{0} 3) := chain3_stage 3 (by omega) (by omega)

end Route3
