/-
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: `kpair`, `mem_upair_left` and `mem_upair_right` below are con-leche's, and `sing_inj` and `kpair_inj` state its
lemmas of those names, ConLeche/SetTheory/Derive/Pair.lean; `numeral_mem_univ` is its `nat_mem_univ`, whitepaper/Fragment/IndSem.lean;
the lemmas `indLibOfUnivLib` is made of state the laws of its class `IndLib`, whitepaper/Fragment/IndLib.lean, for the tuples and
tags defined here. All at con-leche 4d39834, Apache-2.0, modified: written for the fragment's `UnivLib`, most proofs new.)
Part of proved-core 0.4.0.
-/
import Fragment.IndLib

/-!
# The inductive-type library from the universes

`indLibOfUnivLib V` builds the fragment's `IndLib V` (`whitepaper/Fragment/IndLib.lean` at
con-leche 4d39834) from any `UnivLib V`, using nothing but the `UnivLib` interface: its
`toUnivLib` is the given instance itself (`indLibOfUnivLib_toUnivLib`, by `rfl`), so the
instance is for the same structure on `V`, not another one. So the library for inductive
types costs nothing beyond the universes.

* **Tuples** are nested Kuratowski pairs ending in `UnivLib.empty`:
  `ktuple [] = empty`, `ktuple (x :: xs) = kpair x (ktuple xs)`, with
  `kpair a b = upair (sing a) (upair a b)`. The pair follows con-leche's
  `kpair`/`kpair_inj` (`ConLeche/SetTheory/Derive/Pair.lean`, Apache-2.0); the proofs
  here are written against the fragment's `UnivLib` laws.
* **Tags** are `ktag i x = upair fresh (kpair (nat i) x)`, where `fresh` is the Russell set
  of `binUnion pt (sUnion pt)`: the members of that set that are not members of themselves.
  By Russell's argument `fresh` is not a member of `binUnion pt (sUnion pt)`, so a tag
  (which has `fresh` as a member) is neither the point nor a member of it. No choice is used
  to pick `fresh`.

Also here, from `SetLib V` alone: `univ_not_mem_self` and `univ_injective`. The class forces
infinitely many pairwise distinct universes, each a member of the next: a machine-checked
piece of the written argument in README.md, "Why the assumption is not removed".
-/

namespace ProvedCore.IndModel

open Fragment SetLib UnivLib

universe u

/-! ## From `SetLib` alone: the universes are pairwise distinct -/

section SetLibFacts

variable {V : Type u} [SetLib V]

/-- Russell's set below `A`: the members of `A` that are not members of themselves. -/
def russell (A : V) : V := sep A fun z => ¬ z ∈ˢ z

theorem russell_not_mem_self (A : V) : ¬ russell A ∈ˢ russell A := fun h =>
  (mem_sep.mp h).2 h

/-- Russell's argument: the Russell set of `A` is not a member of `A`. -/
theorem russell_not_mem (A : V) : ¬ russell A ∈ˢ A := fun h =>
  russell_not_mem_self A (mem_sep.mpr ⟨h, russell_not_mem_self A⟩)

/-- No universe is a member of itself: else its Russell set, a separation, would be a member
of it (`sep_mem_univ`). -/
theorem univ_not_mem_self (n : Nat) : ¬ SetLib.Mem (SetLib.univ n : V) (SetLib.univ n) :=
  fun h => russell_not_mem (univ n : V) (sep_mem_univ h)

/-- A lower universe is never equal to a higher one: it is a member of it. -/
theorem univ_ne_of_lt {m n : Nat} (h : m < n) : (univ m : V) ≠ univ n := by
  intro he
  have h1 : (univ m : V) ∈ˢ univ n := univ_mono h (univ_mem_succ m)
  rw [← he] at h1
  exact univ_not_mem_self m h1

/-- The universes are pairwise distinct. -/
theorem univ_injective : Function.Injective (SetLib.univ : Nat → V) := by
  intro m n he
  rcases Nat.lt_trichotomy m n with h | h | h
  · exact absurd he (univ_ne_of_lt h)
  · exact h
  · exact absurd he.symm (univ_ne_of_lt h)

end SetLibFacts

/-! ## Pairs, tuples and tags from `UnivLib` -/

section UnivLibConstructions

variable {V : Type u} [UnivLib V]

theorem mem_upair_left (a b : V) : a ∈ˢ upair a b := mem_upair.mpr (Or.inl rfl)

theorem mem_upair_right (a b : V) : b ∈ˢ upair a b := mem_upair.mpr (Or.inr rfl)

/-- Two equal unordered pairs have the same members, in one order or the other. -/
theorem upair_eq_upair {a b c d : V} (h : upair a b = upair c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a ∈ˢ upair c d := h ▸ mem_upair_left a b
  have hb : b ∈ˢ upair c d := h ▸ mem_upair_right a b
  have hc : c ∈ˢ upair a b := h ▸ mem_upair_left c d
  have hd : d ∈ˢ upair a b := h ▸ mem_upair_right c d
  rcases mem_upair.mp ha with rfl | rfl
  · rcases mem_upair.mp hb with rfl | rfl
    · -- b = a, so d is a
      rcases mem_upair.mp hd with rfl | rfl <;> exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · rcases mem_upair.mp hb with rfl | rfl
    · exact Or.inr ⟨rfl, rfl⟩
    · -- b = d = a, so c is a
      rcases mem_upair.mp hc with rfl | rfl <;> exact Or.inl ⟨rfl, rfl⟩

theorem sing_inj {a c : V} (h : sing a = sing c) : a = c := by
  unfold sing at h
  rcases upair_eq_upair h with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact h1

/-- The Kuratowski pair (as con-leche's `kpair`, `ConLeche/SetTheory/Derive/Pair.lean`). -/
def kpair (a b : V) : V := upair (sing a) (upair a b)

/-- The Kuratowski pair is injective. -/
theorem kpair_inj {a b c d : V} (h : kpair a b = kpair c d) : a = c ∧ b = d := by
  unfold kpair at h
  rcases upair_eq_upair h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hac : a = c := sing_inj h1
    subst hac
    rcases upair_eq_upair h2 with ⟨-, h3⟩ | ⟨h3, h4⟩
    · exact ⟨rfl, h3⟩
    · exact ⟨rfl, h4.trans h3⟩
  · -- sing a = upair c d and upair a b = sing c
    unfold sing at h1 h2
    have hcd : a = c ∧ a = d := by
      rcases upair_eq_upair h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact ⟨h3, h4⟩
      · exact ⟨h4, h3⟩
    have hbc : b = c := by
      rcases upair_eq_upair h2 with ⟨-, h6⟩ | ⟨-, h6⟩ <;> exact h6
    exact ⟨hcd.1, hbc.trans (hcd.1.symm.trans hcd.2)⟩

theorem kpair_ne_empty (a b : V) : kpair a b ≠ (empty : V) := fun h =>
  not_mem_empty (sing a) (h ▸ mem_upair_left (sing a) (upair a b))

theorem kpair_mem_univ {n : Nat} {a b : V} (hn : n ≠ 0) (ha : a ∈ˢ univ n) (hb : b ∈ˢ univ n) :
    kpair a b ∈ˢ (univ n : V) :=
  upair_mem_univ hn (sing_mem_univ hn ha) (upair_mem_univ hn ha hb)

/-- Tuples: nested Kuratowski pairs ending in the empty set. -/
def ktuple : List V → V
  | [] => empty
  | x :: xs => kpair x (ktuple xs)

theorem ktuple_inj : ∀ {xs ys : List V}, ktuple xs = ktuple ys → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h.symm (kpair_ne_empty _ _)
  | _ :: _, [], h => absurd h (kpair_ne_empty _ _)
  | x :: _, y :: _, h => by
    obtain ⟨h1, h2⟩ := kpair_inj h
    rw [h1, ktuple_inj h2]

theorem ktuple_mem_univ {n : Nat} (hn : n ≠ 0) :
    ∀ {xs : List V}, (∀ x ∈ xs, x ∈ˢ univ n) → ktuple xs ∈ˢ (univ n : V)
  | [], _ => empty_mem_univ n
  | x :: _, h =>
    kpair_mem_univ hn (h x (List.mem_cons.mpr (Or.inl rfl)))
      (ktuple_mem_univ hn fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))

/-- The set the fresh element is taken outside of: the members of the point and the members of
those members. -/
def tagBase : V := binUnion pt (sUnion pt)

/-- The fresh element: the Russell set of `tagBase`, so not a member of it. -/
def fresh : V := russell (tagBase : V)

theorem fresh_not_mem_tagBase : ¬ (fresh : V) ∈ˢ tagBase := russell_not_mem _

/-- Tags: `{fresh, (nat i, x)}`. -/
def ktag (i : Nat) (x : V) : V := upair fresh (kpair (nat i) x)

theorem fresh_mem_ktag (i : Nat) (x : V) : (fresh : V) ∈ˢ ktag i x := mem_upair_left _ _

theorem ktag_inj {i j : Nat} {x y : V} (h : ktag i x = ktag j y) : i = j ∧ x = y := by
  unfold ktag at h
  have hp : kpair (nat i) x = kpair (nat j) y := by
    rcases upair_eq_upair h with ⟨-, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1
  obtain ⟨h1, h2⟩ := kpair_inj hp
  exact ⟨nat_inj h1, h2⟩

theorem ktag_ne_pt {i : Nat} {x : V} : ktag i x ≠ pt := fun h =>
  fresh_not_mem_tagBase (mem_binUnion.mpr (Or.inl (h ▸ fresh_mem_ktag i x)))

theorem ktag_not_mem_pt {i : Nat} {x : V} : ¬ ktag i x ∈ˢ (pt : V) := fun h =>
  fresh_not_mem_tagBase (mem_binUnion.mpr (Or.inr (mem_sUnion.mpr ⟨_, h, fresh_mem_ktag i x⟩)))

theorem pt_mem_univ {n : Nat} (hn : n ≠ 0) : (pt : V) ∈ˢ univ n :=
  univ_trans hn (one_mem_univ n) (mem_one.mpr rfl)

theorem fresh_mem_univ {n : Nat} (hn : n ≠ 0) : (fresh : V) ∈ˢ univ n :=
  mem_univ_of_sub
    (binUnion_mem_univ hn (pt_mem_univ hn) (sUnion_mem_univ hn (pt_mem_univ hn)))
    sep_sub

theorem numeral_mem_univ {n : Nat} (hn : n ≠ 0) (i : Nat) : (nat i : V) ∈ˢ univ n :=
  univ_trans hn (omega_mem_univ hn) (mem_omega.mpr ⟨i, rfl⟩)

theorem ktag_mem_univ {n i : Nat} {x : V} (hn : n ≠ 0) (hx : x ∈ˢ univ n) :
    ktag i x ∈ˢ (univ n : V) :=
  upair_mem_univ hn (fresh_mem_univ hn) (kpair_mem_univ hn (numeral_mem_univ hn i) hx)

end UnivLibConstructions

/-- **The fragment's `IndLib V` from any `UnivLib V`**, with the given `UnivLib` as its
`toUnivLib` (`indLibOfUnivLib_toUnivLib`). Tuples are nested Kuratowski pairs, tags pair a
Russell-fresh element with the Kuratowski pair of the tag's numeral and the value. -/
@[instance_reducible] noncomputable def indLibOfUnivLib (V : Type u) [U : UnivLib V] : IndLib V where
  toUnivLib := U
  tuple := ktuple
  tuple_inj := ktuple_inj
  tuple_mem_univ := fun hn h => ktuple_mem_univ hn h
  tag := ktag
  tag_inj := ktag_inj
  tag_mem_univ := fun hn hx => ktag_mem_univ hn hx
  tag_ne_pt := ktag_ne_pt
  tag_not_mem_pt := ktag_not_mem_pt

/-- The instance is for the given structure on `V`: its universes are the given ones. -/
theorem indLibOfUnivLib_toUnivLib (V : Type u) [U : UnivLib V] :
    (indLibOfUnivLib V).toUnivLib = U := rfl

end ProvedCore.IndModel
