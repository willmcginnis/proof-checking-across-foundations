/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-chain. Adapted from proved-core's
`ProvedCore/IndModel/TupleTag.lean` (MIT OR Apache-2.0, ours), redone against the bounded class
`UnivLibB N V`. The Kuratowski pair and the shape of its injectivity proof follow con-leche's
`kpair`/`kpair_inj` (`ConLeche/SetTheory/Derive/Pair.lean` at con-leche 4d39834, Apache-2.0).

-/
import BoundedChain.Classes
import BoundedChain.Facts

/-!
# The inductive-type library from the bounded universes

`indLibBOfUnivLibB N V` builds `IndLibB N V` from any `UnivLibB N V`, using nothing but the
`UnivLibB N` interface; its `toUnivLibB` is the given instance itself
(`indLibBOfUnivLibB_toUnivLibB`, by `rfl`). So, with the chain bounded at `N` as without a
bound, the library for inductive types costs nothing beyond the universes.

* **Tuples** are nested Kuratowski pairs ending in `UnivLibB.empty N`:
  `ktuple N [] = empty N`, `ktuple N (x :: xs) = kpair N x (ktuple N xs)`, with
  `kpair N a b = upair (sing N a) (upair a b)`. The pair follows con-leche's
  `kpair`/`kpair_inj` (`ConLeche/SetTheory/Derive/Pair.lean`, Apache-2.0); the proofs here are
  written against the `UnivLibB N` laws.
* **Tags** are `ktag N i x = upair (fresh N) (kpair N (nat i) x)`, where `fresh N` is the Russell
  set of `binUnion N pt (sUnion pt)`. By Russell's argument `fresh N` is not a member of that
  set, so a tag (which has `fresh N` as a member) is neither the point nor a member of it. No
  choice is used to pick `fresh N`.

Universe laws: every lemma whose unbounded form (TupleTag) takes `n ≠ 0` takes `n ≤ N` in
addition to it. `pt_mem_univ`, `fresh_mem_univ` and `ktag_mem_univ` are false at `n = 0`
(`pt ∉ univ 0`), so the `n ≠ 0` stays.

`N` is fixed as in `Facts.lean`: every definition takes `N` explicitly first;
statements name the instance `[U : UnivLibB N V]` and write `U.Mem`, `U.univ n`, `U.upair`.
-/

namespace BoundedChain

universe u

namespace IndB

open SetLibB UnivLibB

/-! ## Definitions (each takes `N` explicitly) -/

/-- The Kuratowski pair (as con-leche's `kpair`, `ConLeche/SetTheory/Derive/Pair.lean`). -/
def kpair (N : Nat) {V : Type u} [U : UnivLibB N V] (a b : V) : V :=
  U.upair (sing N a) (U.upair a b)

/-- Tuples: nested Kuratowski pairs ending in the empty set. -/
def ktuple (N : Nat) {V : Type u} [UnivLibB N V] : List V → V
  | [] => empty N
  | x :: xs => kpair N x (ktuple N xs)

/-- The set the fresh element is taken outside of: the members of the point and the members of
those members. -/
def tagBase (N : Nat) {V : Type u} [U : UnivLibB N V] : V := binUnion N U.pt (U.sUnion U.pt)

/-- The fresh element: the Russell set of `tagBase N`, so not a member of it. -/
def fresh (N : Nat) {V : Type u} [UnivLibB N V] : V := russell N (tagBase N : V)

/-- Tags: `{fresh, (nat i, x)}`. -/
def ktag (N : Nat) {V : Type u} [U : UnivLibB N V] (i : Nat) (x : V) : V :=
  U.upair (fresh N) (kpair N (U.nat i) x)

/-! ## Their laws -/

section Laws

variable {N : Nat} {V : Type u} [U : UnivLibB N V]

theorem mem_upair_left (a b : V) : U.Mem a (U.upair a b) := U.mem_upair.mpr (Or.inl rfl)

theorem mem_upair_right (a b : V) : U.Mem b (U.upair a b) := U.mem_upair.mpr (Or.inr rfl)

/-- Two equal unordered pairs have the same members, in one order or the other. -/
theorem upair_eq_upair {a b c d : V} (h : U.upair a b = U.upair c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : U.Mem a (U.upair c d) := h ▸ mem_upair_left (U := U) a b
  have hb : U.Mem b (U.upair c d) := h ▸ mem_upair_right (U := U) a b
  have hc : U.Mem c (U.upair a b) := h ▸ mem_upair_left (U := U) c d
  have hd : U.Mem d (U.upair a b) := h ▸ mem_upair_right (U := U) c d
  rcases U.mem_upair.mp ha with rfl | rfl
  · rcases U.mem_upair.mp hb with rfl | rfl
    · -- b = a, so d is a
      rcases U.mem_upair.mp hd with rfl | rfl <;> exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · rcases U.mem_upair.mp hb with rfl | rfl
    · exact Or.inr ⟨rfl, rfl⟩
    · -- b = d = a, so c is a
      rcases U.mem_upair.mp hc with rfl | rfl <;> exact Or.inl ⟨rfl, rfl⟩

theorem sing_inj {a c : V} (h : sing N a = sing N c) : a = c := by
  unfold sing at h
  rcases upair_eq_upair (U := U) h with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact h1

/-- The Kuratowski pair is injective (con-leche's `kpair_inj`, Apache-2.0, redone against
`UnivLibB N`). -/
theorem kpair_inj {a b c d : V} (h : kpair N a b = kpair N c d) : a = c ∧ b = d := by
  unfold kpair at h
  rcases upair_eq_upair (U := U) h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hac : a = c := sing_inj (U := U) h1
    subst hac
    rcases upair_eq_upair (U := U) h2 with ⟨-, h3⟩ | ⟨h3, h4⟩
    · exact ⟨rfl, h3⟩
    · exact ⟨rfl, h4.trans h3⟩
  · -- sing a = upair c d and upair a b = sing c
    unfold sing at h1 h2
    have hcd : a = c ∧ a = d := by
      rcases upair_eq_upair (U := U) h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact ⟨h3, h4⟩
      · exact ⟨h4, h3⟩
    have hbc : b = c := by
      rcases upair_eq_upair (U := U) h2 with ⟨-, h6⟩ | ⟨-, h6⟩ <;> exact h6
    exact ⟨hcd.1, hbc.trans (hcd.1.symm.trans hcd.2)⟩

theorem kpair_ne_empty (a b : V) : kpair N a b ≠ empty N := fun h =>
  not_mem_empty (U := U) (sing N a) (h ▸ mem_upair_left (U := U) (sing N a) (U.upair a b))

theorem kpair_mem_univ {n : Nat} {a b : V} (hn0 : n ≠ 0) (hn : n ≤ N)
    (ha : U.Mem a (U.univ n)) (hb : U.Mem b (U.univ n)) : U.Mem (kpair N a b) (U.univ n) :=
  U.upair_mem_univ hn0 hn (sing_mem_univ (U := U) hn0 hn ha) (U.upair_mem_univ hn0 hn ha hb)

theorem ktuple_inj : ∀ {xs ys : List V}, ktuple N xs = ktuple N ys → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h.symm (kpair_ne_empty (U := U) _ _)
  | _ :: _, [], h => absurd h (kpair_ne_empty (U := U) _ _)
  | x :: _, y :: _, h => by
    obtain ⟨h1, h2⟩ := kpair_inj (U := U) h
    rw [h1, ktuple_inj h2]

theorem ktuple_mem_univ {n : Nat} (hn0 : n ≠ 0) (hn : n ≤ N) :
    ∀ {xs : List V}, (∀ x ∈ xs, U.Mem x (U.univ n)) → U.Mem (ktuple N xs) (U.univ n)
  | [], _ => empty_mem_univ (U := U) hn
  | x :: _, h =>
    kpair_mem_univ (U := U) hn0 hn (h x (List.mem_cons.mpr (Or.inl rfl)))
      (ktuple_mem_univ hn0 hn fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))

theorem fresh_not_mem_tagBase : ¬ U.Mem (fresh N) (tagBase N) :=
  russell_not_mem (S := U.toSetLibB) _

theorem fresh_mem_ktag (i : Nat) (x : V) : U.Mem (fresh N) (ktag N i x) :=
  mem_upair_left (U := U) _ _

theorem ktag_inj {i j : Nat} {x y : V} (h : ktag N i x = ktag N j y) : i = j ∧ x = y := by
  unfold ktag at h
  have hp : kpair N (U.nat i) x = kpair N (U.nat j) y := by
    rcases upair_eq_upair (U := U) h with ⟨-, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1
  obtain ⟨h1, h2⟩ := kpair_inj (U := U) hp
  exact ⟨U.nat_inj h1, h2⟩

theorem ktag_ne_pt {i : Nat} {x : V} : ktag N i x ≠ U.pt := fun h =>
  fresh_not_mem_tagBase (U := U)
    ((mem_binUnion (U := U)).mpr (Or.inl (h ▸ fresh_mem_ktag (U := U) i x)))

theorem ktag_not_mem_pt {i : Nat} {x : V} : ¬ U.Mem (ktag N i x) U.pt := fun h =>
  fresh_not_mem_tagBase (U := U)
    ((mem_binUnion (U := U)).mpr (Or.inr (U.mem_sUnion.mpr ⟨_, h, fresh_mem_ktag (U := U) i x⟩)))

/-- The point is a member of every positive universe up to the bound (false at `0`). -/
theorem pt_mem_univ {n : Nat} (hn0 : n ≠ 0) (hn : n ≤ N) : U.Mem U.pt (U.univ n) :=
  U.univ_trans hn0 hn (one_mem_univ (S := U.toSetLibB) hn) (U.mem_one.mpr rfl)

theorem fresh_mem_univ {n : Nat} (hn0 : n ≠ 0) (hn : n ≤ N) : U.Mem (fresh N) (U.univ n) :=
  mem_univ_of_sub (U := U) hn
    (binUnion_mem_univ (U := U) hn0 hn (pt_mem_univ (U := U) hn0 hn)
      (U.sUnion_mem_univ hn0 hn (pt_mem_univ (U := U) hn0 hn)))
    (sep_sub (S := U.toSetLibB))

theorem numeral_mem_univ {n : Nat} (hn0 : n ≠ 0) (hn : n ≤ N) (i : Nat) :
    U.Mem (U.nat i) (U.univ n) :=
  U.univ_trans hn0 hn (U.omega_mem_univ hn0 hn) (U.mem_omega.mpr ⟨i, rfl⟩)

theorem ktag_mem_univ {n i : Nat} {x : V} (hn0 : n ≠ 0) (hn : n ≤ N) (hx : U.Mem x (U.univ n)) :
    U.Mem (ktag N i x) (U.univ n) :=
  U.upair_mem_univ hn0 hn (fresh_mem_univ (U := U) hn0 hn)
    (kpair_mem_univ (U := U) hn0 hn (numeral_mem_univ (U := U) hn0 hn i) hx)

end Laws

end IndB

/-- **`IndLibB N V` from any `UnivLibB N V`**, with the given `UnivLibB N V` as its
`toUnivLibB` (`indLibBOfUnivLibB_toUnivLibB`). Tuples are nested Kuratowski pairs, tags pair a
Russell-fresh element with the Kuratowski pair of the tag's numeral and the value. Not an
instance. -/
@[instance_reducible]
noncomputable def indLibBOfUnivLibB (N : Nat) (V : Type u) [U : UnivLibB N V] :
    IndLibB N V where
  toUnivLibB := U
  tuple := IndB.ktuple N
  tuple_inj := IndB.ktuple_inj
  tuple_mem_univ := fun hn0 hn h => IndB.ktuple_mem_univ hn0 hn h
  tag := IndB.ktag N
  tag_inj := IndB.ktag_inj
  tag_mem_univ := fun hn0 hn hx => IndB.ktag_mem_univ hn0 hn hx
  tag_ne_pt := IndB.ktag_ne_pt
  tag_not_mem_pt := IndB.ktag_not_mem_pt

/-- The structure built is for the given one on `V`: its universes are the given ones. -/
theorem indLibBOfUnivLibB_toUnivLibB (N : Nat) (V : Type u) [U : UnivLibB N V] :
    (indLibBOfUnivLibB N V).toUnivLibB = U := rfl

end BoundedChain
