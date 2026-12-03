/-
SPDX-License-Identifier: Apache-2.0
Copied from con-leche (github.com/leanprover/con-leche), whitepaper/Fragment/IndLib.lean at commit
4d3983423b57b7aa127118e1677517e5b40b959e,
Apache License 2.0, a copy in bounded-fragment/LICENSE-con-leche;
part of bounded-fragment.
CHANGED: classic file in namespace BoundedFragment (made by this project's unpublished copy script);
`IndLib`'s two universe laws are asked only up to `bound` (marked `-- BOUND`); bound premises
(n ≤ bound) added to `univ_mem_univ` and `mem_univ_of_mem_of_mem_univ`; the class-free `Mono`,
`Lfp` and `Lfp.*` are not copied (imported from the unchanged `Fragment.IndLib`).
-/

import BoundedFragment.Univ
import Fragment.IndLib


/-!
# The library for inductive types

What the environment section uses of set theory beyond the universes
(`Lib.lean`, `Univ.lean`), again as laws only: **n-ary tuples**
(injective, universe-closed) and **tagged values** (injective,
universe-closed, never the point nor a member of it — so a set of
tagged values is strict, a type of the universes of types `typeU`).  A constructor application denotes
a tagged tuple — the constructor's number, then its fields.  The
operations are abstract, so their closure laws cannot be derived from
the universe laws and stay laws.

**Nothing here is about size.**  That a fibre of an inductive family
is a *member* of the universe — a type, not a proper class — is the
strength of the universes, and it is a theorem: the block's operator
is accessible, an accessible operator has a closed family in the
universe (`closed_of_acc`, `Access.lean`), and the family is the least
fixed point inside the set theory (`lfpFamSet`, `LfpSet.lean`).

**Least fixed points on predicates** (`Lfp`, below) are kept for one
consumer: the **recursion theorem** (`IndSem.lean`), where the
recursor's graph is a least fixed point on *predicates* — the ambient
logic's `Prop` is impredicative, so that is a definition (the
intersection of all closed predicates), total by induction over the
family and single-valued by induction over the graph, and the
recursor's set is the `graph` of the resulting function; nothing
set-theoretic is consumed there.

Con-leche: the tuple and tag laws mirror
`ConLeche/SetModel/TupleTower.lean` (`mkTower`, `mkTower_inj`) and
`ConLeche/SetModel/TaggedSum.lean` (`inj`, `inj_inj`); the recursion
theorem is the graph's uniqueness (`GraphRecKit.exu`,
`ConLeche/SetModel/GraphRec.lean`).
-/

namespace BoundedFragment
open Fragment
open BoundedFragment.SetLib BoundedFragment.UnivLib

universe u

/-- **The library for inductive types**: the universes with tuples and
tags. -/
class IndLib (V : Type u) extends UnivLib V where
  /-- The n-ary tuple of a list of sets. -/
  tuple : List V → V
  /-- Tuples are injective. -/
  tuple_inj : ∀ {xs ys : List V}, tuple xs = tuple ys → xs = ys
  /-- A tuple of members of a positive universe is a member of it. -/
  tuple_mem_univ : ∀ {n : Nat} {xs : List V}, n ≠ 0 → n ≤ bound → -- BOUND
    (∀ x ∈ xs, Mem x (univ n)) → Mem (tuple xs) (univ n)
  /-- A value tagged with a number. -/
  tag : Nat → V → V
  /-- Tags are injective. -/
  tag_inj : ∀ {i j : Nat} {x y : V}, tag i x = tag j y → i = j ∧ x = y
  /-- A tagged member of a positive universe is a member of it. -/
  tag_mem_univ : ∀ {n i : Nat} {x : V}, n ≠ 0 → n ≤ bound → -- BOUND
    Mem x (univ n) → Mem (tag i x) (univ n)
  /-- A tagged value is never the point. -/
  tag_ne_pt : ∀ {i : Nat} {x : V}, tag i x ≠ pt
  /-- No tagged value is a member of the point.  (With `pt := {{∅}}`
and Kuratowski tags: `{∅}` is not a pair `{{i}, {i, x}}`.)  Together
  with `tag_ne_pt` it makes every set of tagged values strict. -/
  tag_not_mem_pt : ∀ {i : Nat} {x : V}, ¬ Mem (tag i x) pt

namespace IndLib

variable {V : Type u} [IndLib V]

/-- A universe is a member of every higher one (the chain and
cumulativity). -/
theorem univ_mem_univ {m n : Nat} (h : m < n) (hb : n ≤ bound (V := V)) : (univ m : V) ∈ˢ univ n :=
  univ_mono h hb (univ_mem_succ m (Nat.lt_of_lt_of_le h hb))

/-- A member of a universe below `n` is a member of `univ n` (`n`
positive) — cumulativity together with transitivity, the form the
universe bound on constructor fields is used in. -/
theorem mem_univ_of_mem_of_mem_univ {n k : Nat} {A x : V} (hn : n ≠ 0) (hb : n ≤ bound (V := V))
    (hk : k ≤ n)
    (hA : A ∈ˢ univ k) (hx : x ∈ˢ A) : x ∈ˢ (univ n : V) :=
  univ_trans hn hb (univ_mono hk hb hA) hx

end IndLib

/-! The class-free part of upstream's IndLib.lean (`Mono`, `Lfp`, `Lfp.least`, `Lfp.closed`,
`Lfp.unfold`, `Lfp.induction`) is not copied: it is imported from the unchanged `Fragment.IndLib`
(class-free declarations are reused, never copied). -/

end BoundedFragment
