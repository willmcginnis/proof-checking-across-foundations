/-
SPDX-License-Identifier: Apache-2.0
Part of bounded-chain. The classes below are con-leche's `SetLib`, `UnivLib`
and `IndLib` (whitepaper/Fragment/Lib.lean, Univ.lean, IndLib.lean at con-leche 4d39834,
Apache-2.0; vendored unchanged in proved-core/vendor/con-leche-fragment-4d39834/), copied field
for field, in the same order, with the same names and types, with one change: every law about
`univ n` at a variable index is asked only for `n ≤ N` (`n < N` where it also names
`univ (n + 1)`). Docstrings are upstream's; those of the bounded laws (and of `univ` and the
classes) say "up to the bound".

-/

/-!
# The bounded classes `SetLibB N`, `UnivLibB N`, `IndLibB N`

Lean core only: this file imports nothing. A reader can diff each class against its upstream
original; the only differences are the bound hypotheses, each marked `-- BOUND` on its line, and
the class parameter `N`. The chain itself is still `univ : Nat → V`: above `N` it is unconstrained
(the classes state no law there).
-/

namespace BoundedChain

universe u

/-- **The set theory we assume, with the universe chain bounded at `N`.** Con-leche's `SetLib`
with every law about `univ n` asked only for `n ≤ N`. -/
class SetLibB (N : Nat) (V : Type u) where
  /-- Membership. -/
  Mem : V → V → Prop
  /-- Extensionality. -/
  ext : ∀ {x y : V}, (∀ z, Mem z x ↔ Mem z y) → x = y
  /-- Separation: the members of `A` that satisfy `P`. -/
  sep : V → (V → Prop) → V
  /-- The members of a separation. -/
  mem_sep : ∀ {A : V} {P : V → Prop} {z : V}, Mem z (sep A P) ↔ Mem z A ∧ P z
  /-- A distinguished set, subject to the point's three laws below.  It
  is the one proof of every true proposition. -/
  pt : V
  /-- The one-element set `{pt}`. -/
  one : V
  /-- The members of `{pt}`. -/
  mem_one : ∀ {z : V}, Mem z one ↔ z = pt
  /-- The universe chain: `univ n` sizes `Sort n`, which denotes the
  types among its members, `typeU n`.  Only `univ 0 … univ N` are subject to laws. -/
  univ : Nat → V
  /-- `univ 0` is the set of subsets of `{pt}` — the truth values. -/
  mem_univ_zero : ∀ {T : V}, Mem T (univ 0) ↔ ∀ z, Mem z T → z = pt
  /-- Each universe below the bound is a member of the next. -/
  univ_mem_succ : ∀ n : Nat, n < N → Mem (univ n) (univ (n + 1)) -- BOUND
  /-- Cumulativity, up to the bound. -/
  univ_mono : ∀ {m n : Nat} {x : V}, m ≤ n → n ≤ N → Mem x (univ m) → Mem x (univ n) -- BOUND
  /-- The graph of a function on a domain. -/
  graph : (V → V) → V → V
  /-- The dependent function space: the graphs over `A` with values
  in the fibres `B`. -/
  piSet : V → (V → V) → V
  /-- Application.  On the point it is the point (a proof applied to
  anything is a proof); on a graph it reads the graph. -/
  app : V → V → V
  /-- A proof applied is the proof. -/
  app_pt : ∀ a : V, app pt a = pt
  /-- β: a graph applied on its domain computes. -/
  app_graph : ∀ {F : V → V} {A a : V}, Mem a A → app (graph F A) a = F a
  /-- A graph is never the point. -/
  graph_ne_pt : ∀ {F : V → V} {A : V}, graph F A ≠ pt
  /-- A graph depends only on the function's values on the domain. -/
  graph_congr : ∀ {F F' : V → V} {A : V}, (∀ x, Mem x A → F x = F' x) → graph F A = graph F' A
  /-- A function space depends only on the fibres over the domain. -/
  piSet_congr : ∀ {A : V} {B B' : V → V}, (∀ x, Mem x A → B x = B' x) → piSet A B = piSet A B'
  /-- Introduction: fibre-wise members abstract into the space. -/
  graph_mem_piSet : ∀ {A : V} {F B : V → V},
    (∀ x, Mem x A → Mem (F x) (B x)) → Mem (graph F A) (piSet A B)
  /-- Elimination. -/
  app_mem_piSet : ∀ {A f a : V} {B : V → V}, Mem f (piSet A B) → Mem a A → Mem (app f a) (B a)
  /-- η: a member of a function space is the graph of its applications. -/
  graph_app_eq : ∀ {A f : V} {B : V → V}, Mem f (piSet A B) → graph (fun x => app f x) A = f
  /-- A graph determines its domain. -/
  graph_dom_unique : ∀ {F F' : V → V} {A A' : V}, graph F A = graph F' A' → A = A'
  /-- Closure of the positive universes up to the bound under dependent function
  spaces. -/
  piSet_mem_univ : ∀ {n : Nat} {A : V} {B : V → V}, n ≠ 0 → n ≤ N → -- BOUND
    Mem A (univ n) → (∀ x, Mem x A → Mem (B x) (univ n)) → Mem (piSet A B) (univ n)
  /-- Closure of the universes up to the bound under separation. -/
  sep_mem_univ : ∀ {n : Nat} {A : V} {P : V → Prop}, n ≤ N → -- BOUND
    Mem A (univ n) → Mem (sep A P) (univ n)
  /-- **The point's laws** (1): the point is not a truth value — it has
  a member other than itself. -/
  pt_not_mem_univ_zero : ¬ Mem pt (univ 0)
  /-- (2): the point has at most one member. -/
  pt_subsingleton : ∀ {x y : V}, Mem x pt → Mem y pt → x = y
  /-- (3): no graph is a member of the point. -/
  graph_not_mem_pt : ∀ {F : V → V} {A : V}, ¬ Mem (graph F A) pt

/-- **The positive universes up to the bound are Grothendieck universes.** Con-leche's `UnivLib`
with every law about `univ n` asked only for `n ≤ N`. -/
class UnivLibB (N : Nat) (V : Type u) extends SetLibB N V where
  /-- The unordered pair. -/
  upair : V → V → V
  /-- The members of a pair. -/
  mem_upair : ∀ {z a b : V}, Mem z (upair a b) ↔ z = a ∨ z = b
  /-- The union of the members. -/
  sUnion : V → V
  /-- The members of a union. -/
  mem_sUnion : ∀ {z x : V}, Mem z (sUnion x) ↔ ∃ y, Mem y x ∧ Mem z y
  /-- The power set. -/
  power : V → V
  /-- The members of a power set: the subsets. -/
  mem_power : ∀ {z x : V}, Mem z (power x) ↔ ∀ w, Mem w z → Mem w x
  /-- Replacement: the image of a set under a function. -/
  image : (V → V) → V → V
  /-- The members of an image. -/
  mem_image : ∀ {f : V → V} {A z : V}, Mem z (image f A) ↔ ∃ w, Mem w A ∧ z = f w
  /-- The numerals. -/
  nat : Nat → V
  /-- Distinct numbers have distinct numerals. -/
  nat_inj : ∀ {k l : Nat}, nat k = nat l → k = l
  /-- `ω`: the set of numerals. -/
  omega : V
  /-- The members of `ω`. -/
  mem_omega : ∀ {z : V}, Mem z omega ↔ ∃ k, z = nat k
  /-- A positive universe up to the bound is transitive: a member of a member is a
  member. -/
  univ_trans : ∀ {n : Nat} {A x : V}, n ≠ 0 → n ≤ N → -- BOUND
    Mem A (univ n) → Mem x A → Mem x (univ n)
  /-- A positive universe up to the bound is closed under pairing. -/
  upair_mem_univ : ∀ {n : Nat} {a b : V}, n ≠ 0 → n ≤ N → -- BOUND
    Mem a (univ n) → Mem b (univ n) → Mem (upair a b) (univ n)
  /-- A positive universe up to the bound is closed under union. -/
  sUnion_mem_univ : ∀ {n : Nat} {x : V}, n ≠ 0 → n ≤ N → -- BOUND
    Mem x (univ n) → Mem (sUnion x) (univ n)
  /-- A positive universe up to the bound is closed under power set. -/
  power_mem_univ : ∀ {n : Nat} {x : V}, n ≠ 0 → n ≤ N → -- BOUND
    Mem x (univ n) → Mem (power x) (univ n)
  /-- A positive universe up to the bound is closed under replacement: the image of a
  member under a function into the universe is a member. -/
  image_mem_univ : ∀ {n : Nat} {f : V → V} {A : V}, n ≠ 0 → n ≤ N → -- BOUND
    Mem A (univ n) → (∀ a, Mem a A → Mem (f a) (univ n)) → Mem (image f A) (univ n)
  /-- A positive universe up to the bound contains `ω`. -/
  omega_mem_univ : ∀ {n : Nat}, n ≠ 0 → n ≤ N → Mem omega (univ n) -- BOUND

/-- **The library for inductive types, bounded.** Con-leche's `IndLib` with its two universe
laws asked only for `n ≤ N`. -/
class IndLibB (N : Nat) (V : Type u) extends UnivLibB N V where
  /-- The n-ary tuple of a list of sets. -/
  tuple : List V → V
  /-- Tuples are injective. -/
  tuple_inj : ∀ {xs ys : List V}, tuple xs = tuple ys → xs = ys
  /-- A tuple of members of a positive universe up to the bound is a member of it. -/
  tuple_mem_univ : ∀ {n : Nat} {xs : List V}, n ≠ 0 → n ≤ N → -- BOUND
    (∀ x ∈ xs, Mem x (univ n)) → Mem (tuple xs) (univ n)
  /-- A value tagged with a number. -/
  tag : Nat → V → V
  /-- Tags are injective. -/
  tag_inj : ∀ {i j : Nat} {x y : V}, tag i x = tag j y → i = j ∧ x = y
  /-- A tagged member of a positive universe up to the bound is a member of it. -/
  tag_mem_univ : ∀ {n i : Nat} {x : V}, n ≠ 0 → n ≤ N → -- BOUND
    Mem x (univ n) → Mem (tag i x) (univ n)
  /-- A tagged value is never the point. -/
  tag_ne_pt : ∀ {i : Nat} {x : V}, tag i x ≠ pt
  /-- No tagged value is a member of the point.  (With `pt := {{∅}}`
and Kuratowski tags: `{∅}` is not a pair `{{i}, {i, x}}`.)  Together
  with `tag_ne_pt` it makes every set of tagged values strict. -/
  tag_not_mem_pt : ∀ {i : Nat} {x : V}, ¬ Mem (tag i x) pt

end BoundedChain
