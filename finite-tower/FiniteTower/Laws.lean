/-
SPDX-License-Identifier: Apache-2.0
Part of finite-tower 0.4.0. The set interface of the theorem with a limit. The shape (one class of
declarative laws, the point `pt`, graphs, tuples and tags) follows con-leche's `Fragment.SetLib` and `IndLib`
(whitepaper/Fragment at 4d39834, Apache-2.0) and `ZfStages.SetLib`; the laws of size are weaker.
-/

/-!
# The laws of a finite tower of types

**The intended structure** has finitely many levels, `0 … top + 1`, over the natural numbers: level `0` is the naturals,
level `k + 1` all sets of members of level `k`. `V` is the highest level; it holds a copy of every lower one, and
`Mem` is membership. `univ 0` holds the truth values (the subsets of `{pt}`); for `1 ≤ n ≤ top`, `univ n` holds the
sets whose members all lie in level `n - 1`. So a type in `univ 1` has at most as many members as there are naturals.

**The law that matters most among those that differ from con-leche's**: a function space is one level above its domain. `A` in `univ m` and
fibres in `univ n` give a function space in `univ n` only when `m < n` (`piSet_mem_univ`). con-leche asks it for `m = n`,
which fails at each level from `1` to `top` (`piSet_not_closed`, proved from these laws in `NotClosed.lean`). The others that differ:
the laws of the universes hold up to `top`, a graph's domain lies in the top universe, and `carrier` stands for con-leche's laws that
put tuples and tags into a universe.

Nothing is asked of `univ n` for `n` above `top`. `FiniteTower/Tower/` builds the structure in Lean, from the naturals, for
every `top` that is not 0; so the laws are not empty, and none asks for more than finitely many levels.
-/

namespace FiniteTower

universe u

/-- The laws of a tower of types with `top` levels for types, and one more for the sorts themselves. -/
class TowerLib (V : Type u) where
  /-- The highest sort. -/
  top : Nat
  /-- There is a level above the propositions. -/
  top_ne_zero : top ≠ 0
  /-- Membership. -/
  Mem : V → V → Prop
  /-- Extensionality. -/
  ext : ∀ {x y : V}, (∀ z, Mem z x ↔ Mem z y) → x = y
  /-- Separation. -/
  sep : V → (V → Prop) → V
  /-- The members of a separation. -/
  mem_sep : ∀ {A : V} {P : V → Prop} {z : V}, Mem z (sep A P) ↔ Mem z A ∧ P z
  /-- The point: the one proof of every true proposition. -/
  pt : V
  /-- `{pt}`. -/
  one : V
  /-- The members of `{pt}`. -/
  mem_one : ∀ {z : V}, Mem z one ↔ z = pt
  /-- `univ n` holds the types of level `n`. -/
  univ : Nat → V
  /-- `univ 0` is the set of truth values, the subsets of `{pt}`. -/
  mem_univ_zero : ∀ {T : V}, Mem T (univ 0) ↔ ∀ z, Mem z T → z = pt
  /-- Each level is a type of the next. -/
  univ_mem_succ : ∀ {n : Nat}, n < top → Mem (univ n) (univ (n + 1))
  /-- The levels are cumulative. -/
  univ_mono : ∀ {m n : Nat} {x : V}, m ≤ n → n ≤ top → Mem x (univ m) → Mem x (univ n)
  /-- A positive level is transitive. -/
  univ_trans : ∀ {n : Nat} {A x : V}, n ≠ 0 → n ≤ top → Mem A (univ n) → Mem x A → Mem x (univ n)
  /-- A level holds every part of its members. -/
  mem_univ_of_sub : ∀ {n : Nat} {A B : V}, n ≤ top → Mem A (univ n) → (∀ z, Mem z B → Mem z A) → Mem B (univ n)
  /-- The graph of a function on a domain. -/
  graph : (V → V) → V → V
  /-- The dependent function space. -/
  piSet : V → (V → V) → V
  /-- Application. -/
  app : V → V → V
  /-- A proof applied is the proof. -/
  app_pt : ∀ a : V, app pt a = pt
  /-- β. There is no condition: every function has a graph in the highest level. -/
  app_graph : ∀ {F : V → V} {A a : V}, Mem a A → app (graph F A) a = F a
  /-- A graph is never the point. -/
  graph_ne_pt : ∀ {F : V → V} {A : V}, graph F A ≠ pt
  /-- A graph depends only on the values on the domain. -/
  graph_congr : ∀ {F F' : V → V} {A : V}, (∀ x, Mem x A → F x = F' x) → graph F A = graph F' A
  /-- A function space depends only on the fibres over the domain. -/
  piSet_congr : ∀ {A : V} {B B' : V → V}, (∀ x, Mem x A → B x = B' x) → piSet A B = piSet A B'
  /-- Introduction, over a domain in some level: so the domain is not one of the largest sets of the structure. -/
  graph_mem_piSet : ∀ {A : V} {F B : V → V}, Mem A (univ top) → (∀ x, Mem x A → Mem (F x) (B x)) →
    Mem (graph F A) (piSet A B)
  /-- Elimination. -/
  app_mem_piSet : ∀ {A f a : V} {B : V → V}, Mem f (piSet A B) → Mem a A → Mem (app f a) (B a)
  /-- η: a member of a function space is the graph of its applications. -/
  graph_app_eq : ∀ {A f : V} {B : V → V}, Mem f (piSet A B) → graph (fun x => app f x) A = f
  /-- A graph determines its domain. -/
  graph_dom_unique : ∀ {F F' : V → V} {A A' : V}, graph F A = graph F' A' → A = A'
  /-- **A function space is one level above its domain**, and at least at the level of its fibres. With `m = 0`: functions
  out of a proposition stay at the level of the fibres, from `univ 1` on. -/
  piSet_mem_univ : ∀ {m n : Nat} {A : V} {B : V → V}, m < n → n ≤ top → Mem A (univ m) →
    (∀ x, Mem x A → Mem (B x) (univ n)) → Mem (piSet A B) (univ n)
  /-- The point is not a truth value. -/
  pt_not_mem_univ_zero : ¬ Mem pt (univ 0)
  /-- The point has at most one member. -/
  pt_subsingleton : ∀ {x y : V}, Mem x pt → Mem y pt → x = y
  /-- No graph is a member of the point. -/
  graph_not_mem_pt : ∀ {F : V → V} {A : V}, ¬ Mem (graph F A) pt

/-- The part for inductive types: tuples, tags, and in each positive level one type that is closed under both. -/
class TowerIndLib (V : Type u) extends TowerLib V where
  /-- The tuple of a finite list. -/
  tuple : List V → V
  /-- Tuples are injective. -/
  tuple_inj : ∀ {xs ys : List V}, tuple xs = tuple ys → xs = ys
  /-- A value tagged with a number. -/
  tag : Nat → V → V
  /-- Tags are injective. -/
  tag_inj : ∀ {i j : Nat} {x y : V}, tag i x = tag j y → i = j ∧ x = y
  /-- A tagged value is not the point. -/
  tag_ne_pt : ∀ {i : Nat} {x : V}, tag i x ≠ pt
  /-- Nor a member of it. -/
  tag_not_mem_pt : ∀ {i : Nat} {x : V}, ¬ Mem (tag i x) pt
  /-- **The closure law for inductive types**: a positive level has a type that includes every type of the level and is closed
  under tuples and tags. In the tower it is the whole level below. (With `piSet_mem_univ` it also holds every function from a
  type of a lower level into itself.) -/
  carrier : ∀ {n : Nat}, n ≠ 0 → n ≤ top → ∃ Y, Mem Y (univ n) ∧ (∀ X, Mem X (univ n) → ∀ z, Mem z X → Mem z Y) ∧
    (∀ xs : List V, (∀ x ∈ xs, Mem x Y) → Mem (tuple xs) Y) ∧ (∀ i x, Mem x Y → Mem (tag i x) Y)

end FiniteTower
