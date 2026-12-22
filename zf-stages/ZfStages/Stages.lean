/-
SPDX-License-Identifier: Apache-2.0
Part of zf-stages 0.1.0. The set interface of milestone U. Adapted from con-leche: the shape (one class of laws, the
point `pt`, graphs, tuples and tags) and many field statements are those of `Fragment.SetLib`, `UnivLib` and `IndLib`
(whitepaper/Fragment at 4d39834, Apache-2.0, a copy in zf-stages/LICENSE-con-leche); modified: the ones that give con-leche's universes
the strength of inaccessible cardinals are weakened or gone.
-/

/-!
# The interface: stages of the cumulative hierarchy

**The intended structure is a set.** Let `ω²·n` be the ordinal product, `M := V_(ω³) = ⋃ₙ V_(ω²·n)`, and

* `pt := {{∅}}`, `one := {pt}`, `univ 0 := 𝒫 {pt}`, `univ n := V_(ω²·n)` for `n ≥ 1`;
* `graph F A := {(a, F a) | a ∈ A}` with Kuratowski pairs, when the values `F a` (`a ∈ A`) lie in one stage, and the
  graph of the constant function `pt` on `A` when they do not;
* `piSet A B :=` the graphs over `A` with values in the fibres, when the fibres lie in one stage, and the graphs over
  `A` with values in `{pt}` when they do not;
* `app f a :=` the unique `y` with `(a, y) ∈ f`, and `pt` when there is no such unique `y`;
* `tag i x := (i + 1, x)`, a Kuratowski pair with the numeral of `i + 1` (with `0 = ∅` the pair `(∅, ∅)` would be `pt`),
  and `tuple [x₁, …, xₖ] := (x₁, (…, (xₖ, ∅)))`.

That ZF without choice proves that `M` exists and satisfies every law below is an argument on paper (docs/zf-laws.md; the notes `ZF:` give its reasons), not checked by a machine. Because `M` is a *set*, a predicate
or a function on it is itself a set, so each law, with its quantifiers over predicates `V → Prop` and functions
`V → V`, is ONE sentence of set theory about `M`, not a schema. In particular separation by an arbitrary predicate
is separation by a subset of `M`. No law forms the image of a set under a function without a bound given in
advance: replacement inside `M` is not assumed (and is false there: `n ↦ ω²·n` is unbounded).

This file states the laws in Lean, so a theorem proved from them is labelled "ZF-style axioms stated in Lean", not
"plain ZF".
-/

namespace ZfStages

universe u

/-- **The typing part.** -/
class SetLib (V : Type u) where
  /-- Membership. -/
  Mem : V → V → Prop
  /-- Extensionality. ZF: `M` is transitive. -/
  ext : ∀ {x y : V}, (∀ z, Mem z x ↔ Mem z y) → x = y
  /-- Separation. -/
  sep : V → (V → Prop) → V
  /-- ZF: `{z ∈ A | P z}` is a subset of `A`, so has no larger rank. -/
  mem_sep : ∀ {A : V} {P : V → Prop} {z : V}, Mem z (sep A P) ↔ Mem z A ∧ P z
  /-- The point: the one proof of every true proposition. -/
  pt : V
  /-- `{pt}`. -/
  one : V
  /-- ZF: pairing. -/
  mem_one : ∀ {z : V}, Mem z one ↔ z = pt
  /-- The stages. `Sort n` denotes the types among the members of `univ n`. -/
  univ : Nat → V
  /-- `univ 0` is the set of truth values, the subsets of `{pt}`. ZF: power set. -/
  mem_univ_zero : ∀ {T : V}, Mem T (univ 0) ↔ ∀ z, Mem z T → z = pt
  /-- ZF: `V_α ∈ V_β` for `α < β`; and `𝒫 {pt}` has finite rank. -/
  univ_mem_succ : ∀ n : Nat, Mem (univ n) (univ (n + 1))
  /-- ZF: the hierarchy is cumulative. -/
  univ_mono : ∀ {m n : Nat} {x : V}, m ≤ n → Mem x (univ m) → Mem x (univ n)
  /-- Every set of the structure lies in a stage. ZF: `M` is the union of the stages, by definition. -/
  exists_univ : ∀ x : V, ∃ n, Mem x (univ n)
  /-- ZF: `V_α` is transitive. -/
  univ_trans : ∀ {n : Nat} {A x : V}, n ≠ 0 → Mem A (univ n) → Mem x A → Mem x (univ n)
  /-- ZF: `V_α` is closed under subsets of its members, and so is a power set. -/
  mem_univ_of_sub : ∀ {n : Nat} {A B : V}, Mem A (univ n) → (∀ z, Mem z B → Mem z A) → Mem B (univ n)
  /-- The graph of a function on a domain. -/
  graph : (V → V) → V → V
  /-- The dependent function space. -/
  piSet : V → (V → V) → V
  /-- Application. -/
  app : V → V → V
  /-- A proof applied is the proof. ZF: `pt = {{∅}}` has no pair as a member. -/
  app_pt : ∀ a : V, app pt a = pt
  /-- β, for a function whose values on the domain lie in one stage S. ZF: the graph is a subset of A × S. -/
  app_graph : ∀ {F : V → V} {A a : V}, (∃ n, ∀ x, Mem x A → Mem (F x) (univ n)) → Mem a A →
    app (graph F A) a = F a
  /-- A graph is never the point. ZF: no pair equals `{∅}`. -/
  graph_ne_pt : ∀ {F : V → V} {A : V}, graph F A ≠ pt
  /-- A graph depends only on the values on the domain. ZF: by the definition above. -/
  graph_congr : ∀ {F F' : V → V} {A : V}, (∀ x, Mem x A → F x = F' x) → graph F A = graph F' A
  /-- A function space depends only on the fibres over the domain. ZF: by the definition above. -/
  piSet_congr : ∀ {A : V} {B B' : V → V}, (∀ x, Mem x A → B x = B' x) → piSet A B = piSet A B'
  /-- Introduction, for fibres in one stage. ZF: the graph is a member of `𝒫 (A × V_α)`. -/
  graph_mem_piSet : ∀ {A : V} {F B : V → V}, (∃ n, ∀ x, Mem x A → Mem (B x) (univ n)) →
    (∀ x, Mem x A → Mem (F x) (B x)) → Mem (graph F A) (piSet A B)
  /-- Elimination, for fibres in one stage. -/
  app_mem_piSet : ∀ {A f a : V} {B : V → V}, (∃ n, ∀ x, Mem x A → Mem (B x) (univ n)) →
    Mem f (piSet A B) → Mem a A → Mem (app f a) (B a)
  /-- η: a member of a function space is the graph of its applications. -/
  graph_app_eq : ∀ {A f : V} {B : V → V}, Mem f (piSet A B) → graph (fun x => app f x) A = f
  /-- A graph determines its domain. -/
  graph_dom_unique : ∀ {F F' : V → V} {A A' : V}, graph F A = graph F' A' → A = A'
  /-- **The one closure law for function spaces.** A stage holds the function space over a member `A` whose fibres
  are all included in ONE member `C` of the stage. ZF: it is included in `𝒫 (A × C)`, whose rank is below the limit
  `ω²·n`. (con-leche's law asks the same for an arbitrary family of members of the universe. In ZFC, a stage
  `V_λ` with `λ` above `ω` that is closed in that way has `λ` inaccessible; these stages are not closed so.) -/
  piSet_mem_univ : ∀ {n : Nat} {A C : V} {B : V → V}, n ≠ 0 → Mem A (univ n) → Mem C (univ n) →
    (∀ x, Mem x A → ∀ y, Mem y (B x) → Mem y C) → Mem (piSet A B) (univ n)
  /-- A stage is closed under application. ZF: `y ∈ {a, y} ∈ (a, y) ∈ f`, and stages are transitive. -/
  app_mem_univ : ∀ {n : Nat} {f a : V}, n ≠ 0 → Mem f (univ n) → Mem (app f a) (univ n)
  /-- The point is not a truth value. ZF: `{∅} ∈ pt` and `{∅} ≠ pt`. -/
  pt_not_mem_univ_zero : ¬ Mem pt (univ 0)
  /-- The point has at most one member. -/
  pt_subsingleton : ∀ {x y : V}, Mem x pt → Mem y pt → x = y
  /-- No graph is a member of the point. ZF: `{∅}` is not a graph. -/
  graph_not_mem_pt : ∀ {F : V → V} {A : V}, ¬ Mem (graph F A) pt

/-- **The part for inductive types**: tuples and tags, and a closed set around any finitely many members of a
stage. -/
class IndLib (V : Type u) extends SetLib V where
  /-- The tuple of a finite list. -/
  tuple : List V → V
  /-- ZF: iterated Kuratowski pairs with an end marker. -/
  tuple_inj : ∀ {xs ys : List V}, tuple xs = tuple ys → xs = ys
  /-- A value tagged with a number. -/
  tag : Nat → V → V
  /-- ZF: pairing with a numeral. -/
  tag_inj : ∀ {i j : Nat} {x y : V}, tag i x = tag j y → i = j ∧ x = y
  /-- ZF: a Kuratowski pair with a non-empty first component is not `{{∅}}`. -/
  tag_ne_pt : ∀ {i : Nat} {x : V}, tag i x ≠ pt
  /-- ZF: a pair is not `{∅}`. -/
  tag_not_mem_pt : ∀ {i : Nat} {x : V}, ¬ Mem (tag i x) pt
  /-- **The one closure law for inductive types.** Finitely many members of a stage are included in one member of
  the stage that is closed under tuples and tags. ZF: with `ρ < ω²·n` above their ranks, take `V_(ρ+ω)`; it has rank
  `ρ + ω < ω²·n`, because `ω²·n` is a limit of limit ordinals. This is where infinity is used. (con-leche takes
  Grothendieck closure and iterates along well-founded trees instead.) -/
  hull : ∀ {n : Nat} (Xs : List V), n ≠ 0 → (∀ X ∈ Xs, Mem X (univ n)) →
    ∃ Y, Mem Y (univ n) ∧ (∀ X ∈ Xs, ∀ z, Mem z X → Mem z Y) ∧
      (∀ xs : List V, (∀ x ∈ xs, Mem x Y) → Mem (tuple xs) Y) ∧ (∀ i x, Mem x Y → Mem (tag i x) Y)

end ZfStages
