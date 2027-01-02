/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of finite-tower 0.4.0.
-/
import FiniteTower.Tower.Levels

/-!
# The operations of `Laws.lean`, in the tower

`V N` is the highest level, `T (N + 1)`: sets of members of `T N`. A member of `V N` is a member of another when it is the lift of
one of its members. The point is the number 2, `{{∅}}`.

* A graph over `A` holds, for each `x` in `A`, a mark `pair 2 x`, and `pair 3 (pair x y)` for each member `y` of the value at `x`.
  The marks say what the domain is. A graph is made of members of values, not of values, so it always exists in `V N`; and
  so functions from a level below into a level stay in that level.
* A tuple is a nest of pairs, each marked with 1; a tag is `pair 3 (pair i x)`.

No choice operator is used in these definitions.
-/

namespace FiniteTower.Tower

/-- The highest level of the tower with types up to level `N`. -/
def V (N : Nat) : Type := T (N + 1)

/-- Membership. -/
def Mem {N : Nat} (x A : V N) : Prop := ∃ a : T N, (A : T N → Prop) a ∧ x = lift N a

/-- Separation. -/
def sep {N : Nat} (A : V N) (P : V N → Prop) : V N := fun a : T N => (A : T N → Prop) a ∧ P (lift N a)

/-- The point, `{{∅}}`. -/
def pt {N : Nat} : V N := num (N + 1) 2

/-- `{pt}`. -/
def one {N : Nat} : V N := num (N + 1) 4

/-- The levels: the truth values, then the sets whose members come from the level below. -/
def univ {N : Nat} : Nat → V N
  | 0 => fun a : T N => ∀ z : T N, (lift N a : T N → Prop) z → lift N z = (pt : V N)
  | n + 1 => fun a : T N => Low (N + 1) (n + 1) (lift N a)

/-- The graph of a function on a domain. -/
def graph {N : Nat} (F : V N → V N) (A : V N) : V N := fun z : T N =>
  ∃ x : T N, (A : T N → Prop) x ∧
    (z = pair N (num N 2) x ∨ ∃ y : T N, (F (lift N x) : T N → Prop) y ∧ z = pair N (num N 3) (pair N x y))

/-- The dependent function space: the graphs over `A` with values in the fibres. -/
def piSet {N : Nat} (A : V N) (B : V N → V N) : V N := fun f : T N =>
  ∃ F : V N → V N, lift N f = graph F A ∧ ∀ x, Mem x A → Mem (F x) (B x)

/-- Application: the members of the value are read off the graph. -/
def app {N : Nat} (f a : V N) : V N := fun y : T N =>
  (f = pt ∧ ((pt : V N) : T N → Prop) y) ∨
    (f ≠ pt ∧ ∃ x : T N, a = lift N x ∧ (f : T N → Prop) (pair N (num N 3) (pair N x y)))

/-- The tuple of a finite list. -/
def tuple {N : Nat} : List (V N) → V N
  | [] => num (N + 1) 0
  | x :: xs => pair (N + 1) (num (N + 1) 1) (pair (N + 1) x (tuple xs))

/-- A value tagged with a number. -/
def tag {N : Nat} (i : Nat) (x : V N) : V N := pair (N + 1) (num (N + 1) 3) (pair (N + 1) (num (N + 1) i) x)

end FiniteTower.Tower
