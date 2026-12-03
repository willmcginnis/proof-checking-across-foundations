/-
SPDX-License-Identifier: Apache-2.0
Part of bounded-chain. Test tooling, untrusted. The negative controls of the
class-shape gate (`BoundedChainTests/ShapeGate.lean`): five planted copies of `BoundedChain.SetLibB`,
each compared with the unchanged upstream `Fragment.SetLib` and the design's list, where the
gate must report FAILED for exactly the altered fields. Run with
`lake env lean BoundedChainTests/ClassShapeControl.lean` by this project's unpublished build script,
which requires:

* control A (one field renamed, one unchanged law with a weaker type, an extra premise):
  FAILED exactly `SetLibB.mem_one'` and `SetLibB.pt_subsingleton`, and
  `CONTROL-A SHAPE-SUMMARY fields=28 unchanged=22 bounded=4 failed=2`;
* control B (an unchanged law given a bound premise `0 ≤ N`; a bounded law left in upstream's
  form): FAILED exactly `SetLibB.pt_not_mem_univ_zero` and `SetLibB.sep_mem_univ`, and
  `CONTROL-B SHAPE-SUMMARY fields=28 unchanged=23 bounded=3 failed=2`;
* control C (each of the four bounded laws of `SetLibB` given one bound premise, but not the one
  the design record places: `univ_mem_succ` with `n ≤ N` where the design has `n < N`; `univ_mono` with
  `m ≤ N`, the smaller index, where the design has `n ≤ N`; `piSet_mem_univ` with `n + 1 ≤ N`, a left-hand
  side that is not the field's index variable; `sep_mem_univ` with `n < N` where the design has `n ≤ N`):
  FAILED exactly those four, and `CONTROL-C SHAPE-SUMMARY fields=28 unchanged=24 bounded=0 failed=4`
  (added in build script 0.2.1: up to 0.2.0 the gate accepted
  any `_ ≤ N` or `_ < N` premise, and reported all four BOUNDED);
* control D (three bounded laws, each with the premise the design places, relation and
  left-hand side, but at another position: `univ_mono` with `n ≤ N` between the variable binders
  `{m n}` and `{x}`; `piSet_mem_univ` with `n ≤ N` before `n ≠ 0`; `sep_mem_univ` with `n ≤ N`
  after `Mem A (univ n)`, not first): FAILED exactly those three, each with the gate's position
  message (`at POSITION`, reached only once the relation and the left-hand side passed), and
  `CONTROL-D SHAPE-SUMMARY fields=28 unchanged=24 bounded=1 failed=3` (added in
  build script 0.2.2: up to 0.2.1 the gate did not check the
  position, and these three would have read BOUNDED);
* control E (three bounded laws, each with the premise the design places, relation, left-hand
  side and position, but not an explicit binder: `univ_mem_succ` with `∀ {_h : n < N}`,
  `piSet_mem_univ` with `∀ [_h : n ≤ N]`, `sep_mem_univ` with `∀ ⦃_h : n ≤ N⦄`): FAILED exactly
  those three, each with the gate's binder message (`its BINDER is`), and
  `CONTROL-E SHAPE-SUMMARY fields=28 unchanged=24 bounded=1 failed=3` (added in
  build script 0.2.3: up to 0.2.2 the gate dropped a
  deleted premise's binder kind, and these three read BOUNDED);
* all five `SHAPE-STRUCTURE classes=1 failed=0`.

Every other field of the five copies is `BoundedChain.SetLibB`'s, character for character but for
the altered fields, each of which has a `-- CONTROL` comment. The command below prints and never fails: the
script decides.
-/
import BoundedChainTests.ShapeGate

namespace BoundedChainTests.ShapeControlA

universe u

class SetLibB (N : Nat) (V : Type u) where
  Mem : V → V → Prop
  ext : ∀ {x y : V}, (∀ z, Mem z x ↔ Mem z y) → x = y
  sep : V → (V → Prop) → V
  mem_sep : ∀ {A : V} {P : V → Prop} {z : V}, Mem z (sep A P) ↔ Mem z A ∧ P z
  pt : V
  one : V
  mem_one' : ∀ {z : V}, Mem z one ↔ z = pt -- CONTROL: renamed
  univ : Nat → V
  mem_univ_zero : ∀ {T : V}, Mem T (univ 0) ↔ ∀ z, Mem z T → z = pt
  univ_mem_succ : ∀ n : Nat, n < N → Mem (univ n) (univ (n + 1))
  univ_mono : ∀ {m n : Nat} {x : V}, m ≤ n → n ≤ N → Mem x (univ m) → Mem x (univ n)
  graph : (V → V) → V → V
  piSet : V → (V → V) → V
  app : V → V → V
  app_pt : ∀ a : V, app pt a = pt
  app_graph : ∀ {F : V → V} {A a : V}, Mem a A → app (graph F A) a = F a
  graph_ne_pt : ∀ {F : V → V} {A : V}, graph F A ≠ pt
  graph_congr : ∀ {F F' : V → V} {A : V}, (∀ x, Mem x A → F x = F' x) → graph F A = graph F' A
  piSet_congr : ∀ {A : V} {B B' : V → V}, (∀ x, Mem x A → B x = B' x) → piSet A B = piSet A B'
  graph_mem_piSet : ∀ {A : V} {F B : V → V},
    (∀ x, Mem x A → Mem (F x) (B x)) → Mem (graph F A) (piSet A B)
  app_mem_piSet : ∀ {A f a : V} {B : V → V}, Mem f (piSet A B) → Mem a A → Mem (app f a) (B a)
  graph_app_eq : ∀ {A f : V} {B : V → V}, Mem f (piSet A B) → graph (fun x => app f x) A = f
  graph_dom_unique : ∀ {F F' : V → V} {A A' : V}, graph F A = graph F' A' → A = A'
  piSet_mem_univ : ∀ {n : Nat} {A : V} {B : V → V}, n ≠ 0 → n ≤ N →
    Mem A (univ n) → (∀ x, Mem x A → Mem (B x) (univ n)) → Mem (piSet A B) (univ n)
  sep_mem_univ : ∀ {n : Nat} {A : V} {P : V → Prop}, n ≤ N →
    Mem A (univ n) → Mem (sep A P) (univ n)
  pt_not_mem_univ_zero : ¬ Mem pt (univ 0)
  pt_subsingleton : ∀ {x y : V}, Mem x pt → Mem y pt → Mem x one → x = y -- CONTROL: weaker
  graph_not_mem_pt : ∀ {F : V → V} {A : V}, ¬ Mem (graph F A) pt

end BoundedChainTests.ShapeControlA

namespace BoundedChainTests.ShapeControlB

universe u

class SetLibB (N : Nat) (V : Type u) where
  Mem : V → V → Prop
  ext : ∀ {x y : V}, (∀ z, Mem z x ↔ Mem z y) → x = y
  sep : V → (V → Prop) → V
  mem_sep : ∀ {A : V} {P : V → Prop} {z : V}, Mem z (sep A P) ↔ Mem z A ∧ P z
  pt : V
  one : V
  mem_one : ∀ {z : V}, Mem z one ↔ z = pt
  univ : Nat → V
  mem_univ_zero : ∀ {T : V}, Mem T (univ 0) ↔ ∀ z, Mem z T → z = pt
  univ_mem_succ : ∀ n : Nat, n < N → Mem (univ n) (univ (n + 1))
  univ_mono : ∀ {m n : Nat} {x : V}, m ≤ n → n ≤ N → Mem x (univ m) → Mem x (univ n)
  graph : (V → V) → V → V
  piSet : V → (V → V) → V
  app : V → V → V
  app_pt : ∀ a : V, app pt a = pt
  app_graph : ∀ {F : V → V} {A a : V}, Mem a A → app (graph F A) a = F a
  graph_ne_pt : ∀ {F : V → V} {A : V}, graph F A ≠ pt
  graph_congr : ∀ {F F' : V → V} {A : V}, (∀ x, Mem x A → F x = F' x) → graph F A = graph F' A
  piSet_congr : ∀ {A : V} {B B' : V → V}, (∀ x, Mem x A → B x = B' x) → piSet A B = piSet A B'
  graph_mem_piSet : ∀ {A : V} {F B : V → V},
    (∀ x, Mem x A → Mem (F x) (B x)) → Mem (graph F A) (piSet A B)
  app_mem_piSet : ∀ {A f a : V} {B : V → V}, Mem f (piSet A B) → Mem a A → Mem (app f a) (B a)
  graph_app_eq : ∀ {A f : V} {B : V → V}, Mem f (piSet A B) → graph (fun x => app f x) A = f
  graph_dom_unique : ∀ {F F' : V → V} {A A' : V}, graph F A = graph F' A' → A = A'
  piSet_mem_univ : ∀ {n : Nat} {A : V} {B : V → V}, n ≠ 0 → n ≤ N →
    Mem A (univ n) → (∀ x, Mem x A → Mem (B x) (univ n)) → Mem (piSet A B) (univ n)
  sep_mem_univ : ∀ {n : Nat} {A : V} {P : V → Prop}, -- CONTROL: upstream's form, no bound
    Mem A (univ n) → Mem (sep A P) (univ n)
  pt_not_mem_univ_zero : 0 ≤ N → ¬ Mem pt (univ 0) -- CONTROL: a bound premise not in the design's list
  pt_subsingleton : ∀ {x y : V}, Mem x pt → Mem y pt → x = y
  graph_not_mem_pt : ∀ {F : V → V} {A : V}, ¬ Mem (graph F A) pt

end BoundedChainTests.ShapeControlB

namespace BoundedChainTests.ShapeControlC

universe u

class SetLibB (N : Nat) (V : Type u) where
  Mem : V → V → Prop
  ext : ∀ {x y : V}, (∀ z, Mem z x ↔ Mem z y) → x = y
  sep : V → (V → Prop) → V
  mem_sep : ∀ {A : V} {P : V → Prop} {z : V}, Mem z (sep A P) ↔ Mem z A ∧ P z
  pt : V
  one : V
  mem_one : ∀ {z : V}, Mem z one ↔ z = pt
  univ : Nat → V
  mem_univ_zero : ∀ {T : V}, Mem T (univ 0) ↔ ∀ z, Mem z T → z = pt
  univ_mem_succ : ∀ n : Nat, n ≤ N → Mem (univ n) (univ (n + 1)) -- CONTROL: ≤ where the design has <
  univ_mono : ∀ {m n : Nat} {x : V}, m ≤ n → m ≤ N → Mem x (univ m) → Mem x (univ n) -- CONTROL: m, not n
  graph : (V → V) → V → V
  piSet : V → (V → V) → V
  app : V → V → V
  app_pt : ∀ a : V, app pt a = pt
  app_graph : ∀ {F : V → V} {A a : V}, Mem a A → app (graph F A) a = F a
  graph_ne_pt : ∀ {F : V → V} {A : V}, graph F A ≠ pt
  graph_congr : ∀ {F F' : V → V} {A : V}, (∀ x, Mem x A → F x = F' x) → graph F A = graph F' A
  piSet_congr : ∀ {A : V} {B B' : V → V}, (∀ x, Mem x A → B x = B' x) → piSet A B = piSet A B'
  graph_mem_piSet : ∀ {A : V} {F B : V → V},
    (∀ x, Mem x A → Mem (F x) (B x)) → Mem (graph F A) (piSet A B)
  app_mem_piSet : ∀ {A f a : V} {B : V → V}, Mem f (piSet A B) → Mem a A → Mem (app f a) (B a)
  graph_app_eq : ∀ {A f : V} {B : V → V}, Mem f (piSet A B) → graph (fun x => app f x) A = f
  graph_dom_unique : ∀ {F F' : V → V} {A A' : V}, graph F A = graph F' A' → A = A'
  piSet_mem_univ : ∀ {n : Nat} {A : V} {B : V → V}, n ≠ 0 → n + 1 ≤ N → -- CONTROL: n + 1, not n
    Mem A (univ n) → (∀ x, Mem x A → Mem (B x) (univ n)) → Mem (piSet A B) (univ n)
  sep_mem_univ : ∀ {n : Nat} {A : V} {P : V → Prop}, n < N → -- CONTROL: < where the design has ≤
    Mem A (univ n) → Mem (sep A P) (univ n)
  pt_not_mem_univ_zero : ¬ Mem pt (univ 0)
  pt_subsingleton : ∀ {x y : V}, Mem x pt → Mem y pt → x = y
  graph_not_mem_pt : ∀ {F : V → V} {A : V}, ¬ Mem (graph F A) pt

end BoundedChainTests.ShapeControlC

namespace BoundedChainTests.ShapeControlD

universe u

class SetLibB (N : Nat) (V : Type u) where
  Mem : V → V → Prop
  ext : ∀ {x y : V}, (∀ z, Mem z x ↔ Mem z y) → x = y
  sep : V → (V → Prop) → V
  mem_sep : ∀ {A : V} {P : V → Prop} {z : V}, Mem z (sep A P) ↔ Mem z A ∧ P z
  pt : V
  one : V
  mem_one : ∀ {z : V}, Mem z one ↔ z = pt
  univ : Nat → V
  mem_univ_zero : ∀ {T : V}, Mem T (univ 0) ↔ ∀ z, Mem z T → z = pt
  univ_mem_succ : ∀ n : Nat, n < N → Mem (univ n) (univ (n + 1))
  univ_mono : ∀ {m n : Nat}, n ≤ N → ∀ {x : V}, m ≤ n → Mem x (univ m) → Mem x (univ n) -- CONTROL: between the variables
  graph : (V → V) → V → V
  piSet : V → (V → V) → V
  app : V → V → V
  app_pt : ∀ a : V, app pt a = pt
  app_graph : ∀ {F : V → V} {A a : V}, Mem a A → app (graph F A) a = F a
  graph_ne_pt : ∀ {F : V → V} {A : V}, graph F A ≠ pt
  graph_congr : ∀ {F F' : V → V} {A : V}, (∀ x, Mem x A → F x = F' x) → graph F A = graph F' A
  piSet_congr : ∀ {A : V} {B B' : V → V}, (∀ x, Mem x A → B x = B' x) → piSet A B = piSet A B'
  graph_mem_piSet : ∀ {A : V} {F B : V → V},
    (∀ x, Mem x A → Mem (F x) (B x)) → Mem (graph F A) (piSet A B)
  app_mem_piSet : ∀ {A f a : V} {B : V → V}, Mem f (piSet A B) → Mem a A → Mem (app f a) (B a)
  graph_app_eq : ∀ {A f : V} {B : V → V}, Mem f (piSet A B) → graph (fun x => app f x) A = f
  graph_dom_unique : ∀ {F F' : V → V} {A A' : V}, graph F A = graph F' A' → A = A'
  piSet_mem_univ : ∀ {n : Nat} {A : V} {B : V → V}, n ≤ N → n ≠ 0 → -- CONTROL: before n ≠ 0
    Mem A (univ n) → (∀ x, Mem x A → Mem (B x) (univ n)) → Mem (piSet A B) (univ n)
  sep_mem_univ : ∀ {n : Nat} {A : V} {P : V → Prop},
    Mem A (univ n) → n ≤ N → Mem (sep A P) (univ n) -- CONTROL: after a hypothesis, not first
  pt_not_mem_univ_zero : ¬ Mem pt (univ 0)
  pt_subsingleton : ∀ {x y : V}, Mem x pt → Mem y pt → x = y
  graph_not_mem_pt : ∀ {F : V → V} {A : V}, ¬ Mem (graph F A) pt

end BoundedChainTests.ShapeControlD

namespace BoundedChainTests.ShapeControlE

universe u

-- `[_h : n ≤ N]` is not a class: Lean refuses an instance binder of it unless this check is off
set_option checkBinderAnnotations false in
class SetLibB (N : Nat) (V : Type u) where
  Mem : V → V → Prop
  ext : ∀ {x y : V}, (∀ z, Mem z x ↔ Mem z y) → x = y
  sep : V → (V → Prop) → V
  mem_sep : ∀ {A : V} {P : V → Prop} {z : V}, Mem z (sep A P) ↔ Mem z A ∧ P z
  pt : V
  one : V
  mem_one : ∀ {z : V}, Mem z one ↔ z = pt
  univ : Nat → V
  mem_univ_zero : ∀ {T : V}, Mem T (univ 0) ↔ ∀ z, Mem z T → z = pt
  univ_mem_succ : ∀ n : Nat, ∀ {_h : n < N}, Mem (univ n) (univ (n + 1)) -- CONTROL: implicit
  univ_mono : ∀ {m n : Nat} {x : V}, m ≤ n → n ≤ N → Mem x (univ m) → Mem x (univ n)
  graph : (V → V) → V → V
  piSet : V → (V → V) → V
  app : V → V → V
  app_pt : ∀ a : V, app pt a = pt
  app_graph : ∀ {F : V → V} {A a : V}, Mem a A → app (graph F A) a = F a
  graph_ne_pt : ∀ {F : V → V} {A : V}, graph F A ≠ pt
  graph_congr : ∀ {F F' : V → V} {A : V}, (∀ x, Mem x A → F x = F' x) → graph F A = graph F' A
  piSet_congr : ∀ {A : V} {B B' : V → V}, (∀ x, Mem x A → B x = B' x) → piSet A B = piSet A B'
  graph_mem_piSet : ∀ {A : V} {F B : V → V},
    (∀ x, Mem x A → Mem (F x) (B x)) → Mem (graph F A) (piSet A B)
  app_mem_piSet : ∀ {A f a : V} {B : V → V}, Mem f (piSet A B) → Mem a A → Mem (app f a) (B a)
  graph_app_eq : ∀ {A f : V} {B : V → V}, Mem f (piSet A B) → graph (fun x => app f x) A = f
  graph_dom_unique : ∀ {F F' : V → V} {A A' : V}, graph F A = graph F' A' → A = A'
  piSet_mem_univ : ∀ {n : Nat} {A : V} {B : V → V}, n ≠ 0 → ∀ [_h : n ≤ N], -- CONTROL: instance-implicit
    Mem A (univ n) → (∀ x, Mem x A → Mem (B x) (univ n)) → Mem (piSet A B) (univ n)
  sep_mem_univ : ∀ {n : Nat} {A : V} {P : V → Prop}, ∀ ⦃_h : n ≤ N⦄, -- CONTROL: strict-implicit
    Mem A (univ n) → Mem (sep A P) (univ n)
  pt_not_mem_univ_zero : ¬ Mem pt (univ 0)
  pt_subsingleton : ∀ {x y : V}, Mem x pt → Mem y pt → x = y
  graph_not_mem_pt : ∀ {F : V → V} {A : V}, ¬ Mem (graph F A) pt

end BoundedChainTests.ShapeControlE

open Lean Meta BoundedChainTests.ShapeGate

#eval show MetaM Unit from do
  let _ ← runGate "CONTROL-A "
    [⟨``Fragment.SetLib, ``BoundedChainTests.ShapeControlA.SetLibB, "SetLibB"⟩] designBounded
  let _ ← runGate "CONTROL-B "
    [⟨``Fragment.SetLib, ``BoundedChainTests.ShapeControlB.SetLibB, "SetLibB"⟩] designBounded
  let _ ← runGate "CONTROL-C "
    [⟨``Fragment.SetLib, ``BoundedChainTests.ShapeControlC.SetLibB, "SetLibB"⟩] designBounded
  let _ ← runGate "CONTROL-D "
    [⟨``Fragment.SetLib, ``BoundedChainTests.ShapeControlD.SetLibB, "SetLibB"⟩] designBounded
  let _ ← runGate "CONTROL-E "
    [⟨``Fragment.SetLib, ``BoundedChainTests.ShapeControlE.SetLibB, "SetLibB"⟩] designBounded
