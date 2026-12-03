/-
SPDX-License-Identifier: Apache-2.0
Part of bounded-chain. Facts derived from the bounded classes of
`BoundedChain/Classes.lean`. Several are bounded copies of con-leche's own derived lemmas
(whitepaper/Fragment/Univ.lean and IndLib.lean at con-leche 4d39834, Apache-2.0; vendored
unchanged in proved-core/vendor/con-leche-fragment-4d39834/), or of proved-core's
`ProvedCore/IndModel/TupleTag.lean` (MIT OR Apache-2.0).

-/
import BoundedChain.Classes

/-!
# Facts from the bounded classes

Lean core only: this file imports `BoundedChain.Classes` and nothing else.

**How `N` is fixed.** `N` is an ordinary class parameter, so a bare field
(`univ n`, `Mem`, `pt`) would leave `N` to instance search, which cannot find it. In this file
every definition takes `N` explicitly as its first argument (`russell N A`, `empty N`,
`sing N a`, `binUnion N x y`, `Sub N A B`), and every statement names the instance: a section
binds `[S : SetLibB N V]` (or `[U : UnivLibB N V]`) and the statement writes `S.Mem`, `S.univ n`,
`U.upair a b`. In the theorems `N` is implicit: it is fixed by the named instance (and by the
bound hypotheses).

* From `SetLibB N V`: Russell's set; no universe up to the bound is a member of itself
  (`univ_not_mem_self`); each universe is a member of every higher one up to the bound
  (`univ_mem_univ`); so the universes `univ 0 … univ N` are pairwise distinct (`univ_ne_of_lt`,
  `univ_injOn`); `{pt}` is a member of each of them.
* From `UnivLibB N V`: inclusion, the empty set, singletons and binary unions, with their
  universe laws up to the bound (bounded copies of upstream `Univ.lean`), and upstream
  `IndLib.lean`'s `mem_univ_of_mem_of_mem_univ`. Every lemma whose upstream form takes `n ≠ 0`
  takes `n ≤ N` in addition to it; one that takes no `n ≠ 0` upstream takes `n ≤ N` only.
* Weakening: from the class at `M` and `N ≤ M`, the class at `N` on the same data
  (`SetLibB.ofLe`, `UnivLibB.ofLe`, `IndLibB.ofLe`). These are definitions, not instances.
-/

namespace BoundedChain

universe u

/-! ## From `SetLibB N V` -/

namespace SetLibB

/-- Inclusion. -/
def Sub (N : Nat) {V : Type u} [S : SetLibB N V] (A B : V) : Prop := ∀ x, S.Mem x A → S.Mem x B

/-- Russell's set below `A`: the members of `A` that are not members of themselves. -/
def russell (N : Nat) {V : Type u} [S : SetLibB N V] (A : V) : V := S.sep A fun z => ¬ S.Mem z z

section Facts

variable {N : Nat} {V : Type u} [S : SetLibB N V]

theorem Sub.refl (A : V) : Sub N A A := fun _ h => h

theorem Sub.trans {A B C : V} (h₁ : Sub N A B) (h₂ : Sub N B C) : Sub N A C :=
  fun x hx => h₂ x (h₁ x hx)

theorem Sub.antisymm {A B : V} (h₁ : Sub N A B) (h₂ : Sub N B A) : A = B :=
  S.ext fun z => ⟨h₁ z, h₂ z⟩

theorem sep_sub {A : V} {P : V → Prop} : Sub N (S.sep A P) A := fun _ h => (S.mem_sep.mp h).1

theorem russell_not_mem_self (A : V) : ¬ S.Mem (russell N A) (russell N A) := fun h =>
  (S.mem_sep.mp h).2 h

/-- Russell's argument: the Russell set of `A` is not a member of `A`. -/
theorem russell_not_mem (A : V) : ¬ S.Mem (russell N A) A := fun h =>
  russell_not_mem_self (S := S) A (S.mem_sep.mpr ⟨h, russell_not_mem_self (S := S) A⟩)

/-- No universe up to the bound is a member of itself: else its Russell set, a separation,
would be a member of it (`sep_mem_univ`, asked up to the bound). -/
theorem univ_not_mem_self {n : Nat} (hn : n ≤ N) : ¬ S.Mem (S.univ n) (S.univ n) := fun h =>
  russell_not_mem (S := S) (S.univ n) (S.sep_mem_univ hn h)

/-- A universe is a member of every higher one up to the bound (the chain and cumulativity). -/
theorem univ_mem_univ {m n : Nat} (h : m < n) (hn : n ≤ N) : S.Mem (S.univ m) (S.univ n) :=
  S.univ_mono h hn (S.univ_mem_succ m (Nat.lt_of_lt_of_le h hn))

/-- A lower universe is never equal to a higher one up to the bound: it is a member of it. -/
theorem univ_ne_of_lt {m n : Nat} (h : m < n) (hn : n ≤ N) : S.univ m ≠ S.univ n := by
  intro he
  have h1 : S.Mem (S.univ m) (S.univ n) := univ_mem_univ (S := S) h hn
  rw [← he] at h1
  exact univ_not_mem_self (S := S) (Nat.le_trans (Nat.le_of_lt h) hn) h1

/-- The universes `univ 0 … univ N` are pairwise distinct. -/
theorem univ_injOn {m n : Nat} (hm : m ≤ N) (hn : n ≤ N) (he : S.univ m = S.univ n) : m = n := by
  cases Nat.lt_or_ge m n with
  | inl h => exact absurd he (univ_ne_of_lt (S := S) h hn)
  | inr h =>
    cases Nat.lt_or_ge n m with
    | inl h' => exact absurd he.symm (univ_ne_of_lt (S := S) h' hm)
    | inr h' => exact Nat.le_antisymm h' h

/-- `{pt}` is a truth value. -/
theorem one_mem_univ_zero : S.Mem S.one (S.univ 0) :=
  S.mem_univ_zero.mpr fun _ hz => S.mem_one.mp hz

/-- `{pt}` is a member of every universe up to the bound. -/
theorem one_mem_univ {n : Nat} (hn : n ≤ N) : S.Mem S.one (S.univ n) :=
  S.univ_mono (Nat.zero_le n) hn (one_mem_univ_zero (S := S))

end Facts

end SetLibB

/-! ## From `UnivLibB N V`: bounded copies of upstream `Univ.lean` -/

namespace UnivLibB

/-- The empty set: the members of `{pt}` that are not. -/
def empty (N : Nat) {V : Type u} [U : UnivLibB N V] : V := U.sep U.one fun _ => False

/-- The singleton. -/
def sing (N : Nat) {V : Type u} [U : UnivLibB N V] (a : V) : V := U.upair a a

/-- Binary union. -/
def binUnion (N : Nat) {V : Type u} [U : UnivLibB N V] (x y : V) : V := U.sUnion (U.upair x y)

section Facts

variable {N : Nat} {V : Type u} [U : UnivLibB N V]

/-- A subset of a member of a universe up to the bound is a member: at a positive universe it
is a member of the power set, which is a member; at `univ 0` it is a subset of `{pt}`.
Upstream: `UnivLib.mem_univ_of_sub` (`whitepaper/Fragment/Univ.lean`). -/
theorem mem_univ_of_sub {n : Nat} {A B : V} (hn : n ≤ N) (hA : U.Mem A (U.univ n))
    (h : SetLibB.Sub N B A) : U.Mem B (U.univ n) := by
  cases n with
  | zero => exact U.mem_univ_zero.mpr fun z hz => U.mem_univ_zero.mp hA z (h z hz)
  | succ n =>
    exact U.univ_trans (Nat.succ_ne_zero n) hn (U.power_mem_univ (Nat.succ_ne_zero n) hn hA)
      (U.mem_power.mpr h)

theorem not_mem_empty (z : V) : ¬ U.Mem z (empty N) := fun h => (U.mem_sep.mp h).2

theorem empty_sub (A : V) : SetLibB.Sub N (empty N) A := fun z hz =>
  absurd hz (not_mem_empty (U := U) z)

/-- The empty set is a member of every universe up to the bound. -/
theorem empty_mem_univ {n : Nat} (hn : n ≤ N) : U.Mem (empty N) (U.univ n) :=
  U.univ_mono (Nat.zero_le n) hn
    (U.mem_univ_zero.mpr fun z hz => absurd hz (not_mem_empty (U := U) z))

theorem mem_sing {z a : V} : U.Mem z (sing N a) ↔ z = a := by
  unfold sing; rw [U.mem_upair, or_self]

theorem sing_mem_univ {n : Nat} {a : V} (hn0 : n ≠ 0) (hn : n ≤ N) (ha : U.Mem a (U.univ n)) :
    U.Mem (sing N a) (U.univ n) := U.upair_mem_univ hn0 hn ha ha

theorem mem_binUnion {z x y : V} : U.Mem z (binUnion N x y) ↔ U.Mem z x ∨ U.Mem z y := by
  unfold binUnion
  rw [U.mem_sUnion]
  constructor
  · rintro ⟨w, hw, hz⟩
    rcases U.mem_upair.mp hw with rfl | rfl
    · exact Or.inl hz
    · exact Or.inr hz
  · rintro (h | h)
    · exact ⟨x, U.mem_upair.mpr (Or.inl rfl), h⟩
    · exact ⟨y, U.mem_upair.mpr (Or.inr rfl), h⟩

theorem binUnion_mem_univ {n : Nat} {x y : V} (hn0 : n ≠ 0) (hn : n ≤ N)
    (hx : U.Mem x (U.univ n)) (hy : U.Mem y (U.univ n)) : U.Mem (binUnion N x y) (U.univ n) :=
  U.sUnion_mem_univ hn0 hn (U.upair_mem_univ hn0 hn hx hy)

/-- A member of a universe below `n` is a member of `univ n` (`n` positive, up to the bound):
cumulativity together with transitivity. Upstream: `IndLib.mem_univ_of_mem_of_mem_univ`
(`whitepaper/Fragment/IndLib.lean`), which needs only the universe laws. -/
theorem mem_univ_of_mem_of_mem_univ {n k : Nat} {A x : V} (hn0 : n ≠ 0) (hn : n ≤ N)
    (hk : k ≤ n) (hA : U.Mem A (U.univ k)) (hx : U.Mem x A) : U.Mem x (U.univ n) :=
  U.univ_trans hn0 hn (U.univ_mono hk hn hA) hx

end Facts

end UnivLibB

/-! ## Weakening the bound: the class at `M` gives the class at every `N ≤ M`

Definitions, not instances: an instance would make every `SetLibB M V` an instance at every
`N`, and instance search would loop or compete. -/

/-- `SetLibB M V` with `N ≤ M` gives `SetLibB N V`, on the same data. -/
@[instance_reducible]
def SetLibB.ofLe (N : Nat) {M : Nat} (h : N ≤ M) {V : Type u} [S : SetLibB M V] : SetLibB N V where
  Mem := S.Mem
  ext := S.ext
  sep := S.sep
  mem_sep := S.mem_sep
  pt := S.pt
  one := S.one
  mem_one := S.mem_one
  univ := S.univ
  mem_univ_zero := S.mem_univ_zero
  univ_mem_succ := fun n hn => S.univ_mem_succ n (Nat.lt_of_lt_of_le hn h)
  univ_mono := fun hmn hn hx => S.univ_mono hmn (Nat.le_trans hn h) hx
  graph := S.graph
  piSet := S.piSet
  app := S.app
  app_pt := S.app_pt
  app_graph := S.app_graph
  graph_ne_pt := S.graph_ne_pt
  graph_congr := S.graph_congr
  piSet_congr := S.piSet_congr
  graph_mem_piSet := S.graph_mem_piSet
  app_mem_piSet := S.app_mem_piSet
  graph_app_eq := S.graph_app_eq
  graph_dom_unique := S.graph_dom_unique
  piSet_mem_univ := fun hn0 hn hA hB => S.piSet_mem_univ hn0 (Nat.le_trans hn h) hA hB
  sep_mem_univ := fun hn hA => S.sep_mem_univ (Nat.le_trans hn h) hA
  pt_not_mem_univ_zero := S.pt_not_mem_univ_zero
  pt_subsingleton := S.pt_subsingleton
  graph_not_mem_pt := S.graph_not_mem_pt

/-- `UnivLibB M V` with `N ≤ M` gives `UnivLibB N V`, on the same data. -/
@[instance_reducible]
def UnivLibB.ofLe (N : Nat) {M : Nat} (h : N ≤ M) {V : Type u} [U : UnivLibB M V] :
    UnivLibB N V where
  toSetLibB := SetLibB.ofLe N h (S := U.toSetLibB)
  upair := U.upair
  mem_upair := U.mem_upair
  sUnion := U.sUnion
  mem_sUnion := U.mem_sUnion
  power := U.power
  mem_power := U.mem_power
  image := U.image
  mem_image := U.mem_image
  nat := U.nat
  nat_inj := U.nat_inj
  omega := U.omega
  mem_omega := U.mem_omega
  univ_trans := fun hn0 hn hA hx => U.univ_trans hn0 (Nat.le_trans hn h) hA hx
  upair_mem_univ := fun hn0 hn ha hb => U.upair_mem_univ hn0 (Nat.le_trans hn h) ha hb
  sUnion_mem_univ := fun hn0 hn hx => U.sUnion_mem_univ hn0 (Nat.le_trans hn h) hx
  power_mem_univ := fun hn0 hn hx => U.power_mem_univ hn0 (Nat.le_trans hn h) hx
  image_mem_univ := fun hn0 hn hA hf => U.image_mem_univ hn0 (Nat.le_trans hn h) hA hf
  omega_mem_univ := fun hn0 hn => U.omega_mem_univ hn0 (Nat.le_trans hn h)

/-- `IndLibB M V` with `N ≤ M` gives `IndLibB N V`, on the same data. -/
@[instance_reducible]
def IndLibB.ofLe (N : Nat) {M : Nat} (h : N ≤ M) {V : Type u} [I : IndLibB M V] :
    IndLibB N V where
  toUnivLibB := UnivLibB.ofLe N h (U := I.toUnivLibB)
  tuple := I.tuple
  tuple_inj := I.tuple_inj
  tuple_mem_univ := fun hn0 hn hxs => I.tuple_mem_univ hn0 (Nat.le_trans hn h) hxs
  tag := I.tag
  tag_inj := I.tag_inj
  tag_mem_univ := fun hn0 hn hx => I.tag_mem_univ hn0 (Nat.le_trans hn h) hx
  tag_ne_pt := I.tag_ne_pt
  tag_not_mem_pt := I.tag_not_mem_pt

/-! The weakened structures are the given ones: same membership, chain, point, tuples, tags. -/

theorem SetLibB.ofLe_Mem (N : Nat) {M : Nat} (h : N ≤ M) {V : Type u} [S : SetLibB M V] :
    (SetLibB.ofLe N h (V := V)).Mem = S.Mem := rfl

theorem SetLibB.ofLe_univ (N : Nat) {M : Nat} (h : N ≤ M) {V : Type u} [S : SetLibB M V] :
    (SetLibB.ofLe N h (V := V)).univ = S.univ := rfl

theorem SetLibB.ofLe_pt (N : Nat) {M : Nat} (h : N ≤ M) {V : Type u} [S : SetLibB M V] :
    (SetLibB.ofLe N h (V := V)).pt = S.pt := rfl

theorem UnivLibB.ofLe_Mem (N : Nat) {M : Nat} (h : N ≤ M) {V : Type u} [U : UnivLibB M V] :
    (UnivLibB.ofLe N h (V := V)).Mem = U.Mem := rfl

theorem UnivLibB.ofLe_univ (N : Nat) {M : Nat} (h : N ≤ M) {V : Type u} [U : UnivLibB M V] :
    (UnivLibB.ofLe N h (V := V)).univ = U.univ := rfl

theorem UnivLibB.ofLe_pt (N : Nat) {M : Nat} (h : N ≤ M) {V : Type u} [U : UnivLibB M V] :
    (UnivLibB.ofLe N h (V := V)).pt = U.pt := rfl

theorem IndLibB.ofLe_Mem (N : Nat) {M : Nat} (h : N ≤ M) {V : Type u} [I : IndLibB M V] :
    (IndLibB.ofLe N h (V := V)).Mem = I.Mem := rfl

theorem IndLibB.ofLe_univ (N : Nat) {M : Nat} (h : N ≤ M) {V : Type u} [I : IndLibB M V] :
    (IndLibB.ofLe N h (V := V)).univ = I.univ := rfl

theorem IndLibB.ofLe_pt (N : Nat) {M : Nat} (h : N ≤ M) {V : Type u} [I : IndLibB M V] :
    (IndLibB.ofLe N h (V := V)).pt = I.pt := rfl

theorem IndLibB.ofLe_tuple (N : Nat) {M : Nat} (h : N ≤ M) {V : Type u} [I : IndLibB M V] :
    (IndLibB.ofLe N h (V := V)).tuple = I.tuple := rfl

theorem IndLibB.ofLe_tag (N : Nat) {M : Nat} (h : N ≤ M) {V : Type u} [I : IndLibB M V] :
    (IndLibB.ofLe N h (V := V)).tag = I.tag := rfl

end BoundedChain
