/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-chain. The link from con-leche's unchanged classes
`Fragment.SetLib`, `Fragment.UnivLib`, `Fragment.IndLib` (whitepaper/Fragment/Lib.lean,
Univ.lean, IndLib.lean at con-leche 4d39834, Apache-2.0; required here from the vendored copy
proved-core/vendor/con-leche-fragment-4d39834/, read only) to the bounded classes.

-/
import BoundedChain.Classes
import BoundedChain.Facts
import Fragment.IndLib

/-!
# The bounded classes assume no more than upstream's

For every bound `N`, a model of an upstream class is a model of the bounded class, on the same
structure: `setLibBOfSetLib N V`, `univLibBOfUnivLib N V`, `indLibBOfIndLib N V` are built from
the upstream fields alone, each bounded law being the upstream law with its bound premise
ignored. The `rfl` lemmas below say the membership, the chain, the point and every operation are
upstream's. These are definitions, not instances.

Last, for the record, the link composes with `Facts.lean`: the facts proved there up to a bound
specialise to the unbounded upstream classes at every index (`Link.univ_not_mem_self`,
`Link.univ_ne_of_lt`, `Link.univ_injective`, `Link.mem_univ_of_mem_of_mem_univ`).

This is the only module of `BoundedChain` that imports the fragment.
-/

namespace BoundedChain

universe u

/-- **Every `Fragment.SetLib V` is a `SetLibB N V`**, for every `N`, on the same structure. -/
@[instance_reducible]
def setLibBOfSetLib (N : Nat) (V : Type u) [L : Fragment.SetLib V] : SetLibB N V where
  Mem := L.Mem
  ext := L.ext
  sep := L.sep
  mem_sep := L.mem_sep
  pt := L.pt
  one := L.one
  mem_one := L.mem_one
  univ := L.univ
  mem_univ_zero := L.mem_univ_zero
  univ_mem_succ := fun n _ => L.univ_mem_succ n
  univ_mono := fun hmn _ hx => L.univ_mono hmn hx
  graph := L.graph
  piSet := L.piSet
  app := L.app
  app_pt := L.app_pt
  app_graph := L.app_graph
  graph_ne_pt := L.graph_ne_pt
  graph_congr := L.graph_congr
  piSet_congr := L.piSet_congr
  graph_mem_piSet := L.graph_mem_piSet
  app_mem_piSet := L.app_mem_piSet
  graph_app_eq := L.graph_app_eq
  graph_dom_unique := L.graph_dom_unique
  piSet_mem_univ := fun hn0 _ hA hB => L.piSet_mem_univ hn0 hA hB
  sep_mem_univ := fun _ hA => L.sep_mem_univ hA
  pt_not_mem_univ_zero := L.pt_not_mem_univ_zero
  pt_subsingleton := L.pt_subsingleton
  graph_not_mem_pt := L.graph_not_mem_pt

/-- **Every `Fragment.UnivLib V` is a `UnivLibB N V`**, for every `N`, on the same structure. -/
@[instance_reducible]
def univLibBOfUnivLib (N : Nat) (V : Type u) [L : Fragment.UnivLib V] : UnivLibB N V where
  toSetLibB := setLibBOfSetLib N V
  upair := L.upair
  mem_upair := L.mem_upair
  sUnion := L.sUnion
  mem_sUnion := L.mem_sUnion
  power := L.power
  mem_power := L.mem_power
  image := L.image
  mem_image := L.mem_image
  nat := L.nat
  nat_inj := L.nat_inj
  omega := L.omega
  mem_omega := L.mem_omega
  univ_trans := fun hn0 _ hA hx => L.univ_trans hn0 hA hx
  upair_mem_univ := fun hn0 _ ha hb => L.upair_mem_univ hn0 ha hb
  sUnion_mem_univ := fun hn0 _ hx => L.sUnion_mem_univ hn0 hx
  power_mem_univ := fun hn0 _ hx => L.power_mem_univ hn0 hx
  image_mem_univ := fun hn0 _ hA hf => L.image_mem_univ hn0 hA hf
  omega_mem_univ := fun hn0 _ => L.omega_mem_univ hn0

/-- **Every `Fragment.IndLib V` is an `IndLibB N V`**, for every `N`, on the same structure. -/
@[instance_reducible]
def indLibBOfIndLib (N : Nat) (V : Type u) [L : Fragment.IndLib V] : IndLibB N V where
  toUnivLibB := univLibBOfUnivLib N V
  tuple := L.tuple
  tuple_inj := L.tuple_inj
  tuple_mem_univ := fun hn0 _ hxs => L.tuple_mem_univ hn0 hxs
  tag := L.tag
  tag_inj := L.tag_inj
  tag_mem_univ := fun hn0 _ hx => L.tag_mem_univ hn0 hx
  tag_ne_pt := L.tag_ne_pt
  tag_not_mem_pt := L.tag_not_mem_pt

/-! ## The linked structures are upstream's -/

section SetLibRfl

variable (N : Nat) (V : Type u) [L : Fragment.SetLib V]

theorem setLibBOfSetLib_Mem : (setLibBOfSetLib N V).Mem = L.Mem := rfl
theorem setLibBOfSetLib_univ : (setLibBOfSetLib N V).univ = L.univ := rfl
theorem setLibBOfSetLib_pt : (setLibBOfSetLib N V).pt = L.pt := rfl
theorem setLibBOfSetLib_one : (setLibBOfSetLib N V).one = L.one := rfl
theorem setLibBOfSetLib_sep : (setLibBOfSetLib N V).sep = L.sep := rfl
theorem setLibBOfSetLib_graph : (setLibBOfSetLib N V).graph = L.graph := rfl
theorem setLibBOfSetLib_piSet : (setLibBOfSetLib N V).piSet = L.piSet := rfl
theorem setLibBOfSetLib_app : (setLibBOfSetLib N V).app = L.app := rfl

end SetLibRfl

section UnivLibRfl

variable (N : Nat) (V : Type u) [L : Fragment.UnivLib V]

theorem univLibBOfUnivLib_toSetLibB :
    (univLibBOfUnivLib N V).toSetLibB = setLibBOfSetLib N V := rfl
theorem univLibBOfUnivLib_Mem : (univLibBOfUnivLib N V).Mem = L.Mem := rfl
theorem univLibBOfUnivLib_univ : (univLibBOfUnivLib N V).univ = L.univ := rfl
theorem univLibBOfUnivLib_pt : (univLibBOfUnivLib N V).pt = L.pt := rfl
theorem univLibBOfUnivLib_one : (univLibBOfUnivLib N V).one = L.one := rfl
theorem univLibBOfUnivLib_sep : (univLibBOfUnivLib N V).sep = L.sep := rfl
theorem univLibBOfUnivLib_graph : (univLibBOfUnivLib N V).graph = L.graph := rfl
theorem univLibBOfUnivLib_piSet : (univLibBOfUnivLib N V).piSet = L.piSet := rfl
theorem univLibBOfUnivLib_app : (univLibBOfUnivLib N V).app = L.app := rfl
theorem univLibBOfUnivLib_upair : (univLibBOfUnivLib N V).upair = L.upair := rfl
theorem univLibBOfUnivLib_sUnion : (univLibBOfUnivLib N V).sUnion = L.sUnion := rfl
theorem univLibBOfUnivLib_power : (univLibBOfUnivLib N V).power = L.power := rfl
theorem univLibBOfUnivLib_image : (univLibBOfUnivLib N V).image = L.image := rfl
theorem univLibBOfUnivLib_nat : (univLibBOfUnivLib N V).nat = L.nat := rfl
theorem univLibBOfUnivLib_omega : (univLibBOfUnivLib N V).omega = L.omega := rfl

end UnivLibRfl

section IndLibRfl

variable (N : Nat) (V : Type u) [L : Fragment.IndLib V]

theorem indLibBOfIndLib_toUnivLibB :
    (indLibBOfIndLib N V).toUnivLibB = univLibBOfUnivLib N V := rfl
theorem indLibBOfIndLib_Mem : (indLibBOfIndLib N V).Mem = L.Mem := rfl
theorem indLibBOfIndLib_univ : (indLibBOfIndLib N V).univ = L.univ := rfl
theorem indLibBOfIndLib_pt : (indLibBOfIndLib N V).pt = L.pt := rfl
theorem indLibBOfIndLib_one : (indLibBOfIndLib N V).one = L.one := rfl
theorem indLibBOfIndLib_sep : (indLibBOfIndLib N V).sep = L.sep := rfl
theorem indLibBOfIndLib_graph : (indLibBOfIndLib N V).graph = L.graph := rfl
theorem indLibBOfIndLib_piSet : (indLibBOfIndLib N V).piSet = L.piSet := rfl
theorem indLibBOfIndLib_app : (indLibBOfIndLib N V).app = L.app := rfl
theorem indLibBOfIndLib_upair : (indLibBOfIndLib N V).upair = L.upair := rfl
theorem indLibBOfIndLib_sUnion : (indLibBOfIndLib N V).sUnion = L.sUnion := rfl
theorem indLibBOfIndLib_power : (indLibBOfIndLib N V).power = L.power := rfl
theorem indLibBOfIndLib_image : (indLibBOfIndLib N V).image = L.image := rfl
theorem indLibBOfIndLib_nat : (indLibBOfIndLib N V).nat = L.nat := rfl
theorem indLibBOfIndLib_omega : (indLibBOfIndLib N V).omega = L.omega := rfl
theorem indLibBOfIndLib_tuple : (indLibBOfIndLib N V).tuple = L.tuple := rfl
theorem indLibBOfIndLib_tag : (indLibBOfIndLib N V).tag = L.tag := rfl

end IndLibRfl

/-! ## For the record: the bounded facts specialise to upstream at every index

Each is a one-liner: take the bound to be the index (or the sum of the two indices) and read the
fact off `Facts.lean` through the link. -/

namespace Link

/-- Upstream: no universe is a member of itself (at every `n`, through the link at `N = n`). -/
theorem univ_not_mem_self {V : Type u} [L : Fragment.SetLib V] (n : Nat) :
    ¬ L.Mem (L.univ n) (L.univ n) :=
  SetLibB.univ_not_mem_self (S := setLibBOfSetLib n V) (Nat.le_refl n)

/-- Upstream: a lower universe is never equal to a higher one (through the link at `N = n`). -/
theorem univ_ne_of_lt {V : Type u} [L : Fragment.SetLib V] {m n : Nat} (h : m < n) :
    L.univ m ≠ L.univ n :=
  SetLibB.univ_ne_of_lt (S := setLibBOfSetLib n V) h (Nat.le_refl n)

/-- Upstream: the universes are pairwise distinct (through the link at `N = m + n`). -/
theorem univ_injective {V : Type u} [L : Fragment.SetLib V] {m n : Nat}
    (he : L.univ m = L.univ n) : m = n :=
  SetLibB.univ_injOn (S := setLibBOfSetLib (m + n) V) (Nat.le_add_right m n)
    (Nat.le_add_left n m) he

/-- Upstream `IndLib.mem_univ_of_mem_of_mem_univ`, from `Fragment.UnivLib` alone, through the
link at `N = n`. -/
theorem mem_univ_of_mem_of_mem_univ {V : Type u} [L : Fragment.UnivLib V] {n k : Nat} {A x : V}
    (hn0 : n ≠ 0) (hk : k ≤ n) (hA : L.Mem A (L.univ k)) (hx : L.Mem x A) :
    L.Mem x (L.univ n) :=
  UnivLibB.mem_univ_of_mem_of_mem_univ (U := univLibBOfUnivLib n V) hn0 (Nat.le_refl n) hk hA hx

end Link

end BoundedChain
