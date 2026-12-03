/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
The bridge from bounded-chain's classes to ours.
-/
import BoundedChain.Classes
import BoundedFragment.IndLib

/-!
# The bridge from bounded-chain's classes to ours

bounded-chain's classes carry the bound as a class parameter (`SetLibB N V`, `UnivLibB N V`,
`IndLibB N V`, 54 fields in all); bounded-fragment's carry it as a field (`SetLib V` with `bound`
first, then the same 54 fields in the same order, `UnivLib extends SetLib`, `IndLib extends
UnivLib`). The three definitions below build ours from theirs with `bound := N` and every other
field the given instance's own, written out one by one: so each bounded law of ours, at `bound := N`,
is the corresponding bounded-chain law at `N` by definitional unfolding (the shape test
`BoundedFragmentLinkTests/BridgeShape.lean` checks all 54 by a metaprogram). They are definitions,
not instances: a statement over `IndLibB N V` names the structure it uses.
-/

namespace BoundedFragment

universe u

/-- **Our `SetLib` from bounded-chain's `SetLibB N`**: `bound := N`, every other field the given
instance's. -/
@[instance_reducible]
def SetLib.ofSetLibB (N : Nat) (V : Type u) [S : BoundedChain.SetLibB N V] : SetLib V where
  bound := N
  Mem := S.Mem
  ext := S.ext
  sep := S.sep
  mem_sep := S.mem_sep
  pt := S.pt
  one := S.one
  mem_one := S.mem_one
  univ := S.univ
  mem_univ_zero := S.mem_univ_zero
  univ_mem_succ := S.univ_mem_succ
  univ_mono := S.univ_mono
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
  piSet_mem_univ := S.piSet_mem_univ
  sep_mem_univ := S.sep_mem_univ
  pt_not_mem_univ_zero := S.pt_not_mem_univ_zero
  pt_subsingleton := S.pt_subsingleton
  graph_not_mem_pt := S.graph_not_mem_pt

/-- **Our `UnivLib` from bounded-chain's `UnivLibB N`**: its `SetLib` is `SetLib.ofSetLibB N V`
of the given instance's `SetLibB N`, every other field the given instance's. -/
@[instance_reducible]
def UnivLib.ofUnivLibB (N : Nat) (V : Type u) [U : BoundedChain.UnivLibB N V] : UnivLib V where
  toSetLib := SetLib.ofSetLibB N V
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
  univ_trans := U.univ_trans
  upair_mem_univ := U.upair_mem_univ
  sUnion_mem_univ := U.sUnion_mem_univ
  power_mem_univ := U.power_mem_univ
  image_mem_univ := U.image_mem_univ
  omega_mem_univ := U.omega_mem_univ

/-- **Our `IndLib` from bounded-chain's `IndLibB N`**: its `UnivLib` is `UnivLib.ofUnivLibB N V`
of the given instance's `UnivLibB N`, every other field the given instance's. -/
@[instance_reducible]
def IndLib.ofIndLibB (N : Nat) (V : Type u) [I : BoundedChain.IndLibB N V] : IndLib V where
  toUnivLib := UnivLib.ofUnivLibB N V
  tuple := I.tuple
  tuple_inj := I.tuple_inj
  tuple_mem_univ := I.tuple_mem_univ
  tag := I.tag
  tag_inj := I.tag_inj
  tag_mem_univ := I.tag_mem_univ
  tag_ne_pt := I.tag_ne_pt
  tag_not_mem_pt := I.tag_not_mem_pt

/-! ## The data fields, by `rfl` -/

section SetLibFields

variable (N : Nat) (V : Type u) [S : BoundedChain.SetLibB N V]

theorem SetLib.ofSetLibB_bound : @SetLib.bound V (SetLib.ofSetLibB N V) = N := rfl
theorem SetLib.ofSetLibB_Mem : @SetLib.Mem V (SetLib.ofSetLibB N V) = S.Mem := rfl
theorem SetLib.ofSetLibB_sep : @SetLib.sep V (SetLib.ofSetLibB N V) = S.sep := rfl
theorem SetLib.ofSetLibB_pt : @SetLib.pt V (SetLib.ofSetLibB N V) = S.pt := rfl
theorem SetLib.ofSetLibB_one : @SetLib.one V (SetLib.ofSetLibB N V) = S.one := rfl
theorem SetLib.ofSetLibB_univ : @SetLib.univ V (SetLib.ofSetLibB N V) = S.univ := rfl
theorem SetLib.ofSetLibB_graph : @SetLib.graph V (SetLib.ofSetLibB N V) = S.graph := rfl
theorem SetLib.ofSetLibB_piSet : @SetLib.piSet V (SetLib.ofSetLibB N V) = S.piSet := rfl
theorem SetLib.ofSetLibB_app : @SetLib.app V (SetLib.ofSetLibB N V) = S.app := rfl

end SetLibFields

section UnivLibFields

variable (N : Nat) (V : Type u) [U : BoundedChain.UnivLibB N V]

/-- The `SetLib` under `UnivLib.ofUnivLibB` is `SetLib.ofSetLibB` of the given instance's
`SetLibB`. -/
theorem UnivLib.ofUnivLibB_toSetLib :
    (UnivLib.ofUnivLibB N V).toSetLib = SetLib.ofSetLibB N V (S := U.toSetLibB) := rfl

theorem UnivLib.ofUnivLibB_bound : @SetLib.bound V (UnivLib.ofUnivLibB N V).toSetLib = N := rfl
theorem UnivLib.ofUnivLibB_upair : @UnivLib.upair V (UnivLib.ofUnivLibB N V) = U.upair := rfl
theorem UnivLib.ofUnivLibB_sUnion : @UnivLib.sUnion V (UnivLib.ofUnivLibB N V) = U.sUnion := rfl
theorem UnivLib.ofUnivLibB_power : @UnivLib.power V (UnivLib.ofUnivLibB N V) = U.power := rfl
theorem UnivLib.ofUnivLibB_image : @UnivLib.image V (UnivLib.ofUnivLibB N V) = U.image := rfl
theorem UnivLib.ofUnivLibB_nat : @UnivLib.nat V (UnivLib.ofUnivLibB N V) = U.nat := rfl
theorem UnivLib.ofUnivLibB_omega : @UnivLib.omega V (UnivLib.ofUnivLibB N V) = U.omega := rfl

end UnivLibFields

section IndLibFields

variable (N : Nat) (V : Type u) [I : BoundedChain.IndLibB N V]

/-- The `UnivLib` under `IndLib.ofIndLibB` is `UnivLib.ofUnivLibB` of the given instance's
`UnivLibB`. -/
theorem IndLib.ofIndLibB_toUnivLib :
    (IndLib.ofIndLibB N V).toUnivLib = UnivLib.ofUnivLibB N V (U := I.toUnivLibB) := rfl

/-- The `SetLib` under `IndLib.ofIndLibB` is `SetLib.ofSetLibB` of the given instance's
`SetLibB`. -/
theorem IndLib.ofIndLibB_toSetLib :
    (IndLib.ofIndLibB N V).toSetLib = SetLib.ofSetLibB N V (S := I.toSetLibB) := rfl

theorem IndLib.ofIndLibB_bound : @SetLib.bound V (IndLib.ofIndLibB N V).toSetLib = N := rfl
theorem IndLib.ofIndLibB_tuple : @IndLib.tuple V (IndLib.ofIndLibB N V) = I.tuple := rfl
theorem IndLib.ofIndLibB_tag : @IndLib.tag V (IndLib.ofIndLibB N V) = I.tag := rfl

end IndLibFields

end BoundedFragment
