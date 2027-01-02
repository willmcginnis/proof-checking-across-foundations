/-
SPDX-License-Identifier: Apache-2.0
Part of finite-tower 0.4.0. The laws proved here are con-leche's (`SetLib` and `IndLib`, whitepaper/Fragment at 4d39834, Apache License 2.0), changed as
`Laws.lean` says.
-/
import FiniteTower.Laws
import FiniteTower.Tower.FunctionLaws
import FiniteTower.Tower.TupleLaws

/-!
# The tower over the naturals has every law

For every `N` that is not 0, `V N = T (N + 1)`, the tower of `N + 1` levels of sets over the natural numbers, has all laws of
`TowerIndLib`, with `top = N`. `V N` is a type in Lean's lowest universe.
-/

namespace FiniteTower

/-- **The tower has the laws.** -/
def towerIndLib (N : Nat) (hN : N ≠ 0) : TowerIndLib (Tower.V N) where
  top := N
  top_ne_zero := hN
  Mem := Tower.Mem
  ext := Tower.ext
  sep := Tower.sep
  mem_sep := Tower.mem_sep
  pt := Tower.pt
  one := Tower.one
  mem_one := Tower.mem_one
  univ := Tower.univ
  mem_univ_zero := Tower.mem_univ_zero
  univ_mem_succ := Tower.univ_mem_succ
  univ_mono := Tower.univ_mono
  univ_trans := Tower.univ_trans
  mem_univ_of_sub := Tower.mem_univ_of_sub
  graph := Tower.graph
  piSet := Tower.piSet
  app := Tower.app
  app_pt := Tower.app_pt
  app_graph := Tower.app_graph
  graph_ne_pt := Tower.graph_ne_pt
  graph_congr := Tower.graph_congr
  piSet_congr := Tower.piSet_congr
  graph_mem_piSet := Tower.graph_mem_piSet
  app_mem_piSet := Tower.app_mem_piSet
  graph_app_eq := Tower.graph_app_eq
  graph_dom_unique := Tower.graph_dom_unique
  piSet_mem_univ := Tower.piSet_mem_univ
  pt_not_mem_univ_zero := Tower.pt_not_mem_univ_zero
  pt_subsingleton := Tower.pt_subsingleton
  graph_not_mem_pt := Tower.graph_not_mem_pt
  tuple := Tower.tuple
  tuple_inj := Tower.tuple_inj
  tag := Tower.tag
  tag_inj := Tower.tag_inj
  tag_ne_pt := Tower.tag_ne_pt
  tag_not_mem_pt := Tower.tag_not_mem_pt
  carrier := Tower.carrier

end FiniteTower
