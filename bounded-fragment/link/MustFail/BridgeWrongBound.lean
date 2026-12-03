/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
MUST FAIL (elaborated alone by this project's unpublished link harness, never built): the bridge's
`SetLib.ofSetLibB` with `bound := N + 1` in place of `N`. bounded-chain's `univ_mem_succ` at `N`
(`n < N → …`) is not our law at `N + 1` (`n < N + 1 → …`), so the field does not elaborate. Its twin
that compiles is `BoundedFragment.SetLib.ofSetLibB` in BoundedFragmentLink/Bridge.lean.
-/
import BoundedChain.Classes
import BoundedFragment.IndLib

namespace BoundedFragmentLinkMustFail

universe u

@[instance_reducible]
def wrongBound (N : Nat) (V : Type u) [S : BoundedChain.SetLibB N V] : BoundedFragment.SetLib V where
  bound := N + 1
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

end BoundedFragmentLinkMustFail
