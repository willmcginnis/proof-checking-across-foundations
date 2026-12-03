/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-chain.

-/
import BoundedChain.Classes
import BoundedChain.IndB
import BoundedChain.Facts
import BoundedChain.ZF.Graph
import BoundedChain.ZF.Chain

/-!
# The bounded classes in Mathlib's `ZFSet`, every field proved

`zfUnivLibB N c hc : UnivLibB N ZFSet.{w}` for any universe chain `c` up to the bound `N`
(`IsChain N c`), with this data: membership is `ZFSet`'s `∈`, `univ` is the
chain `c`, the point is `pt3 = {{∅}}`, functions are graphs of Kuratowski pairs (`graphS`,
`piSetS`, `appS`), and the rest is `ZFSet`'s own (`sep`, pairs, union, power set, the range over
the members as image, the von Neumann numerals and ω as the set of them).

Then the instances with no hypothesis: `UnivLibB 3 ZFSet.{u+3}` from `chain3` and
`UnivLibB 4 ZFSet.{u+4}` from `chain4` (so `ZFSet.{3} : Type 4` and `ZFSet.{4} : Type 5` at
`u = 0`), and `IndLibB 3 ZFSet.{u+3}`, `IndLibB 4 ZFSet.{u+4}` from them by `indLibBOfUnivLibB`
(`BoundedChain/IndB.lean`).
-/

namespace Route3

open ZFSet

universe w

namespace IsChain

variable {N : ℕ} {c : ℕ → ZFSet.{w}}

/-- `SetLib.piSet_mem_univ` for a chain. -/
theorem piSetS_mem (hc : IsChain N c) {n : ℕ} {A : ZFSet.{w}} {B : ZFSet.{w} → ZFSet.{w}}
    (h0 : n ≠ 0) (hn : n ≤ N) (hA : A ∈ c n) (hB : ∀ x, x ∈ A → B x ∈ c n) :
    piSetS A B ∈ c n :=
  (hc.stageOf h0 hn).piSetS_mem hA hB

end IsChain

end Route3

namespace BoundedChain

open Route3

universe u w

/-- **The bounded classes in `ZFSet.{w}`**, for any universe chain `c` up to the bound `N`. Every
field is proved; the data is as above. -/
@[instance_reducible]
noncomputable def zfUnivLibB (N : ℕ) (c : ℕ → ZFSet.{w}) (hc : IsChain N c) :
    UnivLibB N ZFSet.{w} where
  Mem := fun x y => x ∈ y
  ext := fun h => ZFSet.ext h
  sep := fun A P => ZFSet.sep P A
  mem_sep := ZFSet.mem_sep
  pt := pt3
  one := {pt3}
  mem_one := ZFSet.mem_singleton
  univ := c
  mem_univ_zero := hc.mem_zero
  univ_mem_succ := hc.mem_succ
  univ_mono := fun hmn hn hx => hc.mono hmn hn hx
  graph := graphS
  piSet := piSetS
  app := appS
  app_pt := appS_pt3
  app_graph := fun ha => appS_graphS ha
  graph_ne_pt := graphS_ne_pt3
  graph_congr := fun h => graphS_congr h
  piSet_congr := fun h => piSetS_congr h
  graph_mem_piSet := fun h => graphS_mem_piSetS h
  app_mem_piSet := fun hf ha => appS_mem_piSetS hf ha
  graph_app_eq := fun hf => graphS_appS_eq hf
  graph_dom_unique := fun h => graphS_dom_unique h
  piSet_mem_univ := fun h0 hn hA hB => hc.piSetS_mem h0 hn hA hB
  sep_mem_univ := fun {_ _ P} hn hA => hc.sep_mem (P := P) hn hA
  pt_not_mem_univ_zero := hc.pt_not_mem_zero
  pt_subsingleton := fun hx hy => pt3_subsingleton hx hy
  graph_not_mem_pt := graphS_not_mem_pt3
  upair := fun a b => {a, b}
  mem_upair := ZFSet.mem_pair
  sUnion := ZFSet.sUnion
  mem_sUnion := ZFSet.mem_sUnion
  power := ZFSet.powerset
  mem_power := Route3.mem_powerset_iff
  image := fun f A => ZFSet.range (fun y : A => f y.1)
  mem_image := Route3.mem_imageS
  nat := vnat
  nat_inj := fun h => vnat_inj h
  omega := vomega
  mem_omega := Route3.mem_vomega_iff
  univ_trans := fun h0 hn hA hx => hc.trans h0 hn hA hx
  upair_mem_univ := fun h0 hn ha hb => (hc.stageOf h0 hn).pair ha hb
  sUnion_mem_univ := fun h0 hn hx => (hc.stageOf h0 hn).sUnion hx
  power_mem_univ := fun h0 hn hx => (hc.stageOf h0 hn).powerset hx
  image_mem_univ := fun {_ f _} h0 hn hA hf => (hc.stageOf h0 hn).image f hA hf
  omega_mem_univ := fun h0 hn => (hc.stageOf h0 hn).omega

/-- The instance's universe chain is the chain it was built from. -/
theorem zfUnivLibB_univ (N : ℕ) (c : ℕ → ZFSet.{w}) (hc : IsChain N c) :
    @SetLibB.univ N ZFSet.{w} (zfUnivLibB N c hc).toSetLibB = c := rfl

/-- The instance's membership is `ZFSet`'s. -/
theorem zfUnivLibB_mem (N : ℕ) (c : ℕ → ZFSet.{w}) (hc : IsChain N c) :
    @SetLibB.Mem N ZFSet.{w} (zfUnivLibB N c hc).toSetLibB = fun x y => x ∈ y := rfl

/-- **`UnivLibB 3` in `ZFSet.{u+3}`, with no hypothesis**: the chain `chain3`. -/
noncomputable instance instUnivLibB3 : UnivLibB 3 ZFSet.{u+3} :=
  zfUnivLibB 3 chain3.{u} isChain_chain3

/-- **`UnivLibB 4` in `ZFSet.{u+4}`, with no hypothesis**: the chain `chain4`. -/
noncomputable instance instUnivLibB4 : UnivLibB 4 ZFSet.{u+4} :=
  zfUnivLibB 4 chain4.{u} isChain_chain4

noncomputable example : UnivLibB 3 ZFSet.{3} := inferInstance
noncomputable example : UnivLibB 4 ZFSet.{4} := inferInstance

/-- The instance at 3 uses the chain `chain3` (not an arbitrary one). -/
theorem instUnivLibB3_univ : @SetLibB.univ 3 ZFSet.{u+3} instUnivLibB3.toSetLibB = chain3.{u} :=
  rfl

/-- The instance at 4 uses the chain `chain4`. -/
theorem instUnivLibB4_univ : @SetLibB.univ 4 ZFSet.{u+4} instUnivLibB4.toSetLibB = chain4.{u} :=
  rfl

/-- **`IndLibB 3` in `ZFSet.{u+3}`, with no hypothesis**: tuples and tags by `indLibBOfUnivLibB`
over `instUnivLibB3`. -/
noncomputable instance instIndLibB3 : IndLibB 3 ZFSet.{u+3} := indLibBOfUnivLibB 3 _

/-- **`IndLibB 4` in `ZFSet.{u+4}`, with no hypothesis**: over `instUnivLibB4`. -/
noncomputable instance instIndLibB4 : IndLibB 4 ZFSet.{u+4} := indLibBOfUnivLibB 4 _

noncomputable example : IndLibB 3 ZFSet.{3} := inferInstance
noncomputable example : IndLibB 4 ZFSet.{4} := inferInstance

-- Weakening: every N ≤ 4 has a structure in ZFSet.{4}, weakened from the instance
-- at 4 (`UnivLibB.ofLe`, `IndLibB.ofLe`, `BoundedChain/Facts.lean`; definitions, not instances).
noncomputable example : ∀ N : ℕ, N ≤ 4 → UnivLibB N ZFSet.{4} :=
  fun N h => UnivLibB.ofLe N h (U := instUnivLibB4.{0})
noncomputable example : ∀ N : ℕ, N ≤ 4 → IndLibB N ZFSet.{4} :=
  fun N h => IndLibB.ofLe N h (I := instIndLibB4.{0})
noncomputable example : UnivLibB 2 ZFSet.{4} := UnivLibB.ofLe 2 (by decide) (U := instUnivLibB4.{0})
noncomputable example : IndLibB 0 ZFSet.{4} := IndLibB.ofLe 0 (by decide) (I := instIndLibB4.{0})

/-- The `IndLibB` instance at 3 is over the `UnivLibB` instance at 3. -/
theorem instIndLibB3_toUnivLibB : instIndLibB3.{u}.toUnivLibB = instUnivLibB3.{u} := rfl

/-- The `IndLibB` instance at 4 is over the `UnivLibB` instance at 4. -/
theorem instIndLibB4_toUnivLibB : instIndLibB4.{u}.toUnivLibB = instUnivLibB4.{u} := rfl

end BoundedChain
