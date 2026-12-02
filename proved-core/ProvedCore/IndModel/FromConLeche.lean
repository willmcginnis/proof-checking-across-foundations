/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.4.0.
-/
import Fragment.Univ
import ConLeche.SetTheory.Basic

/-!
# The universes from con-leche's set theory

`univLibOfSetTheory V` builds the fragment's `UnivLib V` (`whitepaper/Fragment/Lib.lean`,
`Univ.lean` at con-leche 4d39834) from con-leche's main axiomatic class
`ConLeche.SetTheory V` (`ConLeche/SetTheory/Core.lean`: extensionality, pairing, union, power
set, regularity, Lean-level replacement and an ω-chain of Grothendieck universes in Tarski's
form). Every one of its 46 fields is read off con-leche's derived surface
(`ConLeche/SetTheory/Derive/*`, Apache-2.0), imported unchanged. The only glue proved here is
short: `tg_zero_mem_iff` (for `mem_univ_zero`) composes two of con-leche's iffs (`tg_zero`
with `mem_univZero`, then `mem_unitSet_iff`); `sep_mem_tg` (for `sep_mem_univ`) is a case split
on the level, level 0 by that iff; `omega_mem_tg` (for `omega_mem_univ`) turns `n ≠ 0` into a
successor; and `pt_not_mem_univ_zero` rewrites by `tg_zero` before con-leche's lemma. Beyond
those, some fields are one-line wrappers that adapt the arguments: `univ_mono` around
`tg_mono`, and the closure fields (`piSet_mem_univ`, `univ_trans`, `upair_mem_univ`,
`sUnion_mem_univ`, `power_mem_univ`, `image_mem_univ`) around a projection of
`tg_isTGUniverse` (the pairing wrapper also passes `ha` as the extra membership witness that
projection takes).

The fragment's universes are con-leche's Grothendieck tower `tg`
(`Derive/Tg.lean`: `tg 0 = univZero`, the truth values; `tg (n+1) = univChain (n+2)`), **not**
con-leche's `univ`, which is the universe of types `tyU` (`Derive/Univ.lean`) and is not
transitive. Membership is con-leche's `Mem`, so the instance is about the same `V` and the same
membership as the hypothesis.

Both namespaces define `empty`, `sing`, `sep`, `Mem` and a `∈ˢ` notation: this file opens
neither `Fragment.SetLib` nor `Fragment.UnivLib`, and writes every con-leche name in full.
-/

namespace ProvedCore.IndModel

universe u

section

variable {V : Type u} [ConLeche.SetTheory V]

/-- At level 0 the tower is the truth values: the sets whose members are all the point. -/
theorem tg_zero_mem_iff {T : V} :
    ConLeche.SetTheory.Mem T (ConLeche.SetTheory.tg 0) ↔
      ∀ z, ConLeche.SetTheory.Mem z T → z = ConLeche.SetTheory.pt := by
  rw [ConLeche.SetTheory.tg_zero, ConLeche.SetTheory.mem_univZero]
  exact ⟨fun h z hz => ConLeche.SetTheory.mem_unitSet_iff.mp (h z hz),
    fun h z hz => ConLeche.SetTheory.mem_unitSet_iff.mpr (h z hz)⟩

/-- Every level of the tower is closed under separation: at a positive level by Tarski's
clauses, at level 0 because a subset of a truth value is one. -/
theorem sep_mem_tg {n : Nat} {A : V} {P : V → Prop}
    (hA : ConLeche.SetTheory.Mem A (ConLeche.SetTheory.tg n)) :
    ConLeche.SetTheory.Mem (ConLeche.SetTheory.sep A P) (ConLeche.SetTheory.tg n) := by
  cases n with
  | zero =>
    rw [tg_zero_mem_iff] at hA ⊢
    exact fun z hz => hA z (ConLeche.SetTheory.mem_sep.mp hz).1
  | succ n => exact (ConLeche.SetTheory.tg_isTGUniverse (Nat.succ_ne_zero n)).sep_mem hA

theorem omega_mem_tg {n : Nat} (hn : n ≠ 0) :
    ConLeche.SetTheory.Mem (ConLeche.SetTheory.omega : V) (ConLeche.SetTheory.tg n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact ConLeche.SetTheory.omega_mem_tg_succ m

end

/-- **The fragment's `UnivLib V` from con-leche's `SetTheory V`.** Membership is con-leche's
`Mem`; the universes are con-leche's Grothendieck tower `tg` (not its universe of types
`univ`); every law is a con-leche theorem about them. -/
@[instance_reducible] noncomputable def univLibOfSetTheory (V : Type u) [ConLeche.SetTheory V] : Fragment.UnivLib V where
  -- `SetLib` (28 fields)
  Mem := ConLeche.SetTheory.Mem
  ext := ConLeche.SetTheory.ext
  sep := ConLeche.SetTheory.sep
  mem_sep := ConLeche.SetTheory.mem_sep
  pt := ConLeche.SetTheory.pt
  one := ConLeche.SetTheory.unitSet
  mem_one := ConLeche.SetTheory.mem_unitSet_iff
  univ := ConLeche.SetTheory.tg
  mem_univ_zero := tg_zero_mem_iff
  univ_mem_succ := ConLeche.SetTheory.tg_mem_tg
  univ_mono := fun h hx => ConLeche.SetTheory.tg_mono h _ hx
  graph := ConLeche.SetTheory.graph
  piSet := ConLeche.SetTheory.piSet
  app := ConLeche.SetTheory.app
  app_pt := ConLeche.SetTheory.app_pt
  app_graph := ConLeche.SetTheory.app_graph
  graph_ne_pt := ConLeche.SetTheory.graph_ne_pt
  graph_congr := ConLeche.SetTheory.graph_congr
  piSet_congr := ConLeche.SetTheory.piSet_congr
  graph_mem_piSet := ConLeche.SetTheory.graph_mem_piSet
  app_mem_piSet := ConLeche.SetTheory.app_mem_of_mem_piSet
  graph_app_eq := ConLeche.SetTheory.eq_graph_app_of_mem_piSet
  graph_dom_unique := ConLeche.SetTheory.graph_dom_unique
  piSet_mem_univ := fun hn hA hB => (ConLeche.SetTheory.tg_isTGUniverse hn).piSet_mem hA hB
  sep_mem_univ := sep_mem_tg
  pt_not_mem_univ_zero := by
    rw [ConLeche.SetTheory.tg_zero]
    exact ConLeche.SetTheory.pt_not_mem_univZero
  pt_subsingleton := ConLeche.SetTheory.eq_of_mem_pt
  graph_not_mem_pt := ConLeche.SetTheory.graph_not_mem_pt
  -- `UnivLib` (18 fields)
  upair := ConLeche.SetTheory.upair
  mem_upair := ConLeche.SetTheory.mem_upair
  sUnion := ConLeche.SetTheory.sUnion
  mem_sUnion := ConLeche.SetTheory.mem_sUnion
  power := ConLeche.SetTheory.power
  mem_power := ConLeche.SetTheory.mem_power
  image := ConLeche.SetTheory.image
  mem_image := ConLeche.SetTheory.mem_image
  nat := ConLeche.SetTheory.vnat
  nat_inj := ConLeche.SetTheory.vnat_inj
  omega := ConLeche.SetTheory.omega
  mem_omega := ConLeche.SetTheory.mem_omega_iff
  univ_trans := fun hn hA hx => (ConLeche.SetTheory.tg_isTGUniverse hn).transitive hA hx
  upair_mem_univ := fun hn ha hb => (ConLeche.SetTheory.tg_isTGUniverse hn).upair_mem ha ha hb
  sUnion_mem_univ := fun hn hx => (ConLeche.SetTheory.tg_isTGUniverse hn).sUnion_mem hx
  power_mem_univ := fun hn hx => (ConLeche.SetTheory.tg_isTGUniverse hn).power_mem hx
  image_mem_univ := fun hn hA hf => (ConLeche.SetTheory.tg_isTGUniverse hn).image_mem hA hf
  omega_mem_univ := omega_mem_tg

end ProvedCore.IndModel
