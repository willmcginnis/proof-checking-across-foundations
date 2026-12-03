/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-chain.

-/
import BoundedChain.ZF.Chain3

/-!
# Function spaces and graphs stay in a stage

Part of bounded-chain: the bounded classes' instance in `ZFSet`
(`BoundedChain/ZF/Instance.lean`, through `BoundedChain/ZF/Graph.lean`) rests on these laws.
Written first as a scratch experiment.
`SetLib`'s one chain law about function spaces,
`piSet_mem_univ` (`n ≠ 0 → A ∈ univ n → (∀ x ∈ A, B x ∈ univ n) → piSet A B ∈ univ n`), for one
concrete representation: a function is the set of its Kuratowski pairs, and `piSetS A B` is the
set of the functional relations from `A` with values in `B`, cut out of the power set of
`A × ⋃ B[A]`. The exact choice of `piSetS` does not matter for closure: any separation of that
power set is in the stage. Also `graphS F A`, the graph of `F` on `A`.

Moved here from a scratch directory when
`bounded-chain/BoundedChain/ZF/` was added: declarations and the namespace
`Route3` unchanged; the import renamed; the trailing axioms-printing commands removed
(the build script prints axioms instead).
-/

namespace Route3

open ZFSet

universe u w

theorem IsStage.kpair_mem {S : ZFSet.{w}} (h : IsStage S) {a b : ZFSet.{w}} (ha : a ∈ S)
    (hb : b ∈ S) : ZFSet.pair a b ∈ S :=
  show ({{a}, {a, b}} : ZFSet.{w}) ∈ S from h.pair (h.sing_mem ha) (h.pair ha hb)

/-- The Kuratowski product, as a union of images. -/
noncomputable def kprod (A C : ZFSet.{w}) : ZFSet.{w} :=
  ZFSet.sUnion (ZFSet.range (fun a : A => ZFSet.range (fun c : C => ZFSet.pair a.1 c.1)))

theorem IsStage.kprod_mem {S : ZFSet.{w}} (h : IsStage S) {A C : ZFSet.{w}} (hA : A ∈ S)
    (hC : C ∈ S) : kprod A C ∈ S :=
  h.sUnion (h.image (fun x => ZFSet.range (fun c : C => ZFSet.pair x c.1)) hA fun x hx =>
    h.image (fun c => ZFSet.pair x c) hC fun _ hc => h.kpair_mem (h.trans hA hx) (h.trans hC hc))

/-- The functional relations from `A` with values in `B`. -/
noncomputable def piSetS (A : ZFSet.{w}) (B : ZFSet.{w} → ZFSet.{w}) : ZFSet.{w} :=
  ZFSet.sep (fun f => (∀ p ∈ f, ∃ x ∈ A, ∃ y ∈ B x, p = ZFSet.pair x y) ∧
      ∀ x ∈ A, ∃ y ∈ B x, ZFSet.pair x y ∈ f ∧ ∀ y', ZFSet.pair x y' ∈ f → y' = y)
    (ZFSet.powerset (kprod A (ZFSet.sUnion (ZFSet.range (fun a : A => B a.1)))))

/-- `piSet_mem_univ` for a stage. -/
theorem IsStage.piSetS_mem {S : ZFSet.{w}} (h : IsStage S) {A : ZFSet.{w}}
    {B : ZFSet.{w} → ZFSet.{w}} (hA : A ∈ S) (hB : ∀ x ∈ A, B x ∈ S) : piSetS A B ∈ S :=
  h.sep_mem _ (h.powerset (h.kprod_mem hA (h.sUnion (h.image B hA hB))))

/-- The graph of `F` on `A`. -/
noncomputable def graphS (F : ZFSet.{w} → ZFSet.{w}) (A : ZFSet.{w}) : ZFSet.{w} :=
  ZFSet.range (fun a : A => ZFSet.pair a.1 (F a.1))

theorem IsStage.graphS_mem {S : ZFSet.{w}} (h : IsStage S) {F : ZFSet.{w} → ZFSet.{w}}
    {A : ZFSet.{w}} (hA : A ∈ S) (hF : ∀ x ∈ A, F x ∈ S) : graphS F A ∈ S :=
  h.image (fun x => ZFSet.pair x (F x)) hA fun x hx => h.kpair_mem (h.trans hA hx) (hF x hx)

/-- For the bounded chain of the first subject: `piSet_mem_univ` at `1 ≤ n ≤ 3`. -/
theorem chain3_piSetS_mem {n : ℕ} (h1 : 1 ≤ n) (h3 : n ≤ 3) {A : ZFSet.{u+3}}
    {B : ZFSet.{u+3} → ZFSet.{u+3}} (hA : A ∈ chain3.{u} n) (hB : ∀ x ∈ A, B x ∈ chain3.{u} n) :
    piSetS A B ∈ chain3.{u} n :=
  (chain3_stage n h1 h3).piSetS_mem hA hB

end Route3
