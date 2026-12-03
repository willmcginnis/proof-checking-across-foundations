/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
The bridge's shape test: BoundedFragmentLink/Bridge.lean.
-/
import Lean
import BoundedFragmentLink.Bridge

/-!
# The bridge's shape test

1. The field lists: bounded-chain's `IndLibB` (flattened, parents' fields first) has 54 fields;
   ours (`BoundedFragment.IndLib`) has 55, `bound` first, then the same 54 names in the same order.
2. Field by field, at `IndLib.ofIndLibB N V` over a local `[IndLibB N V]`: each data field of ours is
   definitionally the given instance's, and each law of ours has a type definitionally equal to the
   corresponding bounded-chain law's (so, at `bound := N`, ours *is* bounded-chain's law at `N`); and
   `bound` is `N`.
3. Control: the same comparison on a deliberately mismatched pairing (five pairs of fields swapped,
   laws and data both) must report every swapped pair as a mismatch. If the comparison could not tell
   fields apart, this control fails the build.
4. The twelve bounded laws, written out: each `rfl` below elaborates only if the two sides have
   definitionally equal types (an `Eq` between proofs is well typed only then).

Any failure is an error, so `lake build` of this module fails.
-/

open Lean Meta Elab Command

namespace BoundedFragmentLinkTests.BridgeShape

/-- Compare ours (at the bridge) and theirs field by field over the given pairs (our field, their
field); returns the pairs that do not match. Data fields are compared as terms, laws by their types,
both up to definitional equality. -/
def mismatches (pairs : List (Name × Name)) : MetaM (List (Name × Name)) := do
  withLocalDeclD `N (mkConst ``Nat) fun N => do
  withLocalDeclD `V (mkSort Level.one) fun V => do
  let instTy ← mkAppM ``BoundedChain.IndLibB #[N, V]
  withLocalDecl `I .instImplicit instTy fun I => do
  let ours ← mkAppOptM ``BoundedFragment.IndLib.ofIndLibB #[N, V, I]
  let mut bad : List (Name × Name) := []
  for (fo, ft) in pairs do
    let po ← mkProjection ours fo
    let pt ← mkProjection I ft
    let tyo ← inferType po
    let tyt ← inferType pt
    let law ← isProp tyo
    let ok ← withNewMCtxDepth do
      if law then isDefEq tyo tyt else
        if ← isDefEq tyo tyt then isDefEq po pt else pure false
    unless ok do bad := bad ++ [(fo, ft)]
  return bad

/-- `bound` of ours at the bridge is `N`. -/
def boundIsN : MetaM Bool := do
  withLocalDeclD `N (mkConst ``Nat) fun N => do
  withLocalDeclD `V (mkSort Level.one) fun V => do
  let instTy ← mkAppM ``BoundedChain.IndLibB #[N, V]
  withLocalDecl `I .instImplicit instTy fun I => do
  let ours ← mkAppOptM ``BoundedFragment.IndLib.ofIndLibB #[N, V, I]
  let b ← mkProjection ours `bound
  withNewMCtxDepth (isDefEq b N)

run_meta do
  let env ← getEnv
  let theirs := getStructureFieldsFlattened env ``BoundedChain.IndLibB (includeSubobjectFields := false)
  let ours := getStructureFieldsFlattened env ``BoundedFragment.IndLib (includeSubobjectFields := false)
  logInfo m!"SHAPE theirs={theirs.size} ours={ours.size}"
  unless theirs.size == 54 do throwError "SHAPE FAIL bounded-chain's IndLibB has {theirs.size} fields, want 54"
  unless ours.size == 55 do throwError "SHAPE FAIL our IndLib has {ours.size} fields, want 55"
  unless ours[0]! == `bound do throwError "SHAPE FAIL our first field is {ours[0]!}, want bound"
  let oursRest := ours.extract 1 ours.size
  unless oursRest == theirs do
    throwError "SHAPE FAIL field names differ: ours (without bound) {oursRest} vs theirs {theirs}"
  logInfo m!"SHAPE names match name for name in order (54)"
  -- 2. field by field
  let pairs := theirs.toList.map fun f => (f, f)
  let bad ← mismatches pairs
  unless bad.isEmpty do throwError "SHAPE FAIL fields not matching at the bridge: {bad}"
  logInfo m!"SHAPE all {pairs.length} fields agree at IndLib.ofIndLibB N V (data by value, laws by type)"
  unless ← boundIsN do throwError "SHAPE FAIL bound is not N at the bridge"
  logInfo m!"SHAPE bound = N at the bridge"
  -- 3. control: a deliberately mismatched pairing
  let swapped : List (Name × Name) :=
    [(`Mem, `sep), (`univ_mem_succ, `univ_mono), (`upair_mem_univ, `sUnion_mem_univ),
     (`tuple, `tag), (`tag_mem_univ, `tuple_mem_univ)]
  let ctl := swapped ++ swapped.map fun (a, b) => (b, a)
  let badCtl ← mismatches ctl
  unless badCtl.length == ctl.length do
    throwError "SHAPE FAIL control: only {badCtl.length} of {ctl.length} swapped pairs reported: {badCtl}"
  logInfo m!"SHAPE control: all {ctl.length} swapped pairs reported as mismatches"

/-! ## 4. The twelve bounded laws, at the bridge, against bounded-chain's -/

section Laws

variable (N : Nat) (V : Type) [I : BoundedChain.IndLibB N V]

open BoundedFragment

example : @SetLib.univ_mem_succ V (IndLib.ofIndLibB N V).toSetLib = @BoundedChain.SetLibB.univ_mem_succ N V _ := rfl
example : @SetLib.univ_mono V (IndLib.ofIndLibB N V).toSetLib = @BoundedChain.SetLibB.univ_mono N V _ := rfl
example : @SetLib.piSet_mem_univ V (IndLib.ofIndLibB N V).toSetLib = @BoundedChain.SetLibB.piSet_mem_univ N V _ := rfl
example : @SetLib.sep_mem_univ V (IndLib.ofIndLibB N V).toSetLib = @BoundedChain.SetLibB.sep_mem_univ N V _ := rfl
example : @UnivLib.univ_trans V (IndLib.ofIndLibB N V).toUnivLib = @BoundedChain.UnivLibB.univ_trans N V _ := rfl
example : @UnivLib.upair_mem_univ V (IndLib.ofIndLibB N V).toUnivLib = @BoundedChain.UnivLibB.upair_mem_univ N V _ := rfl
example : @UnivLib.sUnion_mem_univ V (IndLib.ofIndLibB N V).toUnivLib = @BoundedChain.UnivLibB.sUnion_mem_univ N V _ := rfl
example : @UnivLib.power_mem_univ V (IndLib.ofIndLibB N V).toUnivLib = @BoundedChain.UnivLibB.power_mem_univ N V _ := rfl
example : @UnivLib.image_mem_univ V (IndLib.ofIndLibB N V).toUnivLib = @BoundedChain.UnivLibB.image_mem_univ N V _ := rfl
example : @UnivLib.omega_mem_univ V (IndLib.ofIndLibB N V).toUnivLib = @BoundedChain.UnivLibB.omega_mem_univ N V _ := rfl
example : @IndLib.tuple_mem_univ V (IndLib.ofIndLibB N V) = @BoundedChain.IndLibB.tuple_mem_univ N V _ := rfl
example : @IndLib.tag_mem_univ V (IndLib.ofIndLibB N V) = @BoundedChain.IndLibB.tag_mem_univ N V _ := rfl

/-- The first chain law, unfolded: ours at the bridge says exactly bounded-chain's at `N`. -/
example : (∀ n : Nat, n < @SetLib.bound V (IndLib.ofIndLibB N V).toSetLib →
      @SetLib.Mem V (IndLib.ofIndLibB N V).toSetLib
        (@SetLib.univ V (IndLib.ofIndLibB N V).toSetLib n)
        (@SetLib.univ V (IndLib.ofIndLibB N V).toSetLib (n + 1))) ↔
    (∀ n : Nat, n < N → I.Mem (I.univ n) (I.univ (n + 1))) := Iff.rfl

end Laws

end BoundedFragmentLinkTests.BridgeShape
