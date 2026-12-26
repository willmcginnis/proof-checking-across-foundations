/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link. Written by a program of this project (not published): do not edit.
-/
import KernelAcceptancePropositions.R16_0_0.Good
import KernelAcceptancePropositionsTests.Altering
import KernelAcceptanceLinkTests.Altered
import KernelAcceptanceLinkTests.Closure

/-!
# What `propositions_good` says and rests on, and what an altered file gets

The statements written out again; the axioms; everything the theorems use (`Closure.lean`: no `ProvedCore.run`, so no program's answer), which refuses no constant for being `opaque`, and says which are, for the four theorems together; the modules, every one, in which nothing is (`checkModule`). Then: the theorem is no proof about the list
with ✱54·43 altered; and of the list in which ✱54·43 states `0 = 1` `Good` is false. What the producer and the kernel say of an altered record is in `Records.lean`.
-/

set_option Elab.async false

namespace KernelAcceptancePropositionsTests.R16_0_0

open BoundedFragmentLink ProvedCore KernelAcceptancePropositionsTests KernelAcceptancePropositions KernelAcceptancePropositions.R16_0_0 KernelAcceptanceLink Fragment Checker.Translate

universe w

example : ∀ (V : Type w) [BoundedChain.IndLibB 4 V], GoodWith [] 4 V (File.decls.map Rec.decl) := propositions_good
example : GoodWith [] 4 ZFSet.{4} (File.decls.map Rec.decl) := propositions_good_zf
example : Good 4 ZFSet.{4} File.decls := propositions_good_decls
example : propositionNames.length = 3091 ∧ propositionNames.Nodup ∧ ∀ n ∈ propositionNames, n ∈ fileTheorems File.decls := propositions_are_theorems
-- a list with a name twice is not taken
example : parted 61 (["PM.t2_01", "PM.q54_43", "PM.t2_01"].map fun s => KernelAcceptance.key 131 2305843009213693951 s.toList) = false := by decide +kernel
example : "PM.q54_43" ∈ propositionNames ∧ "PM.t2_01" ∈ propositionNames := by decide +kernel

#print axioms KernelAcceptancePropositions.R16_0_0.propositions_good
#print axioms KernelAcceptancePropositions.R16_0_0.propositions_good_zf
#print axioms KernelAcceptancePropositions.R16_0_0.propositions_good_decls
#print axioms KernelAcceptancePropositions.R16_0_0.propositions_are_theorems

open Lean KernelAcceptanceLinkTests in
run_cmd Elab.Command.liftCoreM do
  for n in [``propositions_good, ``propositions_good_zf, ``propositions_good_decls, ``propositions_are_theorems] do checkClosure n
  checkClosureControl
  -- the walk lets a constant pass that is opaque; these there are, with the module that declares each
  let env ← getEnv
  let ops := (closure env [``propositions_good, ``propositions_good_zf, ``propositions_good_decls, ``propositions_are_theorems]).toList.filter fun c => env.checked.get.find? c matches some (.opaqueInfo _)
  IO.println s!"CLOSURE those there that are opaque: {ops.map fun c => (c, (env.getModuleFor? c).getD .anonymous)}"
  let mut parts : Nat := 0
  for i in (← getEnv).header.moduleNames do
    if (`KernelAcceptancePropositions.R16_0_0).isPrefixOf i && i.components.length == 3 then
      let last := i.components.getLast!.toString
      if last.startsWith "Part" || last ∈ ["Read", "Store", "Accepted"] then checkModule i 40; parts := parts + 1
      else if last.startsWith "Levels" || last == "Pairs" then checkModule i 2; parts := parts + 1
  checkModule `KernelAcceptancePropositions.R16_0_0.Good 5; checkModule `KernelAcceptancePropositions.R16_0_0.Names 0; checkModule `KernelAcceptancePropositions.Distinct 5; parts := parts + 3
  -- Read, Store, the parts, Accepted, Pairs, the level parts, Levels; Good, Names, Distinct
  unless parts == 98 do throwError "MODULES FAIL: {parts}, 98 wanted"
  IO.println s!"MODULES ok: {parts}"

/-! ## An altered file -/

run_cmd Lean.Elab.Command.liftCoreM (alter5443 `KernelAcceptancePropositions.R16_0_0)

open Lean KernelAcceptanceLinkTests in
run_cmd Elab.Command.liftCoreM do
  let (_, r) ← recordOf ``File.decls "PM.q54_43"
  for d in [`badStatement, `badProof] do offerRefused ``propositions_good_zf ``File.decls r d
  offerRefusedControl ``propositions_good_zf ``File.decls r

/-- The file's own `Nat`, as the fragment's block. -/
def ownNat : IndSpec := ⟨⟨"Nat", [], [], [], .succ .zero,
  [⟨"Nat.zero", [], []⟩, ⟨"Nat.succ", [.reflexive [] []], []⟩], "Nat.rec", true, "u"⟩, none⟩
/-- The file's own `Eq`. -/
def ownEq : IndSpec := ⟨⟨"Eq", ["u_1"], [.bvar 0, .sort (.param "u_1")], [.bvar 1], .zero,
  [⟨"Eq.refl", [], [.bvar 0]⟩], "Eq.rec", true, "u"⟩, none⟩
/-- `0 = 1`, in the file's own words. -/
def zeroEqOne : Expr :=
  .app (.app (.app (.const "Eq" [.succ .zero]) (.const "Nat" [])) (.const "Nat.zero" [])) (.app (.const "Nat.succ" []) (.const "Nat.zero" []))

/-- The file with one false statement: ✱54·43 now states `0 = 1`. -/
noncomputable def withFalse : List FDecl := File.decls.map fun d => match d with
  | .thm c v => if c.name = "PM.q54_43" then .thm { c with type := zeroEqOne } v else .thm c v
  | d => d

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- **Of the file with a false statement `Good` is false**, at every bound and in every `V`: so it is no statement that holds of any list. -/
theorem withFalse_not_good (N : Nat) (V : Type*) [BoundedChain.IndLibB N V] : ¬ Good N V withFalse := fun g => by
  have hb : Decl.ind ownNat ∈ fileDecls withFalse ∧ Decl.ind ownEq ∈ fileDecls withFalse := by decide +kernel
  have ha : (withFalse.any fun d => match d with
      | .thm c _ => decide (c.type = zeroEqOne)
      | _ => false) = true := by decide +kernel
  obtain ⟨d, hd, h⟩ := List.any_eq_true.1 ha
  cases d with
  | thm c v =>
    refine g.no_false c v (.inl hd) ?_
    rw [of_decide_eq_true h]
    exact .equality (S := ownEq) hb.2 ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩
      (numeral_apart (zero := "Nat.zero") (succ := "Nat.succ") (m := 0) (n := 1) hb.1
        ⟨rfl, fun φ => by simp [ownNat, Level.eval], _, rfl⟩ (by decide))
  | defn c v => simp at h
  | induct types ctors recs => simp at h

#print axioms withFalse_not_good

end KernelAcceptancePropositionsTests.R16_0_0
