/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptanceLink.Star9FullGood
import KernelAcceptanceLinkTests.CompareGood
import BoundedFragmentLink.Star9.Decls

/-!
# What `star9Full_good` says and rests on

Its statement compared with `Good 3 ZFSet.{3} Star9Full.decls` (`CompareGood.lean`), its printed axioms, and
everything it uses (`Closure.lean`): the three standard axioms, and no `ProvedCore.run`, so no program's answer. The names wanted are in
`axioms-required-names.txt`. Then two controls: `Good` fails of this subject with one statement altered, and `0 = 0` has a
proof within the bound.
-/

#print axioms KernelAcceptanceLink.star9Full_good
#print axioms KernelAcceptanceLink.star9Full_no_proof_of_zero_eq_one

open Lean KernelAcceptanceLinkTests in
run_cmd Elab.Command.liftCoreM do
  checkGood ``KernelAcceptanceLink.star9Full_good ``BoundedFragmentLink.Star9Full.decls ``BoundedFragmentLink.Star9.decls
  for n in [``KernelAcceptanceLink.star9Full_good, ``KernelAcceptanceLink.star9Full_no_proof_of_zero_eq_one] do
    checkClosure n
  checkClosureControl

/-! ## Controls: an altered file, and a true equation -/

namespace KernelAcceptanceLinkTests.GoodStar9Full

open BoundedFragmentLink ProvedCore KernelAcceptanceLink

/-- The subject with one theorem's statement altered: `PM.t2_07` now states `0 = 1`, its proof as it was. -/
def altered : List Checker.Translate.FDecl := Star9Full.decls.map fun d => match d with
  | .thm c v => if c.name = "PM.t2_07" then .thm { c with type := star9FullZeroEqOne } v else .thm c v
  | d => d

/-- Exactly one theorem's statement is another than in the subject, by kernel evaluation. -/
theorem altered_one : ((altered.zip Star9Full.decls).filter fun p => match p with
    | (.thm c _, .thm c' _) => decide (c.type ≠ c'.type)
    | _ => false).length = 1 ∧ altered.length = Star9Full.decls.length := by
  decide +kernel

/-- **`Good` fails of the altered subject**, at every bound and in every `V`: so it is no statement that holds of any list. -/
theorem altered_not_good (N : Nat) (V : Type*) [BoundedChain.IndLibB N V] : ¬ Good N V altered := fun g => by
  have hb : Fragment.Decl.ind star9FullNat ∈ fileDecls altered ∧ Fragment.Decl.ind star9FullEq ∈ fileDecls altered := by
    decide +kernel
  have ha : (altered.any fun d => match d with
      | .thm c _ => decide (c.type = star9FullZeroEqOne)
      | _ => false) = true := by decide +kernel
  obtain ⟨d, hd, h⟩ := List.any_eq_true.1 ha
  cases d with
  | thm c v =>
    refine g.no_false c v (.inl hd) ?_
    rw [of_decide_eq_true h]
    exact .equality (S := star9FullEq) hb.2 ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩
      (numeral_apart (zero := "Nat.zero") (succ := "Nat.succ") (m := 0) (n := 1) hb.1
        ⟨rfl, fun φ => by simp [star9FullNat, Fragment.Level.eval], _, rfl⟩ (by decide))
  | defn c v => simp at h
  | induct types ctors recs => simp at h

-- stated for every level oracle on purpose, as in BoundedFragmentLink/NoProofOfFalse.lean
set_option linter.concreteInstances false in
/-- **The example is not empty**: `0 = 0`, written the same way, does have a closed proof within the bound, `Eq.refl`. So
"no closed term within the bound" speaks of terms that prove equations. -/
theorem zero_eq_zero [o : Fragment.LevelOracle] (φ : Fragment.Name → Nat) :
    ∃ t, BoundedFragment.Below (Covered Star9Full.decls 3) 3 φ t ∧
      Fragment.Infer (fileEnv Star9Full.decls) [] t
        (.app (.app (.app (.const "Eq" [.succ .zero]) (.const "Nat" [])) (.const "Nat.zero" [])) (.const "Nat.zero" [])) := by
  have hN := (star9Full_checks o).find?_of_stores star9Full_nat_eq.1 ((mem_stores_plain rfl).2 (.inr (.inr rfl)))
  have hr := (star9Full_checks o).find?_of_stores star9Full_nat_eq.2
    ((mem_stores_plain rfl).2 (.inr (.inl ⟨⟨"Eq.refl", [], [.bvar 0]⟩, by simp [star9FullEq], rfl⟩)))
  have h1 : Fragment.Infer (fileEnv Star9Full.decls) [] (.const "Nat" []) (.sort (.succ .zero)) := .const hN rfl
  have h2 : Fragment.Infer (fileEnv Star9Full.decls) [] (.const "Eq.refl" [.succ .zero])
      (.pi (.sort (.succ .zero)) (.pi (.bvar 0)
        (.app (.app (.app (.const "Eq" [.succ .zero]) (.bvar 1)) (.bvar 0)) (.bvar 0)))) := .const hr rfl
  have hc := star9Full_covered_eq
  have hcr : Covered Star9Full.decls 3 "Eq.refl" [1] := by
    have h : ("Eq.refl", [1]) ∈ Star9Full.A := by decide +kernel
    exact ⟨_, BoundedFragment.levelCensus_sound star9Full_census, h⟩
  exact ⟨.app (.app (.const "Eq.refl" [.succ .zero]) (.const "Nat" [])) (.const "Nat.zero" []),
    ⟨⟨hcr, hc.2.1⟩, hc.2.2.1⟩, .app (.app h2 .refl h1 .refl) .refl star9Full_zero_one.1 .refl⟩

end KernelAcceptanceLinkTests.GoodStar9Full

#print axioms KernelAcceptanceLinkTests.GoodStar9Full.altered_one
#print axioms KernelAcceptanceLinkTests.GoodStar9Full.altered_not_good
#print axioms KernelAcceptanceLinkTests.GoodStar9Full.zero_eq_zero
