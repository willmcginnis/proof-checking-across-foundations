/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of kernel-acceptance/link.
-/
import KernelAcceptanceLink.Star9Full
import KernelAcceptanceLink.Annotations
import BoundedFragmentLink.EveryFile

/-!
# ✱9 with ✱9·31: the statement of the theorem for every file, with no hypothesis

`star9Full_good` is `BoundedFragmentLink.Good` (`BoundedFragmentLink/EveryFile.lean`, where each clause is explained) at
the bound 3, in Mathlib's `ZFSet.{3}`, about `Star9Full.decls`. No program is involved: that the declarations follow
con-leche's rules (`star9Full_checks`), that the blocks' records agree with the blocks stored (`star9Full_blocks`), that
the consumed annotations are identities, and that the levels stay below 3 from every constant at level values 0
(`star9Full_census`, `star9Full_coversZero`) are theorems Lean's kernel checked, on these very declarations.

**New against `star9Full_model_proved` and `star9Full_no_proof_of_false_proved`**: the model covers each constant at every choice of level
values at which it, and everything it is built from, uses only sorts below 3, not at those of a list; it gives different values to
closed, well-typed terms that are `Apart`, if both are within the bound; and more false statements are excluded than `∀ p : Prop, p`.
Which, and under which conditions, is in the docstring of `Good`.

**Limits**, as for the older theorems (`Star9Full.lean`): the bound is 3; Lean's own universes supply the model's;
`String` is swapped for `Nat`; ✱9·31 is there only under the definitions as printed; that the list is the reading of the
export file, and the cut from the formalization, are checked outside Lean. `star9Full_no_proof_of_zero_eq_one` is an
example of use.
-/

namespace KernelAcceptanceLink

open BoundedFragmentLink ProvedCore

set_option maxHeartbeats 0 in
/-- The levels of this subject are asked from every stored constant at level values 0: each is in `Star9Full.A`, by
kernel evaluation. (That the list is closed and every sort met is below 3 is `star9Full_census`.) -/
theorem star9Full_coversZero : coversZero Star9Full.A (fileDecls Star9Full.decls) = true := by
  decide +kernel

/-- **✱9 with ✱9·31, in full**: all 28 propositions, ✱9·31 only under the definitions as printed, with
everything they use. All of `Good` at the bound 3, with
the model in `ZFSet.{3}` and no hypothesis; what that says is in the docstring of `Good`, clause by clause. -/
theorem star9Full_good : Good 3 ZFSet.{3} Star9Full.decls :=
  good_of_checks 3 ZFSet.{3} Star9Full.decls Star9Full.A star9Full_checks star9Full_blocks
    star9Full_annotations_identity_proved star9Full_census star9Full_coversZero

/-!
## An example of use: `0 = 1`
-/

/-- The file's own `Nat`, as the fragment's block. -/
def star9FullNat : Fragment.IndSpec := ⟨⟨"Nat", [], [], [], .succ .zero,
  [⟨"Nat.zero", [], []⟩, ⟨"Nat.succ", [.reflexive [] []], []⟩], "Nat.rec", true, "u"⟩, none⟩

/-- The file's own `Eq`. -/
def star9FullEq : Fragment.IndSpec := ⟨⟨"Eq", ["u_1"], [.bvar 0, .sort (.param "u_1")], [.bvar 1], .zero,
  [⟨"Eq.refl", [], [.bvar 0]⟩], "Eq.rec", true, "u"⟩, none⟩

/-- These two blocks are the ones the file's declarations store, by kernel evaluation. -/
theorem star9Full_nat_eq : Fragment.Decl.ind star9FullNat ∈ fileDecls Star9Full.decls ∧
    Fragment.Decl.ind star9FullEq ∈ fileDecls Star9Full.decls := by
  decide +kernel

/-- `0 = 1`, written with the file's own `Eq`, `Nat`, `Nat.zero` and `Nat.succ`:
`@Eq.{1} Nat Nat.zero (Nat.succ Nat.zero)`. -/
def star9FullZeroEqOne : Fragment.Expr :=
  .app (.app (.app (.const "Eq" [.succ .zero]) (.const "Nat" [])) (.const "Nat.zero" []))
    (.app (.const "Nat.succ" []) (.const "Nat.zero" []))

-- stated for every level oracle on purpose, as in BoundedFragmentLink/NoProofOfFalse.lean
set_option linter.concreteInstances false

/-- `m = n` is a type in the file's environment, for terms `m`, `n` of its `Nat`. -/
theorem star9Full_eq_isType [o : Fragment.LevelOracle] {m n : Fragment.Expr}
    (hm : Fragment.Infer (fileEnv Star9Full.decls) [] m (.const "Nat" []))
    (hn : Fragment.Infer (fileEnv Star9Full.decls) [] n (.const "Nat" [])) :
    IsType (fileEnv Star9Full.decls)
      (.app (.app (.app (.const "Eq" [.succ .zero]) (.const "Nat" [])) m) n) := by
  have hN := (star9Full_checks o).find?_of_stores star9Full_nat_eq.1 ((mem_stores_plain rfl).2 (.inr (.inr rfl)))
  have hE := (star9Full_checks o).find?_of_stores star9Full_nat_eq.2 ((mem_stores_plain rfl).2 (.inr (.inr rfl)))
  have h1 : Fragment.Infer (fileEnv Star9Full.decls) [] (.const "Nat" []) (.sort (.succ .zero)) := .const hN rfl
  have h2 : Fragment.Infer (fileEnv Star9Full.decls) [] (.const "Eq" [.succ .zero])
      (.pi (.sort (.succ .zero)) (.pi (.bvar 0) (.pi (.bvar 1) (.sort .zero)))) := .const hE rfl
  exact ⟨.sort .zero, .zero, .app (.app (.app h2 .refl h1 .refl) .refl hm .refl) .refl hn .refl, .refl⟩

/-- The file's `0` and `1` have its type `Nat`. -/
theorem star9Full_zero_one [o : Fragment.LevelOracle] :
    Fragment.Infer (fileEnv Star9Full.decls) [] (.const "Nat.zero" []) (.const "Nat" []) ∧
      Fragment.Infer (fileEnv Star9Full.decls) [] (.app (.const "Nat.succ" []) (.const "Nat.zero" [])) (.const "Nat" []) := by
  have h0 := (star9Full_checks o).find?_of_stores star9Full_nat_eq.1
    ((mem_stores_plain rfl).2 (.inr (.inl ⟨⟨"Nat.zero", [], []⟩, by simp [star9FullNat], rfl⟩)))
  have hs := (star9Full_checks o).find?_of_stores star9Full_nat_eq.1
    ((mem_stores_plain rfl).2 (.inr (.inl ⟨⟨"Nat.succ", [.reflexive [] []], []⟩, by simp [star9FullNat], rfl⟩)))
  have h1 : Fragment.Infer (fileEnv Star9Full.decls) [] (.const "Nat.zero" []) (.const "Nat" []) := .const h0 rfl
  have h2 : Fragment.Infer (fileEnv Star9Full.decls) [] (.const "Nat.succ" []) (.pi (.const "Nat" []) (.const "Nat" [])) :=
    .const hs rfl
  exact ⟨h1, .app h2 .refl h1 .refl⟩

/-- `Eq` at level 1, and the constants without level parameters, are within the bound. -/
theorem star9Full_covered_eq : Covered Star9Full.decls 3 "Eq" [1] ∧ Covered Star9Full.decls 3 "Nat" [] ∧
    Covered Star9Full.decls 3 "Nat.zero" [] ∧ Covered Star9Full.decls 3 "Nat.succ" [] := by
  have h : ("Eq", [1]) ∈ Star9Full.A ∧ ("Nat", ([] : List Nat)) ∈ Star9Full.A ∧ ("Nat.zero", ([] : List Nat)) ∈ Star9Full.A ∧
      ("Nat.succ", ([] : List Nat)) ∈ Star9Full.A := by decide +kernel
  have hd := BoundedFragment.levelCensus_sound star9Full_census
  exact ⟨⟨_, hd, h.1⟩, ⟨_, hd, h.2.1⟩, ⟨_, hd, h.2.2.1⟩, ⟨_, hd, h.2.2.2⟩⟩

/-- **Nothing in ✱9 with ✱9·31 proves `0 = 1`**: in the environment its declarations end in, no closed term `t`
within the bound (sorts below 3, each constant at level values at which it, and all it is built from, stays below 3) has
a type that con-leche's definitional equality relates to `0 = 1`, written with the file's own `Eq` and `Nat`. No
hypothesis. It is `star9Full_good` used once (`Good.no_proof`). -/
theorem star9Full_no_proof_of_zero_eq_one [o : Fragment.LevelOracle] (φ : Fragment.Name → Nat) (t T : Fragment.Expr)
    (hb : BoundedFragment.Below (Covered Star9Full.decls 3) 3 φ t)
    (ht : Fragment.Infer (fileEnv Star9Full.decls) [] t T) :
    ¬ Fragment.DefEq (fileEnv Star9Full.decls) [] T star9FullZeroEqOne :=
  star9Full_good.no_proof o φ t T star9FullZeroEqOne
    (.equality (S := star9FullEq) star9Full_nat_eq.2 ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩
      (numeral_apart (zero := "Nat.zero") (succ := "Nat.succ") (m := 0) (n := 1) star9Full_nat_eq.1
        ⟨rfl, fun φ => by simp [star9FullNat, Fragment.Level.eval], _, rfl⟩ (by decide)))
    (star9Full_eq_isType star9Full_zero_one.1 star9Full_zero_one.2)
    (have h := star9Full_covered_eq; ⟨⟨⟨h.1, h.2.1⟩, h.2.2.1⟩, h.2.2.2, h.2.2.1⟩) hb ht

end KernelAcceptanceLink
