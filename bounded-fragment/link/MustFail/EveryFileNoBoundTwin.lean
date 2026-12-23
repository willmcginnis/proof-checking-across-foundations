-- SPDX-License-Identifier: MIT OR Apache-2.0
-- bounded-fragment link negative control EveryFileNoBound: the twin (…Twin.lean) compiles; the must-fail file fails.
-- New (not a copy); part of the link package bounded-fragment/link/, run by this project's unpublished build script.
-- The theorem for every file with the level bound taken out of the check: "the proved core accepts every declaration, so
-- `Good` at 3". Outside the marked span both files prove that this statement is FALSE (`without_the_bound_false`): the
-- core accepts `big : Sort 5 := Sort 4`, and at the bound 3 there is no set for `Sort 5` to be (the chain of universes
-- is empty above 3), so there is no model. In the span, `cand` applies `every_file_3`. The twin's `Yes` is the check's
-- yes, and compiles; the must-fail file differs in that one line, where acceptance alone stands for it.
-- What the span shows: that `every_file_3` does not take acceptance alone for its hypothesis. The two are equations of different types (a
-- `Bool`, an `Option Nat`), so it would fail whatever `checkFile` does, and also if the changed statement were true. What carries the
-- weight is `without_the_bound_false`, a theorem in both files, given the acceptance of `bigFile`, which is evaluated and not proved.
-- EXPECT: mismatch
-- EXPECT: every_file_3
import BoundedFragmentLink.EveryFile

namespace BoundedFragmentLinkMustFail.EveryFileNoBound

open Fragment Checker.Translate ProvedCore BoundedFragmentLink

/-- The level `n`. -/
def lvl : Nat → Level
  | 0 => .zero
  | n + 1 => .succ (lvl n)

/-- `big : Sort 5`. -/
def big : FConst := ⟨"big", [], .sort (lvl 5)⟩

/-- The file `def big : Sort 5 := Sort 4`. -/
def bigFile : List FDecl := [.defn big (.sort (lvl 4))]

-- the proved core accepts it (evaluated by Lean's interpreter, not proved: the control does not rest on the core's inside)
#guard allAccepted (ProvedCore.run bigFile 1000)

/-- **Without the bound the statement is false**, given that the proved core accepts `bigFile` (evaluated above). -/
theorem without_the_bound_false (big_accepted : allAccepted (ProvedCore.run bigFile 1000) = true) :
    ¬ ∀ (decls : List FDecl) (budget : Nat), allAccepted (ProvedCore.run decls budget) = true →
      Good 3 ZFSet.{3} decls := by
  intro H
  have hg := H bigFile 1000 big_accepted
  obtain ⟨M, hM, -⟩ := hg.model
  have hc : constantsOf (fileDecls bigFile) "big" ⟨[], .sort (lvl 5), .defn (.sort (lvl 4))⟩ :=
    ⟨.defn "big" ⟨[], .sort (lvl 5), .defn (.sort (lvl 4))⟩, by simp [fileDecls, bigFile, toDecls, big],
      by simp [Decl.stores, Decl.apply, Env.add, Env.empty]⟩
  have hm := (hM _ _ hc [] rfl (hg.covered _ _ hc)).1
  let _ : BoundedFragment.IndLib ZFSet.{3} := BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}
  rw [BoundedFragment.interp_sort] at hm
  have hm' : BoundedFragment.SetLib.Mem (M "big" []) (BoundedFragment.SetLib.typeU 5 : ZFSet.{3}) := hm
  unfold BoundedFragment.SetLib.typeU at hm'
  exact ZFSet.notMem_empty _ (BoundedFragment.SetLib.mem_sep.1 hm').1

-- MUST-FAIL-BEGIN
abbrev Yes (decls : List FDecl) (budget levelBudget : Nat) : Prop := (checkFile [3] decls budget levelBudget).bound? = some 3
theorem cand (decls : List FDecl) (budget levelBudget : Nat) (h : Yes decls budget levelBudget) :
    Good 3 ZFSet.{3} decls := every_file_3 [3] decls budget levelBudget h
-- MUST-FAIL-END

end BoundedFragmentLinkMustFail.EveryFileNoBound
