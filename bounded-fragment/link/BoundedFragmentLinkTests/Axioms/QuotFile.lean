/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the link package bounded-fragment/link/ 0.9.0. New: `GoodWith` for a file with Lean's three standard axioms and its four quotient constants, with no
hypothesis, and what fails.
-/
import BoundedFragmentLink.Axioms.Corollaries
import BoundedFragmentLinkTests.Axioms.PropextFile
import BoundedFragmentTests.ChoiceChecker

/-!
# A file with every given constant that `GoodWith` holds of, and files it does not hold of

The file `all`: that of `PropextFile.lean` (Lean's `Iff`, `Eq`, `propext` and a theorem that uses it); then the quotient constants; the axiom `Quot.sound`;
`sound1`, its statement at level 1 proved by it; `comp`, `Quot.lift f h (Quot.mk r a) = f a` proved by `Eq.refl (f a)`, which con-leche's check accepts
because `Quot.lift` computes; Lean's `Nonempty`; and the axiom `Classical.choice`.

* `all_good`: `GoodWith` with the seven names at the bound 3 in `ZFSet.{3}`, a theorem with no hypothesis. The derivations of the new records come from the
  small test checker `BoundedFragmentTests/ChoiceChecker.lean`, which is proved right and evaluated by Lean's kernel, not from the core.
* `all_covered`: `Quot.lift`, `Quot.sound` and `Classical.choice` are covered at every level value below 3, not at 0 alone; and `Quot.sound` is not at 3.
* `sneaky_not_good`: a theorem that proves the statement of `Quot.sound` by the constant of ours that the quotient block stores is in no good file, whatever
  names are given for it; con-leche's check alone accepts it (`ChoicePins.lean`, `soundAux_usable`).
* `altered_not_good`: neither is a quotient constant with another type.
* The check's answers for these files are evaluated (`#guard`), not proved.
-/

namespace BoundedFragmentLinkTests.QuotFile

universe w

open Fragment Checker.Translate ProvedCore BoundedFragmentLink BoundedFragment BoundedFragmentLinkTests.PropextFile
open BoundedFragmentTests.ChoiceChecker (okB okB_sound)

abbrev one : Fragment.Level := .succ .zero

/-- The axioms' records. -/
def snd : FConst := ⟨"Quot.sound", ["u"], soundTy (.param "u")⟩
def cho : FConst := ⟨"Classical.choice", ["u"], choiceTy (.param "u")⟩
/-- `Quot.sound` at level 1, proved by it. -/
def sound1 : FConst := ⟨"sound1", [], soundTy one⟩
def sound1V : Expr := .const "Quot.sound" [one]

/-- `∀ (α : Type) (r : α → α → Prop) (β : Type) (f : α → β) (h : ∀ a b, r a b → f a = f b) (a : α), Quot.lift f h (Quot.mk r a) = f a`. -/
def comp : FConst := ⟨"comp", [], .pi (.sort one) (.pi (relTy 0) (.pi (.sort one) (.pi (.pi (.bvar 2) (.bvar 1)) (.pi (liftH one) (.pi (.bvar 4)
  (eqTm one (.bvar 3) (Expr.mkAppN (.const "Quot.lift" [one, one]) [.bvar 5, .bvar 4, .bvar 3, .bvar 2, .bvar 1, mkE one (.bvar 5) (.bvar 4) (.bvar 0)])
    (.app (.bvar 2) (.bvar 0))))))))⟩
/-- `fun α r β f h a => Eq.refl (f a)`. -/
def compV : Expr := .lam (.sort one) (.lam (relTy 0) (.lam (.sort one) (.lam (.pi (.bvar 2) (.bvar 1)) (.lam (liftH one) (.lam (.bvar 4)
  (.app (.app (.const "Eq.refl" [one]) (.bvar 3)) (.app (.bvar 2) (.bvar 0))))))))

/-- Lean's `Nonempty`, as a file's records are read (it eliminates into propositions only, so its elimination level has no name). -/
abbrev Ne : IndSpec := nonemptySpec "u" ""

/-- The records after those of `PropextFile.lean`. -/
def more : List Rec := [.quot leansQuot, .ax snd, .decl (.thm sound1 sound1V), .decl (.thm comp compV), .decl (block Ne), .ax cho]

/-- The file. -/
def all : List Rec := file ++ more

theorem specNe : ∀ types ctors recs, block Ne = .induct types ctors recs → specOfE types ctors recs = .ok Ne := by
  intro types ctors recs h; cases h; exact spec_of (by decide +kernel)

theorem fileOk_join {q : Bool} {E : Fragment.Env} {as bs : List Rec} (h : FileOk q E as)
    (h' : FileOk (q || hasQuot as) (applyAll (fileDeclsA as) E) bs) : FileOk q E (as ++ bs) := by
  induction h with
  | nil => rwa [show hasQuot [] = false from rfl, Bool.or_false] at h'
  | @cons q E f as h _ ih =>
    refine .cons h (ih ?_)
    rw [fileDeclsA_cons, BoundedFragmentLink.applyAll_append, show hasQuot (f :: as) = (f.isQuot || hasQuot as) from rfl, ← Bool.or_assoc] at h'
    exact h'

theorem fileDecls_more : fileDeclsA more =
    quotBlock ++ [.defn "Quot.sound" soundCI, .thm "sound1" ⟨[], sound1.type, .assumed⟩ sound1V, .thm "comp" ⟨[], comp.type, .assumed⟩ compV, .ind Ne,
      .defn "Classical.choice" choiceCI] := by
  show quotBlock ++ (_ ++ (_ ++ (_ ++ (toDecls (block Ne) .accepted ++ _)))) = _
  rw [stores_block specNe]
  rfl

/-- **Every record of the file is accepted where it stands.** -/
theorem all_ok : FileOk false Env.empty all := by
  have cons1 : ∀ (E : Fragment.Env) (d : Decl), okB 40 E d = true → ∀ o : LevelOracle, @Checks o E [d] := fun E d h o => .cons (@okB_sound o 40 E d h) .nil
  refine fileOk_join file_ok ?_
  rw [show (false || hasQuot file) = false from rfl, fileDecls_file]
  refine .cons (f := .quot leansQuot) ⟨rfl, givenB_iff.1 (by decide +kernel)⟩ (.cons (f := .ax snd) (givenB_iff.1 (by decide +kernel)) ?_)
  refine .cons (f := .decl (.thm sound1 sound1V)) ⟨cons1 _ _ (by decide +kernel), trivial, by simp only [AnnOk]; decide +kernel,
    fun _ x hx => by rw [List.mem_singleton.1 hx]; decide +kernel⟩ ?_
  refine .cons (f := .decl (.thm comp compV)) ⟨cons1 _ _ (by decide +kernel), trivial, by simp only [AnnOk]; decide +kernel,
    fun _ x hx => by rw [List.mem_singleton.1 hx]; decide +kernel⟩ ?_
  refine .cons (f := .decl (block Ne)) ⟨fun o => ?_, ⟨Ne, specNe _ _ _ rfl, matches_block rfl (by decide +kernel) (by decide +kernel) _ _ _ rfl⟩,
    ⟨⟨Ne, specNe _ _ _ rfl, by rw [show annConsumedRec Ne = [] by decide +kernel]; simp⟩, by decide +kernel⟩, fun _ x hx => ?_⟩ ?_
  · rw [stores_block specNe]; exact cons1 _ _ (by decide +kernel) o
  · rw [stores_block specNe] at hx; rw [List.mem_singleton.1 hx]; decide +kernel
  rw [show recDecls (.decl (block Ne)) = [.ind Ne] from stores_block specNe]
  exact .cons (f := .ax cho) (givenB_iff.1 (by decide +kernel)) .nil

/-- What the file stores. -/
def stored : List Decl :=
  [.ind I, .ind Q, .defn "propext" propextCI, .thm "use" ⟨[], propextTy, .assumed⟩ useV] ++ (quotBlock ++ [.defn "Quot.sound" soundCI,
    .thm "sound1" ⟨[], sound1.type, .assumed⟩ sound1V, .thm "comp" ⟨[], comp.type, .assumed⟩ compV, .ind Ne, .defn "Classical.choice" choiceCI])

theorem fileDecls_all : fileDeclsA all = stored := by
  rw [all, fileDeclsA_append, fileDecls_file, fileDecls_more]
  rfl

/-- The level values the file reaches from 0. -/
def pairs : List (Name × List Nat) := LevelSearch.pairs 100000 stored (LevelSearch.sums stored)

def allNames : List Name := ["propext", "Quot", "Quot.mk", "Quot.lift", "Quot.ind", "Quot.sound", "Classical.choice"]

/-- **`GoodWith` for a file with Lean's three standard axioms and its four quotient constants, with no hypothesis.** -/
theorem all_good : GoodWith allNames 3 ZFSet.{3} all :=
  goodWith_of_fileOk 3 ZFSet.{3} all pairs all_ok (by rw [fileDecls_all]; decide +kernel) (by rw [fileDecls_all]; decide +kernel)

/-- The given constants are covered at every level value below 3, and `Quot.sound` not at 3. -/
theorem all_covered : (∀ n v, n < 3 → v < 3 → CoveredA all 3 "Quot.lift" [n, v]) ∧ (∀ n, n < 3 → CoveredA all 3 "Quot.sound" [n]) ∧
    (∀ n, n < 3 → CoveredA all 3 "Classical.choice" [n]) ∧ ¬ CoveredA all 3 "Quot.sound" [3] := by
  have hq : Rec.quot leansQuot ∈ all := by simp [all, more]
  have hs : Rec.ax snd ∈ all := by simp [all, more]
  have hc : Rec.ax cho ∈ all := by simp [all, more]
  refine ⟨fun n v hn hv => ?_, fun n hn => ?_, fun n hn => ?_, fun h => ?_⟩
  · exact all_good.covered_given _ hq ⟨"Quot.lift", liftCI.lparams, liftCI.type⟩ (by simp [givenConsts, leansQuot]) [n, v] rfl (by simp [hn, hv])
  · exact all_good.covered_given _ hs snd (List.mem_singleton_self _) [n] rfl (by simpa using hn)
  · exact all_good.covered_given _ hc cho (List.mem_singleton_self _) [n] rfl (by simpa using hn)
  · exact absurd (all_good.covered_given_only hs (List.mem_singleton_self snd) (vs := [3]) rfl h 3 (List.mem_singleton_self _)) (by decide)

/-- No closed term within the bound proves `∀ p : Prop, p` in it, with the three axioms at hand. -/
theorem all_no_proof_of_all (o : LevelOracle) (φ : Name → Nat) (t T : Expr) (hb : Below (CoveredA all 3) 3 φ t)
    (ht : @Infer o (fileEnvA all) [] t T) : ¬ @DefEq o (fileEnvA all) [] T falsehood :=
  all_good.no_proof o φ t T _ .all (@Good.isType_falsehood o _) ⟨show 0 < 3 by decide, trivial⟩ hb ht

/-! ## What fails -/

/-- The statement of `Quot.sound` at level 1, proved by the constant of ours that has it for its type: a file without the axiom. -/
def sneaky : List Rec := [.decl (block Q), .quot leansQuot, .decl (.thm ⟨"sneaky", [], soundTy one⟩ (.const soundAux [one]))]

section
variable {names : List Name} {N : Nat} {V : Type w} [BoundedChain.IndLibB N V]

theorem sneaky_not_good : ¬ GoodWith names N V sneaky := fun g => by
  have h := g.own_names [.decl (block Q), .quot leansQuot] _ [] rfl rfl _ (List.mem_singleton_self _)
  revert h
  decide +kernel

/-- `Quot` in `Prop`. -/
def altered : List Rec := [.decl (block Q), .quot (⟨"Quot", ["u"], .pi (.sort (.param "u")) (.pi (relTy 0) P0)⟩ :: leansQuot.tail)]

theorem altered_not_good : ¬ GoodWith names N V altered := fun g => by
  have h := isLeansQuot_iff.2 (g.quotients [.decl (block Q)] _ [] rfl).1
  revert h
  decide +kernel

/-- A list of names that leaves the quotient constants out. -/
theorem quot_not_named : ¬ GoodWith ["propext", "Quot.sound", "Classical.choice"] N V all := fun g => absurd g.named (by decide)

end

/-! ## The check's answers (evaluated, not proved) -/

def answer (fs : List Rec) : Option Nat := (checkFileA verifyBounds fs 100000 10000).bound?
def why (fs : List Rec) : String := ((checkFileA verifyBounds fs 100000 10000).run.items.getLast?.map fun i => match i.outcome with
  | .accepted => "accepted"
  | .declined w => "declined: " ++ w
  | .assumed w => "assumed: " ++ w
  | .rejected n w => "rejected: " ++ n ++ ": " ++ w).getD ""

#guard answer all == some 3
#guard (checkFileA verifyBounds all 100000 10000).given == allNames
#guard answer sneaky == none
#guard why sneaky == "declined: " ++ auxWhy
#guard answer altered == none
#guard why altered == "declined: " ++ notLeansQuot
-- the quotient constants before Eq, and twice; Quot.sound before them; choice before Nonempty
#guard why [.quot leansQuot] == "rejected: Quot.lift: " ++ notInScope
#guard why [.decl (block Q), .quot leansQuot, .quot leansQuot] == "rejected: Quot: " ++ declaredTwice "Quot"
#guard why [.decl (block Q), .ax snd] == "rejected: Quot.sound: " ++ notInScope
#guard why [.ax cho] == "rejected: Classical.choice: " ++ notInScope
#guard why [.decl (block Ne), .ax cho, .ax cho] == "rejected: Classical.choice: " ++ declaredTwice "Classical.choice"
-- choice without its hypothesis, and a theorem that declares one of the two names
#guard why [.decl (block Ne), .ax ⟨"Classical.choice", ["u"], .pi (.sort (.param "u")) (.bvar 0)⟩] == "declined: " ++ notLeansAxiom "Classical.choice"
#guard why [.decl (block Q), .quot leansQuot, .decl (.thm ⟨soundAux, [], .pi P0 (.pi (.bvar 0) (.bvar 1))⟩ (.lam P0 (.lam (.bvar 0) (.bvar 0))))] ==
  "rejected: the statement of Quot.sound: " ++ declaredTwice soundAux

end BoundedFragmentLinkTests.QuotFile

#print axioms BoundedFragmentLinkTests.QuotFile.all_good
#print axioms BoundedFragmentLinkTests.QuotFile.all_covered
#print axioms BoundedFragmentLinkTests.QuotFile.sneaky_not_good
