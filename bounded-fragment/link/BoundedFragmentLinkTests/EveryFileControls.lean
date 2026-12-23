/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
New in link 0.5.0: controls of the theorem for every file.
-/
import BoundedFragmentLink.EveryFile
import BoundedFragmentLink.FirstSubject.Decls
import BoundedFragmentLink.StringKept.Decls
import BoundedFragmentLink.Star9.Decls
import BoundedFragmentLink.Star9Full.Decls

/-!
# Controls of the theorem for every file

* the check never says yes to a file with a theorem that has a `FalseStatement`, whatever its proof is, the budget and the
  rest of the file: `∀ p : Prop, p`, the file's own empty type (`no_yes_with_false`), and `2 = 5` between constructor terms, in the subjects' own
  `Nat` and `Eq`, added to any file that has these (`no_yes_with_two_eq_five`): the theorem, read backwards;
* the shapes the theorem speaks of are those of real files: the String-kept subject's `Nat`, `Bool` and `Eq`,
  read from its own declarations (`stringKept_shapes`);
* three examples, one file each: no yes to `def s : Sort 4 := Sort 3`, whose levels reach 4 (`high_no`); `def s : Sort 3 := Sort 2`
  passes the level check at 4 and not at 3 (`three_levels`); no yes to `def s : Sort 1 := Prop` when the search for levels is given no
  steps (`no_steps_no`);
* the model is at those level values at which a constant, and everything it is built from, uses only sorts below the bound, and that is
  not every choice of level values below the bound: a file with a yes at 3 whose one constant is covered at `u = 0` alone, and that
  has no model in `ZFSet.{3}` at every level value (`big_good`, `big_not_covered`, `big_no_full_model`); and in the first
  subject `List.below` at level values 0 and 2 (`firstSubject_below_not_covered`);
* `emptyTypes` finds the types without constructors of the four subjects, and `equalityTypes` the `Eq` of the three that have one; a type that is only
  called `Eq` it does not find (`alwaysTrue_not_found`).

The three facts about levels hold for every work budget: they do not depend on what the core answers.
-/

namespace BoundedFragmentLinkTests.EveryFileControls

open Fragment Checker.Translate ProvedCore BoundedFragmentLink

/-- No yes to a file with a theorem that has a false statement. -/
theorem no_yes_with_false (decls : List FDecl) (budget : Nat) (c : FConst) (v : Expr)
    (hm : FDecl.thm c v ∈ decls) (ht : FalseStatement (fileDecls decls) c.type) :
    (checkFile verifyBounds decls budget).bound? = none :=
  Option.eq_none_iff_forall_ne_some.2 fun N h => by
    obtain ⟨-, hN, hg⟩ := verify_yes decls budget N h
    exact @Good.no_false N _ (classesUpTo4 N hN) _ hg c v (.inl hm) ht

/-! ## The shapes, on a real file -/

/-- The String-kept subject's `Nat`, as the fragment's block (the block the file's records stand for). -/
def natBlock : IndSpec := ⟨⟨"Nat", [], [], [], .succ .zero,
  [⟨"Nat.zero", [], []⟩, ⟨"Nat.succ", [.reflexive [] []], []⟩], "Nat.rec", true, "u"⟩, none⟩
/-- Its `Bool`. -/
def boolBlock : IndSpec := ⟨⟨"Bool", [], [], [], .succ .zero,
  [⟨"Bool.false", [], []⟩, ⟨"Bool.true", [], []⟩], "Bool.rec", true, "u"⟩, none⟩
/-- Its `Eq`. -/
def eqBlock : IndSpec := ⟨⟨"Eq", ["u_1"], [.bvar 0, .sort (.param "u_1")], [.bvar 1], .zero,
  [⟨"Eq.refl", [], [.bvar 0]⟩], "Eq.rec", true, "u"⟩, none⟩

/-- `Nat`, `Bool` and `Eq` of the String-kept subject are these blocks. -/
theorem stringKept_shapes : (fileDecls StringKept.decls).contains (.ind natBlock) = true ∧
    (fileDecls StringKept.decls).contains (.ind boolBlock) = true ∧
    (fileDecls StringKept.decls).contains (.ind eqBlock) = true := by
  decide +kernel

theorem nat_natural : IsNatural natBlock "Nat.zero" "Nat.succ" := ⟨rfl, fun φ => by simp [natBlock, Level.eval], _, rfl⟩
theorem eq_equality : IsEquality eqBlock := ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩

/-- `2 = 5`, by the subject's own `Eq`, on its own `Nat`, both numerals written with `Nat.zero` and `Nat.succ`. -/
def twoEqFive : Expr := .mkAppN (.const "Eq" [.succ .zero])
  [.const "Nat" [], numeral "Nat.zero" "Nat.succ" 2, numeral "Nat.zero" "Nat.succ" 5]

/-- **No file with the subject's `Nat` and `Eq` gets a yes with a theorem that states `2 = 5`**, so written, whatever else is in it. -/
theorem no_yes_with_two_eq_five (decls : List FDecl) (budget : Nat) (c : FConst) (v : Expr)
    (hn : Decl.ind natBlock ∈ fileDecls decls) (he : Decl.ind eqBlock ∈ fileDecls decls)
    (hm : FDecl.thm c v ∈ decls) (ht : c.type = twoEqFive) : (checkFile verifyBounds decls budget).bound? = none :=
  no_yes_with_false decls budget c v hm (by
    rw [ht]; exact .equality (S := eqBlock) he eq_equality (numeral_apart hn nat_natural (by decide)))

/-! ## Levels -/

/-- The level `n`. -/
def lvl : Nat → Level
  | 0 => .zero
  | n + 1 => .succ (lvl n)

/-- The file `def s : Sort (n + 1) := Sort n`: it reaches the level `n + 1`. -/
def sortFile (n : Nat) : List FDecl := [.defn ⟨"s", [], .sort (lvl (n + 1))⟩ (.sort (lvl n))]

/-- What the check answers when the levels fit no bound. -/
theorem no_of_levels {bounds : List Nat} {decls : List FDecl} {levelBudget : Nat}
    (h : (bounds.find? fun N => levelsBelow N (levelPairs decls levelBudget) (fileDecls decls)) = none) (budget : Nat) :
    (checkFile bounds decls budget levelBudget).bound? = none := by
  simp only [checkFile]
  split
  · exact h
  · rfl

/-- The file `def s : Sort 4 := Sort 3`, which reaches level 4, never gets a yes. -/
theorem high_no : ∀ budget, (checkFile verifyBounds (sortFile 3) budget 1000).bound? = none :=
  no_of_levels (by decide +kernel)

/-- The file `def s : Sort 3 := Sort 2`, which reaches level 3 and no more, passes the level check at 4, and not at 3. -/
theorem three_levels :
    levelsBelow 3 (levelPairs (sortFile 2) 1000) (fileDecls (sortFile 2)) = false ∧
      levelsBelow 4 (levelPairs (sortFile 2) 1000) (fileDecls (sortFile 2)) = true := by
  decide +kernel

/-- With no steps for the search, the file `def s : Sort 1 := Sort 0` never gets a yes. -/
theorem no_steps_no : ∀ budget, (checkFile verifyBounds (sortFile 0) budget 0).bound? = none :=
  no_of_levels (by decide +kernel)

/-- The types without constructors found: none in the first subject, `False` in the three others. -/
theorem emptyTypes_firstSubject : emptyTypes FirstSubject.decls = [] := by decide +kernel
theorem emptyTypes_stringKept : emptyTypes StringKept.decls = ["False"] := by decide +kernel
theorem emptyTypes_star9 : emptyTypes Star9.decls = ["False"] := by decide +kernel
theorem emptyTypes_star9Full : emptyTypes Star9Full.decls = ["False"] := by decide +kernel

/-- The equality types found: none in the first subject, which declares none, and `Eq` and no other in the three others. -/
theorem equalityTypes_firstSubject : equalityTypes FirstSubject.decls = [] := by decide +kernel
theorem equalityTypes_stringKept : equalityTypes StringKept.decls = ["Eq"] := by decide +kernel
theorem equalityTypes_star9 : equalityTypes Star9.decls = ["Eq"] := by decide +kernel
theorem equalityTypes_star9Full : equalityTypes Star9Full.decls = ["Eq"] := by decide +kernel

/-- A type called `Eq` that is always true, `inductive Eq (α : Sort u) (a b : α) : Prop | refl : Eq α a b`, is no equality: its
`b` is a parameter. (`verify-tests/shape_files.py` writes a file with it and the theorem `Eq Two a b`; `verify` says yes to
that file, and that it has no equality.) -/
def alwaysTrue : IndSpec := ⟨⟨"Eq", ["u"], [.bvar 1, .bvar 0, .sort (.param "u")], [], .zero,
  [⟨"Eq.refl", [], []⟩], "Eq.rec", true, "v"⟩, none⟩
theorem alwaysTrue_not_found : isEqualityShape alwaysTrue = false ∧ isEqualityShape eqBlock = true := by decide +kernel
theorem alwaysTrue_no_equality : ¬ IsEquality alwaysTrue := fun ⟨_, _, h, _⟩ => by simp [alwaysTrue] at h

/-! ## At which level values the model is -/

/-- `def big.{u} : Sort (u + 2) := Sort (u + 1)`. -/
def big : FConst := ⟨"big", ["u"], .sort (.succ (.succ (.param "u")))⟩
def bigV : Expr := .sort (.succ (.param "u"))
def bigFile : List FDecl := [.defn big bigV]

-- the check says yes to it, at 3 (evaluated, not proved)
#guard (checkFile verifyBounds bigFile 1000 1000).bound? == some 3

theorem big_checks (o : LevelOracle) : @Checks o Env.empty (fileDecls bigFile) :=
  .cons (d := .defn "big" ⟨["u"], big.type, .defn bigV⟩)
    ⟨rfl, ⟨_, _, .sort, .refl⟩, ⟨_, _, rfl, .sort, .refl, by decide⟩, by decide⟩ .nil

/-- `Good` holds of it at 3, with no hypothesis. -/
theorem big_good : Good 3 ZFSet.{3} bigFile :=
  good_of_checks 3 ZFSet.{3} bigFile (levelPairs bigFile 1000) big_checks
    (fun _ _ _ h => by simp [bigFile] at h) (fun _ _ _ h => by simp [bigFile] at h) (by decide +kernel) (by decide +kernel)

/-- At `u = 1` the constant is not covered. -/
theorem big_not_covered : ¬ Covered bigFile 3 "big" [1] := by
  rintro ⟨P, hP, h⟩
  have h1 := hP (.defn "big" ⟨["u"], big.type, .defn bigV⟩) (by simp [fileDecls, bigFile, toDecls, big])
  have h2 := (h1 (fun _ => 1) [.param "u"] rfl h).1
  simp [big, Level.subst, Level.eval, Level.lookupLevel] at h2

/-- **The same in a real file.** The first subject's `List.below` is not covered at the level values 0 and 2, both below 3: its
type there is a function into `Sort 3`. So "at every choice of level values below the bound" would be false of the model of
that file. (Its yes at 3 is the program's, proved-core/README.md; `firstSubject_good` is in `kernel-acceptance/link/`.) -/
theorem firstSubject_below_not_covered : ¬ Covered FirstSubject.decls 3 "List.below" [0, 2] := by
  rintro ⟨P, hP, h⟩
  have hm : ∃ d ∈ fileDecls FirstSubject.decls, d = Decl.defn "List.below"
      ⟨["u_1", "u"], (match FirstSubject.d4 with | .defn c _ => c.type | _ => .bvar 0),
        .defn (match FirstSubject.d4 with | .defn _ v => v | _ => .bvar 0)⟩ :=
    ⟨_, List.mem_flatMap.2 ⟨FirstSubject.d4, by
      have h : FirstSubject.decls[4]? = some FirstSubject.d4 := rfl
      exact List.mem_of_getElem? h, by simp [toDecls, FirstSubject.d4]⟩, rfl⟩
  obtain ⟨d, hd, rfl⟩ := hm
  have h1 := (hP _ hd (fun n => if n = "u" then 2 else 0) [.param "u_1", .param "u"] rfl
    (by simpa [Level.eval] using h)).1
  simp [FirstSubject.d4, Level.subst, Level.eval, Level.lookupLevel, List.lookup] at h1

/-- **"Has a model", with no word on level values, is false of this file**: in `ZFSet.{3}` there is none at all of them. -/
theorem big_no_full_model : ¬ ∃ M : Name → List Nat → ZFSet.{3},
    @BoundedFragment.IsModel ZFSet.{3} (BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}).toSetLib (fun _ _ => True) M
      (constantsOf (fileDecls bigFile)) := by
  rintro ⟨M, hM⟩
  have hc : constantsOf (fileDecls bigFile) "big" ⟨["u"], big.type, .defn bigV⟩ :=
    ⟨.defn "big" ⟨["u"], big.type, .defn bigV⟩, by simp [fileDecls, bigFile, toDecls, big],
      by simp [Decl.stores, Decl.apply, Env.add, Env.empty]⟩
  have hm := (hM _ _ hc [3] rfl trivial).1
  let _ : BoundedFragment.IndLib ZFSet.{3} := BoundedFragment.IndLib.ofIndLibB 3 ZFSet.{3}
  have hm' : BoundedFragment.SetLib.Mem (M "big" [3]) (BoundedFragment.SetLib.typeU 5 : ZFSet.{3}) := hm
  unfold BoundedFragment.SetLib.typeU at hm'
  exact ZFSet.notMem_empty _ (BoundedFragment.SetLib.mem_sep.1 hm').1

end BoundedFragmentLinkTests.EveryFileControls
