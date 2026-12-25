/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the link package bounded-fragment/link/. New: three export files, written out, that the check of declarations accepts and the check of bytes does not.
-/
import BoundedFragmentLink.Axioms.BytesMeaning

/-!
# Three files that say what they should not

A yes of `verifyBytes` is more than a yes of the check of declarations (`checkDecls`): it asks that Lean's constants are Lean's own (`KernelNamesOk`), and that the term written for a projection has as many binders as the
recursor's premise (`TermSays.proj`). Each file here gets a yes from `checkDecls` and would be misread without one of these:

* `numbersFile`: a zero and a successor of the file's own, with `Nat.succ n = Nat.zero` and no type `Nat` at all, and a theorem `∀ P, P 0 → P 1`, with the numbers 0 and 1 written as numbers;
* `namesFile`: a constant `Nat.add` that is not Lean's, and no number;
* `boxFile`: `structure Box where a : Prop`, and `def bad : Box → Prop → Prop := fun s => s.0`, whose type is wrong. With a function of two binders where the premise has one, the term is well typed, and is not the field.

One of the constants in the first two is called `~`: no `~` stands in the texts of Lean's own library (`NoTilde`), so nothing that is built from it is Lean's own.

**What is proved and what is run.** `Accepted` is all that a yes of `checkDecls` at the bound 3 is used for (`accepted_of_yes`), and the theorems prove that. The yes itself is run, by the `#guard`s (interpreted, no proof): Lean's kernel
does not evaluate the check on a file with a declaration (tried: `decide +kernel` gets stuck). The `#guard`s also run the reader: the declarations are what the files say.
-/

namespace BoundedFragmentLinkTests.LeftOut

open Fragment Checker.Translate ProvedCore ProvedCore.ExportFile

def header : Header := ⟨"lean4export", "3.1.0", "", "4.36.0"⟩

/-- Work enough for each check below. -/
def budget : Nat := 100000

/-- **All that a yes of the check of declarations at the bound 3 is used for** (`checkFileA_yes`, from which `verifyBytes_means` is proved). -/
def Accepted (recs : List Rec) : Prop :=
  FileOk false Env.empty recs ∧ ∃ A, BoundedFragment.levelCensus 3 A (fileDeclsA recs) = true ∧ coversZero A (fileDeclsA recs) = true

theorem accepted_of_yes {recs : List Rec} {budget : Nat} (h : (checkDecls recs budget).bound? = some 3) : Accepted recs :=
  (checkFileA_yes (BoundedFragmentLink.checkFileA_of_checkDecls h)).2

/-- No `~` stands in the texts of the parts of Lean's own library. Run, not proved: to look through 600,000 letters is too much for Lean's kernel. -/
def NoTilde : Prop := ∀ library ∈ leansLibraries, '~' ∉ library.toList

#guard leansLibraries.all fun library => !library.contains '~'

/-- What the program's reader says that a file declares. -/
def readBack (f : File) : Option (List Rec) := match readRecords f.bytes 20000000 with
  | .ok r => r.recs?.map (·.1)
  | .error _ => none

/-! ## A file whose `0 = 1` -/

/-- As it would stand in Lean (which has its own constants of these names):

    def «~» : Type := Prop
    def Nat.zero : «~» := ∀ p : Prop, p
    def Nat.succ : «~» → «~» := fun _ => Nat.zero
    theorem zero_is_one : ∀ P : «~» → Prop, P 0 → P 1 := fun P h => h
-/
def numbersFile : File where
  header := header
  records := [
    .name (.str 0 "~"), .name (.str 0 "Nat"), .name (.str 2 "zero"), .name (.str 2 "succ"), .name (.str 0 "zero_is_one"), .name (.str 0 "p"), .name (.str 0 "P"), .name (.str 0 "h"),
    .level (.succ 0),
    /- 0 -/ .term (.sort 1), /- 1 -/ .term (.sort 0),
    .decl (.defnD ⟨1, [], 0⟩ 1 .abbrev .safe [1]),
    /- 2 -/ .term (.const 1 []), /- 3 -/ .term (.bvar 0), /- 4 -/ .term (.forallE 6 .default 1 3),
    .decl (.defnD ⟨3, [], 2⟩ 4 .abbrev .safe [3]),
    /- 5 -/ .term (.forallE 6 .default 2 2), /- 6 -/ .term (.const 3 []), /- 7 -/ .term (.lam 6 .default 2 6),
    .decl (.defnD ⟨4, [], 5⟩ 7 .abbrev .safe [4]),
    /- 8 -/ .term (.forallE 6 .default 2 1), /- 9 -/ .term (.natVal 0), /- 10 -/ .term (.natVal 1), /- 11 -/ .term (.app 3 9), /- 12 -/ .term (.bvar 1), /- 13 -/ .term (.app 12 10),
    /- 14 -/ .term (.forallE 8 .default 11 13), /- 15 -/ .term (.forallE 7 .default 8 14), /- 16 -/ .term (.lam 8 .default 11 3), /- 17 -/ .term (.lam 7 .default 8 16),
    .decl (.thmD ⟨5, [], 15⟩ 17 [5])]

def tilde : Expr := .const "~" []

def numbersRecs : List Rec := [
  .decl (.defn ⟨"~", [], .sort (.succ .zero)⟩ (.sort .zero)),
  .decl (.defn ⟨"Nat.zero", [], tilde⟩ (.pi (.sort .zero) (.bvar 0))),
  .decl (.defn ⟨"Nat.succ", [], .pi tilde tilde⟩ (.lam tilde (.const "Nat.zero" []))),
  .decl (.thm ⟨"zero_is_one", [], .pi (.pi tilde (.sort .zero)) (.pi (.app (.bvar 0) (natLitTerm 0)) (.app (.bvar 1) (natLitTerm 1)))⟩
    (.lam (.pi tilde (.sort .zero)) (.lam (.app (.bvar 0) (natLitTerm 0)) (.bvar 0))))]

#guard numbersFile.inOrder
#guard readBack numbersFile == some numbersRecs
#guard (checkDecls numbersRecs budget).bound? == some 3

/-! ## A `Nat.add` of the file's own -/

/-- `def «~» : Type := Prop` and `def Nat.add : Type := «~»`. -/
def namesFile : File where
  header := header
  records := [
    .name (.str 0 "~"), .name (.str 0 "Nat"), .name (.str 2 "add"), .level (.succ 0),
    /- 0 -/ .term (.sort 1), /- 1 -/ .term (.sort 0),
    .decl (.defnD ⟨1, [], 0⟩ 1 .abbrev .safe [1]),
    /- 2 -/ .term (.const 1 []),
    .decl (.defnD ⟨3, [], 0⟩ 2 .abbrev .safe [3])]

def namesRecs : List Rec := [
  .decl (.defn ⟨"~", [], .sort (.succ .zero)⟩ (.sort .zero)),
  .decl (.defn ⟨"Nat.add", [], .sort (.succ .zero)⟩ tilde)]

#guard namesFile.inOrder
#guard readBack namesFile == some namesRecs
#guard (checkDecls namesRecs budget).bound? == some 3

/-! ## A projection that is not the field -/

/-- `structure Box where a : Prop` and, against Lean's rules, `def bad : Box → Prop → Prop := fun s => s.0`. -/
def boxFile : File where
  header := header
  records := [
    .name (.str 0 "Box"), .name (.str 1 "mk"), .name (.str 1 "rec"), .name (.str 0 "u"), .name (.str 0 "motive"), .name (.str 0 "t"), .name (.str 0 "a"), .name (.str 0 "bad"), .name (.str 0 "s"),
    .level (.succ 0), .level (.param 4),
    /- 0 -/ .term (.sort 1), /- 1 -/ .term (.sort 0), /- 2 -/ .term (.const 1 []), /- 3 -/ .term (.forallE 7 .default 1 2),
    /- 4 -/ .term (.sort 2), /- 5 -/ .term (.forallE 6 .default 2 4), /- 6 -/ .term (.bvar 1), /- 7 -/ .term (.const 2 []), /- 8 -/ .term (.bvar 0), /- 9 -/ .term (.app 7 8), /- 10 -/ .term (.app 6 9),
    /- 11 -/ .term (.forallE 7 .default 1 10), /- 12 -/ .term (.bvar 2), /- 13 -/ .term (.app 12 8), /- 14 -/ .term (.forallE 6 .default 2 13), /- 15 -/ .term (.forallE 2 .default 11 14),
    /- 16 -/ .term (.forallE 5 .implicit 5 15), /- 17 -/ .term (.app 6 8), /- 18 -/ .term (.lam 7 .default 1 17), /- 19 -/ .term (.lam 2 .default 11 18), /- 20 -/ .term (.lam 5 .default 5 19),
    .decl (.indD [⟨⟨1, [], 0⟩, [1], [2], false, false, false, 0, 0, 0⟩] [⟨⟨2, [], 3⟩, 0, 1, false, 1, 0⟩] [⟨⟨3, [4], 16⟩, [1], false, false, 0, 1, 1, 0, [⟨2, 1, 20⟩]⟩]),
    /- 21 -/ .term (.forallE 7 .default 1 1), /- 22 -/ .term (.forallE 9 .default 2 21), /- 23 -/ .term (.proj 1 0 8), /- 24 -/ .term (.lam 9 .default 2 23),
    .decl (.defnD ⟨8, [], 22⟩ 24 .abbrev .safe [8])]

def box : Expr := .const "Box" []
def prop : Expr := .sort .zero

/-- The declaration of `Box`, as the file says it. -/
def boxBlock : FDecl :=
  let mot : Expr := .pi box (.sort (.param "u"))
  let minor : Expr := .pi prop (.app (.bvar 1) (.app (.const "Box.mk" []) (.bvar 0)))
  .induct [⟨⟨"Box", [], .sort (.succ .zero)⟩, 0, 0, ["Box.mk"]⟩] [⟨⟨"Box.mk", [], .pi prop box⟩, "Box", 0, 1, some 0, some "Box"⟩]
    [⟨⟨"Box.rec", ["u"], .pi mot (.pi minor (.pi box (.app (.bvar 2) (.bvar 0))))⟩, 0, 1, 1, 0, false, [⟨"Box.mk", 1, .lam mot (.lam minor (.lam prop (.app (.bvar 1) (.bvar 0))))⟩]⟩]

/-- **What stands for `s.0` in `bad`**: `Box.rec (fun _ => Prop → Prop) (fun a x => a) s`. Two binders, where the premise `∀ a, motive (Box.mk a)` has one. It is the function `fun x => a`, not the field `a`. -/
def wrongProjection : Expr :=
  .mkAppN (.const "Box.rec" [.succ .zero]) ([] ++ [.lam box (.pi prop prop), lams [prop, prop] (.bvar 1), .bvar 0])

def boxRecs : List Rec := [.decl boxBlock, .decl (.defn ⟨"bad", [], .pi box (.pi prop prop)⟩ (.lam box wrongProjection))]

#guard boxFile.inOrder
-- the reader writes the right term, which is the field and has another type: so what it says of the file is not `boxRecs`, and has no yes
#guard (readBack boxFile).map (·.take 1) == some (boxRecs.take 1)
#guard readBack boxFile != some boxRecs
#guard ((readBack boxFile).map fun rs => (checkDecls rs budget).bound?) == some none
#guard (checkDecls boxRecs budget).bound? == some 3

end BoundedFragmentLinkTests.LeftOut
