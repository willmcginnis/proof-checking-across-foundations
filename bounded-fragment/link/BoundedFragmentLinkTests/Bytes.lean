/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the link package bounded-fragment/link/ 0.10.0. New: what `verifyBytes_yes` would say without one of its parts is false.
-/
import BoundedFragmentLink.Bytes

/-!
# The parts of a yes about bytes

A yes of `verifyBytes` is three things found: the bytes are what the exporter writes for the records, the declarations are what the records say, and the check of the declarations says yes. `verifyBytes_yes` has the yes for its only
hypothesis. Here: with any one of the three left out, what it says is false, each time by a file that is written out.

* `without_check_false`: the file `lieFile` declares `theorem lie : ∀ p : Prop, p := Prop`. It is written as the exporter writes and says `lieRecs`; `GoodWith` does not hold of these.
* `without_says_false`: an empty list of declarations passes the check, and `lieFile` does not say it.
* `without_bytes_false`: no export file has no bytes; an empty list of bytes is read as no records, and these pass the check.
-/

namespace BoundedFragmentLinkTests.Bytes

open Fragment Checker.Translate ProvedCore ProvedCore.ExportFile BoundedFragmentLink

/-- `theorem lie : ∀ p : Prop, p := Prop`, as an export file. -/
def lieFile : File where
  header := ⟨"lean4export", "3.1.0", "", "4.34.1"⟩
  records := [.name (.str 0 "lie"), .name (.str 0 "p"), .term (.sort 0), .term (.bvar 0), .term (.forallE 2 .default 0 1), .decl (.thmD ⟨1, [], 2⟩ 0 [1])]

def lie : FConst := ⟨"lie", [], .pi (.sort .zero) (.bvar 0)⟩
def lieRecs : List Rec := [.decl (.thm lie (.sort .zero))]

/-- Its text, for a reader's eye. -/
def lieText : String := "{\"meta\":{\"exporter\":{\"name\":\"lean4export\",\"version\":\"3.1.0\"},\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":\"\",\"version\":\"4.34.1\"}}}
{\"in\":1,\"str\":{\"pre\":0,\"str\":\"lie\"}}
{\"in\":2,\"str\":{\"pre\":0,\"str\":\"p\"}}
{\"ie\":0,\"sort\":0}
{\"bvar\":0,\"ie\":1}
{\"forallE\":{\"binderInfo\":\"default\",\"body\":1,\"name\":2,\"type\":0},\"ie\":2}
{\"thm\":{\"all\":[1],\"levelParams\":[],\"name\":1,\"type\":2,\"value\":0}}
"

#guard lieFile.text == lieText

theorem lie_inOrder : lieFile.inOrder = true := by decide

theorem lie_name : lieFile.tables.NameSays 1 "lie" := ⟨.str .anonymous "lie", .str (p := 0) rfl .anonymous, by simp [nameText, ExportFile.part]⟩

theorem lie_prop : lieFile.tables.TermSays 0 (.sort .zero) := .sort (u := 0) rfl .zero

theorem lie_says : lieFile.Says lieRecs where
  decls := .one (.thm ⟨lie_name, .nil, .forallE (x := 2) (bi := .default) (t := 0) (b := 1) rfl lie_prop (.bvar rfl)⟩ lie_prop) .nil
  apart := by
    have key : ∀ i a, lieFile.tables.NameIs i a → (i = 0 ∧ a = .anonymous) ∨ (i = 1 ∧ a = .str .anonymous "lie") ∨ (i = 2 ∧ a = .str .anonymous "p") := by
      intro i a h
      cases h with
      | anonymous => exact .inl ⟨rfl, rfl⟩
      | @str i p s P h hP =>
        match i, h with
        | 0, h =>
          obtain ⟨rfl, rfl⟩ : 0 = p ∧ "lie" = s := by simpa [File.tables, lieFile] using h
          cases hP; exact .inr (.inl ⟨rfl, rfl⟩)
        | 1, h =>
          obtain ⟨rfl, rfl⟩ : 0 = p ∧ "p" = s := by simpa [File.tables, lieFile] using h
          cases hP; exact .inr (.inr ⟨rfl, rfl⟩)
        | i + 2, h => simp [File.tables, lieFile] at h
      | @num i p n P h _ =>
        match i, h with
        | 0, h => simp [File.tables, lieFile] at h
        | 1, h => simp [File.tables, lieFile] at h
        | i + 2, h => simp [File.tables, lieFile] at h
    intro i j a b ha hb h
    rcases key i a ha with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases key j b hb with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> first | rfl | (simp [nameText, ExportFile.part] at h)

/-- What `verifyBytes_yes` concludes, at the bound 3. -/
def Concludes (bytes : ByteArray) (recs : List Rec) : Prop :=
  ∃ f : File, f.bytes = bytes ∧ (∀ g : File, g.bytes = bytes → g = f) ∧ f.inOrder = true ∧ f.Says recs ∧ @GoodWith (givenNames recs) 3 ZFSet.{4} (classesUpTo4 3 (by omega)) recs

/-- **Without the check of the declarations it is false.** -/
theorem without_check_false :
    ¬ ∀ (bytes : ByteArray) (f : File) (recs : List Rec), f.bytes = bytes → f.inOrder = true → f.Says recs → Concludes bytes recs := by
  intro H
  obtain ⟨-, -, -, -, -, h⟩ := H _ lieFile lieRecs rfl lie_inOrder lie_says
  exact @GoodWith.no_false _ 3 _ (classesUpTo4 3 (by omega)) _ h lie (.sort .zero) (.inl (by simp [lieRecs])) .all

/-- The check says yes to no declarations. -/
theorem nothing_checks : (checkDecls [] 1).bound? = some 3 := by decide +kernel

/-- **Without "the declarations are what the records say" it is false.** -/
theorem without_says_false :
    ¬ ∀ (bytes : ByteArray) (f : File) (recs : List Rec) (budget : Nat), f.bytes = bytes → f.inOrder = true → (checkDecls recs budget).bound? = some 3 → Concludes bytes recs := by
  intro H
  obtain ⟨f, hb, -, -, hs, -⟩ := H _ lieFile [] 1 rfl lie_inOrder nothing_checks
  rw [File.bytes_injective hb] at hs
  have h := hs.decls
  rw [show lieFile.tables.decls.toList = [.thmD ⟨1, [], 2⟩ 0 [1]] from rfl] at h
  cases h

/-- The file without a record. -/
def noRecords : File := ⟨⟨"", "", "", ""⟩, []⟩

theorem noRecords_says : noRecords.Says [] where
  decls := .nil
  apart := by
    have key : ∀ i a, noRecords.tables.NameIs i a → a = .anonymous := by
      intro i a h
      cases h with
      | anonymous => rfl
      | str h _ => simp [File.tables, noRecords] at h
      | num h _ => simp [File.tables, noRecords] at h
    intro i j a b ha hb _
    rw [key i a ha, key j b hb]

/-- **Without the comparison of the bytes it is false**: what was read could be anything. -/
theorem without_bytes_false :
    ¬ ∀ (bytes : ByteArray) (f : File) (recs : List Rec) (budget : Nat), f.inOrder = true → f.Says recs → (checkDecls recs budget).bound? = some 3 → Concludes bytes recs := by
  intro H
  obtain ⟨f, hb, -⟩ := H .empty noRecords [] 1 rfl noRecords_says nothing_checks
  have h := congrArg ByteArray.size hb
  have h1 : f.header.line.utf8ByteSize ≤ f.bytes.size := by
    rw [File.bytes, File.text]
    simp
  have h2 : 0 < f.header.line.utf8ByteSize := by
    unfold Header.line
    simp only [String.utf8ByteSize_append]
    have : 0 < "{\"meta\":{\"exporter\":{\"name\":".utf8ByteSize := by decide
    omega
  rw [show ByteArray.empty.size = 0 from rfl] at h
  omega

end BoundedFragmentLinkTests.Bytes
