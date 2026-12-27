/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of zf-wider 0.4.0, the package zf-wider/subject/ 0.1.0.
-/
import ZfWiderSubject.Part1
import ZfWiderSubject.Part2
import ZfWiderSubject.Part3

/-!
# The file is accepted, record after record

`star2_5_checks`: every record passes con-leche's judgments in the environment of those before it, at every level oracle. No compiled program of ours is trusted for it.
-/

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open KernelAcceptance.Producer in
#assemble_file ZfWiderSubject.File.recs into ZfWiderSubject.File

namespace ZfWiderSubject

open Fragment ProvedCore

theorem checks_append [LevelOracle] {E : Env} {ds es : List Decl} (h : Checks E ds) : Checks (applyAll ds E) es → Checks E (ds ++ es) := by
  induction h with
  | nil => exact id
  | cons hd _ ih => exact fun h' => .cons hd (ih h')

/-- A file of declarations alone whose records are accepted is a checked list. -/
theorem checks_of_fileOk [o : LevelOracle] : ∀ {ds : List Checker.Translate.FDecl} {q : Bool} {E : Env},
    FileOk q E (ds.map Rec.decl) → Checks E (ds.flatMap fun d => toDecls d .accepted)
  | [], _, _, _ => .nil
  | d :: ds, _, _, h => by
    rw [List.map_cons] at h
    cases h with
    | cons h1 h2 => exact checks_append (h1.1 o) (checks_of_fileOk h2)

/-- And its blocks agree with their records on the fields that `BlockMatches` compares. -/
theorem blocks_of_fileOk : ∀ {ds : List Checker.Translate.FDecl} {q : Bool} {E : Env}, FileOk q E (ds.map Rec.decl) →
    ∀ types ctors recs, Checker.Translate.FDecl.induct types ctors recs ∈ ds → ∃ S, specOfE types ctors recs = .ok S ∧ BlockMatches types ctors recs S
  | d :: ds, _, _, h, types, ctors, recs, hm => by
    rw [List.map_cons] at h
    cases h with
    | cons h1 h2 =>
      rcases List.mem_cons.1 hm with rfl | hm
      · exact h1.2.1
      · exact blocks_of_fileOk h2 types ctors recs hm

/-- **The declarations of the file**, as con-leche's fragment has them. -/
noncomputable abbrev star2_5 : List Decl := File.decls.flatMap fun d => toDecls d .accepted

/-- Each record is accepted in the environment of those before it: by the three parts, each record's derivation checked by Lean's kernel. -/
theorem star2_5_fileOk : FileOk false Env.empty (File.decls.map Rec.decl) := File.recs_eq ▸ File.fileOk0

/-- **They pass con-leche's checks**, one after another from the empty environment, at every level oracle. -/
theorem star2_5_checks (o : LevelOracle) : @Checks o Env.empty star2_5 :=
  @checks_of_fileOk o File.decls false Env.empty star2_5_fileOk

end ZfWiderSubject
