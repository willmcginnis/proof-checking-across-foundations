/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.9.0 (2026-12-23). Elaborated alone (`lake env lean ProvedCoreTests/EveryFileCommand.lean`, after
`lake build ProvedCoreMain`) by verify-tests/run.sh; no library and no executable builds it.

The command `verify` runs the function the theorem for every file is about: `verifyFile` is, by definition, the reader
followed by `ProvedCore.checkFile ProvedCore.verifyBounds`. For a file that was read and whose header was taken, its exit code is
0 exactly when that call says yes (`verifyReport_code`); with a header that is not taken it is never 0 (`headerProblem_code`). Of the
exit code of a file that could not be read nothing is proved here: it is the reader's.
-/
import ProvedCoreMain

/-- What `verify` does with a file, spelled out: the reader, the header, then `checkFile` on what was read. -/
theorem verifyFile_eq (path : String) (budget : Nat) (list : Bool) :
    verifyFile path budget list = (do
      match ← ProvedCore.Reader.readFile path with
      | .ok (f, _, tr) =>
        match headerProblem f.header, tr with
        | some o, _ => pure o
        | none, .ok r =>
          pure (verifyReport r.decls.toList (ProvedCore.checkFile ProvedCore.verifyBounds r.decls.toList budget) list)
        | none, .error e =>
          let s := ProvedCore.checkTranslated (.error e) false budget
          pure ⟨if s.code == 0 then 2 else s.code, s.first :: "bound: none" :: s.detail⟩
      | .error o => pure o) := rfl

/-- **Exit code 0 is the yes of `checkFile`**, for a file that was read and whose header was taken. -/
theorem verifyReport_code (decls : List Checker.Translate.FDecl) (r : ProvedCore.FileCheck) (list : Bool) :
    (verifyReport decls r list).code = 0 ↔ ∃ N, r.bound? = some N := by
  unfold verifyReport
  cases r.bound? with
  | some N => simp
  | none =>
    simp only [reduceCtorEq, exists_false, iff_false]
    split
    · exact (by decide : (2 : UInt32) ≠ 0)
    · rename_i h
      simpa using h

/-- A header that is not taken never gives exit code 0. -/
theorem headerProblem_code (h : Option String) (o : Outcome) (ho : headerProblem h = some o) : o.code ≠ 0 := by
  intro h0
  unfold headerProblem at ho
  repeat' split at ho
  all_goals cases ho
  · exact absurd (show (3 : UInt32) = 0 from h0) (by decide)
  · exact absurd (show (2 : UInt32) = 0 from h0) (by decide)
  · exact absurd (show (2 : UInt32) = 0 from h0) (by decide)

/-- A yes prints the bound the function answered. -/
theorem verifyReport_bound (decls : List Checker.Translate.FDecl) (r : ProvedCore.FileCheck) (list : Bool) (N : Nat)
    (h : r.bound? = some N) : s!"bound: {N}" ∈ (verifyReport decls r list).lines := by
  simp [verifyReport, h]

/-- With `--list`, a yes prints every theorem of the file by its name. -/
theorem verifyReport_list (decls : List Checker.Translate.FDecl) (r : ProvedCore.FileCheck) (N : Nat)
    (h : r.bound? = some N) (c : Checker.Translate.FConst) (v : Fragment.Expr)
    (hm : Checker.Translate.FDecl.thm c v ∈ decls) : s!"theorem: {c.name}" ∈ (verifyReport decls r true).lines := by
  have h1 : c.name ∈ ProvedCore.theoremNames decls := List.mem_filterMap.2 ⟨_, hm, rfl⟩
  have h2 : s!"theorem: {c.name}" ∈ (ProvedCore.theoremNames decls).map fun t => s!"theorem: {t}" :=
    List.mem_map.2 ⟨_, h1, rfl⟩
  simp only [verifyReport, h, ite_true]
  exact List.mem_append_right _ h2

/-! The header, on lines as they occur. -/

-- as lean4export writes it, with other members and with white space between the tokens
#guard headerFormat "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}" == some "3.1.0"
#guard headerFormat " {\"meta\": {\"exporter\": {\"version\": \"0\"}, \"format\": {\"version\" : \"99.0.0\"}}} " == some "99.0.0"
-- (0.7.4) white space inside the string is part of the version
#guard headerFormat "{\"meta\":{\"format\":{\"version\":\"3. 1.0\"}}}" == some "3. 1.0"
#guard (headerProblem (some "{\"meta\":{\"format\":{\"version\":\"3. 1.0\"}}}")).isSome
#guard (headerProblem (some "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}")).isNone
-- a version elsewhere only; there and at its place; the text inside a string (which is no second version)
#guard headerFormat "{\"meta\":{\"exporter\":{\"format\":{\"version\":\"3.1.0\"}}}}" == none
#guard headerFormat "{\"meta\":{\"exporter\":[{\"format\":{\"version\":\"3.1.0\"}}],\"format\":{\"version\":\"3.1.0\"}}}" == none
#guard headerFormat "{\"format\":{\"version\":\"3.1.0\"}}" == none
#guard headerFormat "{\"meta\":{\"note\":\"\\\"format\\\":{\\\"version\\\":\\\"3.1.0\\\"}\"}}" == none
#guard headerFormat "{\"meta\":{\"note\":\"\\\"format\\\":{\\\"version\\\":\\\"9\\\"}\",\"format\":{\"version\":\"3.1.0\"}}}" == some "3.1.0"
-- a member twice, at each step of the path; a version that is no string; no JSON; something after the object
#guard headerFormat "{\"meta\":{\"format\":{\"version\":\"3.1.0\",\"version\":\"3.1.0\"}}}" == none
#guard headerFormat "{\"meta\":{\"format\":{\"version\":\"3.1.0\"},\"format\":{\"version\":\"3.1.0\"}}}" == none
#guard headerFormat "{\"meta\":{\"format\":{\"version\":\"3.1.0\"},\"format\":7}}" == none
#guard headerFormat "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}},\"meta\":{}}" == none
#guard headerFormat "{\"meta\":{\"format\":{\"version\":3.1}}}" == none
#guard headerFormat "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}" == none
#guard headerFormat "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}} 1" == none

#print axioms verifyFile_eq
#print axioms verifyReport_code
#print axioms headerProblem_code
#print axioms verifyReport_bound
#print axioms verifyReport_list
