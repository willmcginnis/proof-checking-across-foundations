/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.11.2 (2026-12-23; first written for 0.7.1). Elaborated alone (`lake env lean ProvedCoreTests/EveryFileCommand.lean`, after
`lake build ProvedCoreMain`) by verify-tests/run.sh; no library and no executable builds it.

The command `verify` calls the function the theorem for every file is about, for a file with neither an axiom nor a quotient constant: `verifyFile` is, by definition, the reader, which can
decline a file itself, a look at the header, and then `ProvedCore.checkFile ProvedCore.verifyBounds`. For a file that was read and translated and whose header was taken, its exit code is
0 exactly when that call says yes (`verifyReport_code`); with a header that is not taken it is never 0 (`headerProblem_code`). Of the
exit code of a file that could not be read or translated nothing is proved here: it is the reader's.

(0.10.0; 0.11.0) With an axiom or Lean's quotient constants in the file it is `ProvedCore.checkFileA ProvedCore.verifyBounds`, over the records read, that the theorem
`BoundedFragmentLink.verifyWith_yes` is about: the same is proved of its report, and that a yes prints the name of every axiom of the file, and of the quotient
constants when it has them.
-/
import ProvedCoreMain

/-- What `verify` does with a file, spelled out: the reader, the header, then `checkFile` on what was read, or `checkFileA` when the file has an
axiom or a quotient constant. -/
theorem verifyFile_eq (path : String) (budget : Nat) (list : Bool) :
    verifyFile path budget list = (do
      match ← ProvedCore.Reader.readFileA path with
      | .error o => pure o
      | .ok rd =>
        match headerProblem rd.file.header, rd.tr with
        | some o, _ => pure o
        | none, .ok r =>
          if rd.hasGiven then
            pure (verifyReportA (ProvedCore.Reader.toRecs rd.marks r.decls.toList)
              (ProvedCore.checkFileA ProvedCore.verifyBounds (ProvedCore.Reader.toRecs rd.marks r.decls.toList) budget) list rd.lastQuot)
          else pure (verifyReport r.decls.toList (ProvedCore.checkFile ProvedCore.verifyBounds r.decls.toList budget) list)
        | none, .error e =>
          if rd.hasGiven then
            let s := ProvedCore.summarizeA (ProvedCore.runA (ProvedCore.Reader.toRecs rd.marks e.done.toList) budget) false
            pure (if s.code == 1 then ⟨1, s.first :: "bound: none" :: s.detail⟩
              else ⟨2, [s!"DECLINED: a projection could not be rewritten: {e.msg}", "bound: none"]⟩)
          else
            let s := ProvedCore.checkTranslated (.error e) false budget
            pure ⟨if s.code == 0 then 2 else s.code, s.first :: "bound: none" :: s.detail⟩) := rfl

/-- How many of the file's records one of the core's stands for: the quotient constants are four. -/
def fileRecords : ProvedCore.Rec → Nat
  | .quot _ => 4
  | _ => 1

open ProvedCore.Reader in
theorem quotRuns_cons {a : String} {ms : List Mark} (h : quotRuns (.quot a :: ms) = true) :
    ∃ b c d ms', ms = .quot b :: .quot c :: .quot d :: ms' ∧ quotRuns ms' = true := by
  unfold quotRuns at h
  split at h
  · rename_i heq
    cases heq
    rw [Bool.and_eq_true] at h
    exact ⟨_, _, _, _, rfl, h.2⟩
  · cases h
  · rename_i h1 heq
    cases heq
    exact absurd rfl (h1 a)
  · rename_i heq; cases heq

open ProvedCore.Reader in
/-- No record is lost on the way back from the stand-ins: where the quotient records stand in runs of four (`quotRuns`, else the file is declined), the
core's records stand for as many of the file's as were read. -/
theorem toRecs_length : ∀ (n : Nat) (ms : List Mark) (ds : List Checker.Translate.FDecl), ds.length ≤ n → ms.length = ds.length → quotRuns ms = true →
    ((toRecs ms ds).map fileRecords).sum = ds.length
  | _, [], [], _, _, _ => rfl
  | _, [], _ :: _, _, h, _ => by simp at h
  | _, _ :: _, [], _, h, _ => by simp at h
  | 0, _, _ :: _, h, _, _ => by simp at h
  | n + 1, m :: ms, d :: ds, h0, h1, h2 => by
    simp only [List.length_cons, Nat.add_le_add_iff_right, Nat.add_right_cancel_iff] at h0 h1
    cases m with
    | decl =>
      have h := toRecs_length n ms ds h0 h1 (by simpa [quotRuns] using h2)
      simp [toRecs, fileRecords, h, Nat.add_comm]
    | ax =>
      have h := toRecs_length n ms ds h0 h1 (by simpa [quotRuns] using h2)
      cases d <;> simp [toRecs, fileRecords, h, Nat.add_comm]
    | quot k =>
      obtain ⟨_, _, _, ms', rfl, h3⟩ := quotRuns_cons h2
      match ds, h0, h1 with
      | d2 :: d3 :: d4 :: ds, h0, h1 =>
        simp only [List.length_cons] at h0 h1
        have h := toRecs_length n ms' ds (by omega) (by omega) h3
        simp only [toRecs, List.map_cons, List.sum_cons, fileRecords, h, List.length_cons]
        omega

/-- **Exit code 0 is the yes of `checkFile`**, for a file that was read and translated and whose header was taken. -/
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

/-- (0.10.0) **Exit code 0 is the yes of `checkFileA`**, for a file with axioms. -/
theorem verifyReportA_code (fs : List ProvedCore.Rec) (r : ProvedCore.FileCheckA) (list : Bool) (last : Option String) :
    (verifyReportA fs r list last).code = 0 ↔ ∃ N, r.bound? = some N := by
  unfold verifyReportA
  cases r.bound? with
  | some N => simp
  | none =>
    simp only [reduceCtorEq, exists_false, iff_false]
    split
    · exact (by decide : (2 : UInt32) ≠ 0)
    · rename_i h
      simpa using h

/-- (0.10.0) A yes to a file with given constants prints the bound, and the axioms among the names the function answered, on a line of their own; and
so the quotient constants, when they are among them. -/
theorem verifyReportA_bound (fs : List ProvedCore.Rec) (r : ProvedCore.FileCheckA) (list : Bool) (last : Option String) (N : Nat) (h : r.bound? = some N) :
    s!"bound: {N}" ∈ (verifyReportA fs r list last).lines ∧ s!"axioms: {axiomsWord r.given}" ∈ (verifyReportA fs r list last).lines ∧
      ((r.given.filter ProvedCore.quotNames.contains).isEmpty = false →
        s!"quotient constants: {", ".intercalate (r.given.filter ProvedCore.quotNames.contains)}" ∈ (verifyReportA fs r list last).lines) := by
  refine ⟨by simp [verifyReportA, h], by simp [verifyReportA, h], fun hq => ?_⟩
  simp only [verifyReportA, h, hq]
  simp

/-- (0.10.0) Among those names is that of every axiom of the file; (0.11.0) and the four quotient constants, when it has them. -/
theorem checkFileA_given (bounds : List Nat) (fs : List ProvedCore.Rec) (budget : Nat) :
    (∀ c, ProvedCore.Rec.ax c ∈ fs → c.name ∈ (ProvedCore.checkFileA bounds fs budget).given) ∧
      ∀ cs, ProvedCore.Rec.quot cs ∈ fs → ∀ n ∈ ProvedCore.quotNames, n ∈ (ProvedCore.checkFileA bounds fs budget).given :=
  ⟨fun _ hc => List.mem_flatMap.2 ⟨_, hc, List.mem_singleton_self _⟩, fun _ hc _ hn => List.mem_flatMap.2 ⟨_, hc, hn⟩⟩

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
#print axioms toRecs_length
#print axioms verifyReportA_code
#print axioms verifyReportA_bound
#print axioms checkFileA_given
