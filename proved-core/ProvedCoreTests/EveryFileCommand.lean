/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.16.0 (2026-12-24; first written for 0.7.1; 0.15.0: the two kinds of yes). Elaborated alone (`lake env lean ProvedCoreTests/EveryFileCommand.lean`, after
`lake build ProvedCoreMain`) by verify-tests/run.sh; no library and no executable builds it.

The command `verify` runs the function the theorem about the bytes of a file is about: `verifyFile` is, by definition, the bytes of the file given to `ProvedCore.verifyBytes`, and its answer
printed. **Exit code 0 is a yes of that function** (`verify_exit`; any other is 1, 2 or 3), for whatever bytes were read; and a yes to a file whose header is taken is exit code 0 (`verify_exit_of_yes`).
(0.15.0) There are two kinds of yes, by con-leche's rules (`bound?`) and with structure eta (`boundEta?`). Never both (`one_kind`); the exit code is 0 for either, and the first line tells which (`verify_yes_lines`).

(0.12.0) Until 0.11.2 the command read the file and called `checkFile` or `checkFileA`, whose theorems are about declarations. Of the reports of these two, which the command still prints, the same is proved as before.
-/
import ProvedCoreMain

/-- What `verify` does with a file: its bytes, `ProvedCore.verifyBytes`, the report. -/
theorem verifyFile_eq (path : String) (budget : Nat) (list : Bool) :
    verifyFile path budget list = (do
      match ← EIO.toBaseIO (IO.FS.readBinFile path) with
      | .ok bytes => pure (bytesReport bytes (ProvedCore.verifyBytes bytes budget) budget list)
      | .error e => pure ⟨3, [s!"ERROR: cannot read {path}: {e}"]⟩) := rfl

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
theorem verifyReport_code (decls : List Checker.Translate.FDecl) (r : ProvedCore.FileCheck) (list : Bool) (k : YesKind := .conLeche .none) :
    (verifyReport decls r list k).code = 0 ↔ ∃ N, r.bound? = some N := by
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
theorem verifyReportA_code (fs : List ProvedCore.Rec) (r : ProvedCore.FileCheckA) (list : Bool) (last : Option String) (k : YesKind := .conLeche .none) :
    (verifyReportA fs r list last k).code = 0 ↔ ∃ N, r.bound? = some N := by
  unfold verifyReportA
  cases r.bound? with
  | some N => simp
  | none =>
    simp only [reduceCtorEq, exists_false, iff_false]
    split
    · exact (by decide : (2 : UInt32) ≠ 0)
    · rename_i h
      simpa using h

/-- (0.18.0) The same for a file with opaque constants. -/
theorem hidingReport_code (fs : List ProvedCore.Rec) (r : ProvedCore.FileCheckA) (list : Bool) (last : Option String) (k : YesKind) :
    (hidingReport fs r list last k).code = 0 ↔ ∃ N, r.bound? = some N := by
  unfold hidingReport
  split
  · rename_i n h _
    exact (verifyReport_code _ { st := ProvedCore.St.empty, bound? := some n } list k).trans ⟨fun _ => ⟨n, h⟩, fun _ => ⟨n, rfl⟩⟩
  · exact verifyReportA_code fs r list last k

theorem checkedReport_code (rd : ProvedCore.ReadBytes) (list : Bool) (a : After) (c : ProvedCore.DeclsChecked) : (checkedReport rd list a c).code = 0 ↔ ∃ N, c.bound? = some N := by
  cases c with
  | plain ds r => exact verifyReport_code ds r list _
  | given r => exact verifyReportA_code _ r list _ _
  | hidden r => exact hidingReport_code _ r list _ _

theorem stoppedReport_code (rd : ProvedCore.Reader.ReadA) (budget : Nat) : (stoppedReport rd budget).code ≠ 0 := by
  unfold stoppedReport
  split
  · exact (by decide : (2 : UInt32) ≠ 0)
  · split
    · simp only
      split
      · exact (by decide : (1 : UInt32) ≠ 0)
      · exact (by decide : (2 : UInt32) ≠ 0)
    · simp only
      split
      · exact (by decide : (2 : UInt32) ≠ 0)
      · rename_i h; simpa using h

theorem refusal_code (o : Outcome) : (refusal o).code = 1 ∨ (refusal o).code = 2 ∨ (refusal o).code = 3 := by
  unfold refusal
  split
  · rename_i h; exact h.elim .inl fun h => .inr (.inl h)
  · exact .inr (.inr rfl)

theorem etaReport_code (a : After) (fs : List ProvedCore.Rec) (needed more : List String) (n : Nat) (list : Bool) (last : Option String) : (etaReport a fs needed more n list last).code = 0 := by
  unfold etaReport
  split
  · exact (verifyReport_code _ _ list _).2 ⟨n, rfl⟩
  · exact (verifyReportA_code _ _ list last _).2 ⟨n, rfl⟩

/-- (0.14.0) What the report is: a refusal; or the report of a yes for the declarations that were checked, at the bound that was found; (0.15.0) or the report of a yes with structure eta. -/
theorem bytesReport_cases (bytes : ByteArray) (budget : Nat) (list : Bool) (r : ProvedCore.BytesCheck) :
    (∃ o, bytesReport bytes r budget list = refusal o) ∨
      (∃ rd c M N, r.read = .ok rd ∧ r.checked = some c ∧ r.bound? = some M ∧ c.bound? = some N ∧ headerProblem rd.old.file.header = none ∧ bytesReport bytes r budget list = checkedReport rd list (.of r budget) c) ∨
      ∃ rd recs e N, r.read = .ok rd ∧ rd.recs? = some recs ∧ r.boundEta? = some N ∧ r.eta = some e ∧ headerProblem rd.old.file.header = none ∧ bytesReport bytes r budget list = etaReport (.of r budget) recs.1 e.needed (etaCostLines budget e.cost) N list rd.old.lastQuot := by
  unfold bytesReport
  split
  · exact .inl ⟨_, rfl⟩
  · rename_i rd hr
    split
    · exact .inl ⟨_, rfl⟩
    · exact .inl ⟨_, rfl⟩
    · rename_i c hp hc
      split
      · rename_i N e recs hN he hs; exact .inr (.inr ⟨rd, recs, e, N, hr, hs, hN, he, hp, rfl⟩)
      · split
        · rename_i M N hM hN; exact .inr (.inl ⟨rd, c, M, N, hr, hc, hM, hN, hp, rfl⟩)
        · exact .inl ⟨_, rfl⟩
        · split
          · exact .inl ⟨_, rfl⟩
          · exact .inl ⟨_, rfl⟩

/-- (0.15.0) **A file gets one kind of yes at most.** -/
theorem one_kind (bytes : ByteArray) (budget : Nat) : (ProvedCore.verifyBytes bytes budget).bound? = none ∨ (ProvedCore.verifyBytes bytes budget).boundEta? = none := by
  cases h : (ProvedCore.verifyBytes bytes budget).bound? with
  | none => exact .inl rfl
  | some N =>
    refine .inr ?_
    unfold ProvedCore.verifyBytes at h ⊢
    split at h
    · cases h
    · split at h
      · cases h
      · simp only at h ⊢
        split at h
        · split <;> rfl
        · split at h
          · split at h
            · split at h <;> cases h
            · cases h
          · cases h
        · cases h

/-- (0.14.0) **The exit code is 0, 1, 2 or 3, and 0 only for a yes of `verifyBytes`**, by con-leche's rules or (0.15.0) with structure eta, to the bytes that were read (`BoundedFragmentLink.verifyBytes_means` and `verifyBytes_means_eta` speak of
them), whatever the reader and the reports answer. So its low byte, which is all that a shell sees, is 0 only for a yes. -/
theorem verify_exit (bytes : ByteArray) (budget : Nat) (list : Bool) :
    ((bytesReport bytes (ProvedCore.verifyBytes bytes budget) budget list).code = 0 ∧
        ((∃ N, (ProvedCore.verifyBytes bytes budget).bound? = some N) ∨ ∃ N, (ProvedCore.verifyBytes bytes budget).boundEta? = some N)) ∨
      (bytesReport bytes (ProvedCore.verifyBytes bytes budget) budget list).code ∈ [1, 2, 3] := by
  rcases bytesReport_cases bytes budget list (ProvedCore.verifyBytes bytes budget) with ⟨o, ho⟩ | ⟨rd, c, M, N, -, -, hM, hN, -, ho⟩ | ⟨rd, recs, e, N, -, -, hN, -, -, ho⟩
  · right; rw [ho]; rcases refusal_code o with h | h | h <;> simp [h]
  · left; exact ⟨by rw [ho]; exact (checkedReport_code rd list _ c).2 ⟨N, hN⟩, .inl ⟨M, hM⟩⟩
  · left; exact ⟨by rw [ho]; exact etaReport_code _ _ _ _ _ _ _, .inr ⟨N, hN⟩⟩

theorem verify_exit_low_byte (bytes : ByteArray) (budget : Nat) (list : Bool) (h : (bytesReport bytes (ProvedCore.verifyBytes bytes budget) budget list).code.toNat % 256 = 0) :
    (∃ N, (ProvedCore.verifyBytes bytes budget).bound? = some N) ∨ ∃ N, (ProvedCore.verifyBytes bytes budget).boundEta? = some N := by
  rcases verify_exit bytes budget list with h1 | h1
  · exact h1.2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with h1 | h1 | h1 <;> rw [h1] at h <;> exact absurd h (by decide)

/-- (0.14.0) **`verify` prints the lines of that report and ends with its code.** (Each line goes through `ProvedCore.escapeText`, which is not proved to keep what it says.) -/
theorem main_verify (args : List String) (list : Bool) (budget : Nat) (path : String) (h : checkArgs false defaultBudget args = some (list, budget, path)) :
    main ("verify" :: args) = (do
      let o ← verifyFile path budget list
      for l in o.lines do IO.println (ProvedCore.escapeText l)
      pure o.code) := by
  simp only [main, h]

/-- (0.14.0) What a yes was: declarations read, checked at the bound that is answered; and the report is theirs, for a file whose header states the format version this program knows. (A yes to a file whose header is not taken does not occur: the bytes
are then not what the exporter writes. That is not proved here.) -/
theorem bytesReport_of_yes (bytes : ByteArray) (budget : Nat) (list : Bool) {N : Nat} (h : (ProvedCore.verifyBytes bytes budget).bound? = some N)
    (hh : ∀ rd, (ProvedCore.verifyBytes bytes budget).read = .ok rd → headerProblem rd.old.file.header = none) :
    ∃ (rd : ProvedCore.ReadBytes) (recs : {recs : List ProvedCore.Rec // rd.file.Says recs}), (ProvedCore.verifyBytes bytes budget).read = .ok rd ∧ rd.recs? = some recs ∧ (ProvedCore.checkHiding rd.hidden.1 recs.1 budget).bound? = some N ∧
      bytesReport bytes (ProvedCore.verifyBytes bytes budget) budget list = checkedReport rd list (.of (ProvedCore.verifyBytes bytes budget) budget) (ProvedCore.checkHiding rd.hidden.1 recs.1 budget) := by
  unfold ProvedCore.verifyBytes at h hh ⊢
  split at h
  · cases h
  · rename_i r hr
    split at h
    · cases h
    · rename_i recs hrecs
      simp only [hr, hrecs] at hh ⊢
      simp only at h
      split at h
      · rename_i hc hw
        split at h
        · rename_i hk
          cases h
          simp only [hc, hw, hk] at hh ⊢
          have h1 := hh r rfl
          refine ⟨r, recs, rfl, hrecs, hc, ?_⟩
          simp only [bytesReport, h1, hc]
        · cases h
      · split at h
        · split at h
          · split at h <;> cases h
          · cases h
        · cases h
      · cases h

/-- (0.15.0) What a yes with structure eta was, and what is printed. -/
theorem bytesReport_of_yesEta (bytes : ByteArray) (budget : Nat) (list : Bool) {N : Nat} (h : (ProvedCore.verifyBytes bytes budget).boundEta? = some N)
    (hh : ∀ rd, (ProvedCore.verifyBytes bytes budget).read = .ok rd → headerProblem rd.old.file.header = none) :
    ∃ (rd : ProvedCore.ReadBytes) (recs : {recs : List ProvedCore.Rec // rd.file.Says recs}) (e : ProvedCore.EtaCheck), (ProvedCore.verifyBytes bytes budget).read = .ok rd ∧ rd.recs? = some recs ∧
      ProvedCore.checkEta rd.hidden.1 recs.1 budget (ProvedCore.checkHiding rd.hidden.1 recs.1 budget) rfl = some e ∧ e.bound? = some N ∧
      bytesReport bytes (ProvedCore.verifyBytes bytes budget) budget list = etaReport (.of (ProvedCore.verifyBytes bytes budget) budget) recs.1 e.needed (etaCostLines budget e.cost) N list rd.old.lastQuot := by
  unfold ProvedCore.verifyBytes at h hh ⊢
  split at h
  · cases h
  · rename_i r hr
    split at h
    · cases h
    · rename_i recs hrecs
      simp only [hr, hrecs] at hh ⊢
      simp only at h
      split at h
      · split at h <;> cases h
      · rename_i hc hw
        split at h
        · rename_i e he
          split at h
          · rename_i N' hN
            split at h
            · rename_i hk
              cases h
              simp only [hc, hw, he, hN, hk] at hh ⊢
              have h1 := hh r rfl
              refine ⟨r, recs, e, rfl, hrecs, he, hN, ?_⟩
              simp only [bytesReport, h1, hrecs]
            · cases h
          · cases h
        · cases h
      · cases h

/-- (0.12.0) And a yes is exit code 0. -/
theorem verify_exit_of_yes (bytes : ByteArray) (budget : Nat) (list : Bool) {N : Nat} (h : (ProvedCore.verifyBytes bytes budget).bound? = some N)
    (hh : ∀ rd, (ProvedCore.verifyBytes bytes budget).read = .ok rd → headerProblem rd.old.file.header = none) :
    (bytesReport bytes (ProvedCore.verifyBytes bytes budget) budget list).code = 0 := by
  obtain ⟨rd, recs, -, -, hb, ho⟩ := bytesReport_of_yes bytes budget list h hh
  rw [ho]; exact (checkedReport_code rd list _ _).2 ⟨N, hb⟩

/-- (0.15.0) And so is a yes with structure eta. -/
theorem verify_exit_of_yesEta (bytes : ByteArray) (budget : Nat) (list : Bool) {N : Nat} (h : (ProvedCore.verifyBytes bytes budget).boundEta? = some N)
    (hh : ∀ rd, (ProvedCore.verifyBytes bytes budget).read = .ok rd → headerProblem rd.old.file.header = none) :
    (bytesReport bytes (ProvedCore.verifyBytes bytes budget) budget list).code = 0 := by
  obtain ⟨rd, recs, e, -, -, -, -, ho⟩ := bytesReport_of_yesEta bytes budget list h hh
  rw [ho]; exact etaReport_code _ _ _ _ _ _ _

/-- (0.10.0) A yes to a file with given constants prints the bound, and the axioms among the names the function answered, on a line of their own; and
so the quotient constants, when they are among them. -/
theorem verifyReportA_bound (fs : List ProvedCore.Rec) (r : ProvedCore.FileCheckA) (list : Bool) (last : Option String) (N : Nat) (h : r.bound? = some N) :
    s!"bound: {N}" ∈ (verifyReportA fs r list last).lines ∧ s!"axioms: {axiomsWord r.given}" ∈ (verifyReportA fs r list last).lines ∧
      ((r.given.filter ProvedCore.quotNames.contains).isEmpty = false →
        s!"quotient constants: {", ".intercalate (r.given.filter ProvedCore.quotNames.contains)}" ∈ (verifyReportA fs r list last).lines) := by
  refine ⟨by simp [verifyReportA, h], by simp [verifyReportA, h], fun hq => ?_⟩
  simp only [verifyReportA, h, hq]
  simp

/-- (0.13.0) With `--list`, such a yes too prints every theorem of the file by its name. -/
theorem verifyReportA_list (fs : List ProvedCore.Rec) (r : ProvedCore.FileCheckA) (last : Option String) (N : Nat) (h : r.bound? = some N) (c : Checker.Translate.FConst) (v : Fragment.Expr)
    (hm : ProvedCore.Rec.decl (.thm c v) ∈ fs) : s!"theorem: {c.name}" ∈ (verifyReportA fs r true last).lines := by
  have h0 : Checker.Translate.FDecl.thm c v ∈ ProvedCore.declsOf fs := List.mem_filterMap.2 ⟨_, hm, rfl⟩
  have h1 : c.name ∈ ProvedCore.theoremNames (ProvedCore.declsOf fs) := List.mem_filterMap.2 ⟨_, h0, rfl⟩
  simp only [verifyReportA, h, ite_true]
  exact List.mem_append_right _ (List.mem_map.2 ⟨_, h1, rfl⟩)

/-- (0.10.0) Among those names is that of every axiom of the file; (0.11.0) and the four quotient constants, when it has them. -/
theorem checkFileA_given (bounds : List Nat) (fs : List ProvedCore.Rec) (budget : Nat) :
    (∀ c, ProvedCore.Rec.ax c ∈ fs → c.name ∈ (ProvedCore.checkFileA bounds fs budget).given) ∧
      ∀ cs, ProvedCore.Rec.quot cs ∈ fs → ∀ n ∈ ProvedCore.quotNames, n ∈ (ProvedCore.checkFileA bounds fs budget).given :=
  ⟨fun _ hc => List.mem_flatMap.2 ⟨_, hc, List.mem_singleton_self _⟩, fun _ hc _ hn => List.mem_flatMap.2 ⟨_, hc, hn⟩⟩

/-! ## Which lines a yes has, and that it has no other of their kind (0.14.1; 0.14.2: as lists) -/

def first (s : String) : Option Char := s.toList.head?

theorem first_append (a b : String) : first (a ++ b) = (first a).or (first b) := by
  simp only [first, String.toList_append]
  cases a.toList <;> simp

/-- Does the line begin with `k`? -/
def begins (k line : String) : Bool := k.toList.isPrefixOf line.toList

theorem begins_not {k line : String} {c d : Char} {r : List Char} (hk : k.toList = c :: r) (hl : first line = some d) (h : c ≠ d) : begins k line = false := by
  unfold begins first at *
  cases hx : line.toList with
  | nil => rw [hk]; rfl
  | cons x xs => rw [hx] at hl; cases hl; rw [hk]; simp [List.isPrefixOf, h]

theorem begins_self (k t x : String) (h : begins k t = true) : begins k (t ++ x) = true := by
  unfold begins at *
  rw [String.toList_append, List.isPrefixOf_iff_prefix] at *
  exact h.trans (List.prefix_append _ _)

/-- The names of the axioms among the given constants, as the line of the axioms has them. -/
theorem axiomsWord_eq (names : List String) :
    axiomsWord names = if names.filter (!ProvedCore.quotNames.contains ·) = [] then "none" else ", ".intercalate (names.filter (!ProvedCore.quotNames.contains ·)) := by
  unfold axiomsWord
  generalize names.filter (!ProvedCore.quotNames.contains ·) = l
  cases l <;> simp

/-- The four kinds of line that say what a yes is about, in `lines`, each with all of its kind, in order: the bound `N`; the names `thms` of the theorems; and, when there are names `named` of axioms and quotient constants, those of the axioms, and
those of the quotient constants if they are among them. -/
structure YesLines (lines : List String) (N : Nat) (thms named : List String) : Prop where
  bound : lines.filter (begins "bound:") = ["bound: " ++ toString N]
  theoremLines : lines.filter (begins "theorem:") = thms.map ("theorem: " ++ ·)
  axiomLine : lines.filter (begins "axioms:") = if named = [] then [] else ["axioms: " ++ axiomsWord named]
  quotientLine : lines.filter (begins "quotient constants:") =
    if named.filter ProvedCore.quotNames.contains = [] then [] else ["quotient constants: " ++ ", ".intercalate (named.filter ProvedCore.quotNames.contains)]

theorem filter_none {p : String → Bool} {l : List String} (h : ∀ x ∈ l, p x = false) : l.filter p = [] := List.filter_eq_nil_iff.2 fun x hx => by simp [h x hx]

theorem filter_ite {p : String → Bool} (c : Prop) [Decidable c] (x : String) : (if c then [] else [x]).filter p = if c then [] else [x].filter p := by split <;> rfl

/-- A line of none of the four kinds, by its first letter. -/
def Other (l : String) : Prop := ∃ d, first l = some d ∧ d ≠ 'b' ∧ d ≠ 't' ∧ d ≠ 'a' ∧ d ≠ 'q'

theorem yesLines_of {lines : List String} {N : Nat} {thms named front mid back : List String}
    (h : lines = front ++ ["bound: " ++ toString N] ++ (if named = [] then [] else ["axioms: " ++ axiomsWord named]) ++
      (if named.filter ProvedCore.quotNames.contains = [] then [] else ["quotient constants: " ++ ", ".intercalate (named.filter ProvedCore.quotNames.contains)]) ++ mid ++ thms.map ("theorem: " ++ ·) ++ back)
    (ho : ∀ l ∈ front ++ mid ++ back, Other l) : YesLines lines N thms named := by
  have b : ∀ x, first ("bound: " ++ x) = some 'b' := fun x => by rw [first_append]; rfl
  have t : ∀ x, first ("theorem: " ++ x) = some 't' := fun x => by rw [first_append]; rfl
  have a : ∀ x, first ("axioms: " ++ x) = some 'a' := fun x => by rw [first_append]; rfl
  have q : ∀ x, first ("quotient constants: " ++ x) = some 'q' := fun x => by rw [first_append]; rfl
  -- the other lines begin with none of the four
  have other : ∀ (k : String) (c : Char) (r : List Char), k.toList = c :: r → (c = 'b' ∨ c = 't' ∨ c = 'a' ∨ c = 'q') → front.filter (begins k) = [] ∧ mid.filter (begins k) = [] ∧ back.filter (begins k) = [] := by
    intro k c r hk hc
    have key : ∀ l ∈ front ++ mid ++ back, begins k l = false := fun l hl => by
      obtain ⟨d, h, h1, h2, h3, h4⟩ := ho l hl
      refine begins_not hk h fun e => ?_
      rcases hc with hc | hc | hc | hc
      · exact h1 (e.symm.trans hc)
      · exact h2 (e.symm.trans hc)
      · exact h3 (e.symm.trans hc)
      · exact h4 (e.symm.trans hc)
    exact ⟨filter_none fun x hx => key x (by simp [hx]), filter_none fun x hx => key x (by simp [hx]), filter_none fun x hx => key x (by simp [hx])⟩
  subst h
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := other "bound:" 'b' _ rfl (by decide)
    have n1 : ∀ x, begins "bound:" ("axioms: " ++ x) = false := fun x => begins_not rfl (a x) (by decide)
    have n2 : ∀ x, begins "bound:" ("quotient constants: " ++ x) = false := fun x => begins_not rfl (q x) (by decide)
    have n3 : (thms.map ("theorem: " ++ ·)).filter (begins "bound:") = [] := filter_none fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact begins_not rfl (t y) (by decide)
    have y : ∀ x, begins "bound:" ("bound: " ++ x) = true := fun x => begins_self _ _ _ (by decide)
    simp [List.filter_append, filter_ite, h1, h2, h3, n1, n2, n3, y]
  · obtain ⟨h1, h2, h3⟩ := other "theorem:" 't' _ rfl (by decide)
    have n1 : ∀ x, begins "theorem:" ("axioms: " ++ x) = false := fun x => begins_not rfl (a x) (by decide)
    have n2 : ∀ x, begins "theorem:" ("quotient constants: " ++ x) = false := fun x => begins_not rfl (q x) (by decide)
    have n3 : ∀ x, begins "theorem:" ("bound: " ++ x) = false := fun x => begins_not rfl (b x) (by decide)
    have y : (thms.map ("theorem: " ++ ·)).filter (begins "theorem:") = thms.map ("theorem: " ++ ·) := List.filter_eq_self.2 fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact begins_self _ _ _ (by decide)
    simp [List.filter_append, filter_ite, h1, h2, h3, n1, n2, n3, y]
  · obtain ⟨h1, h2, h3⟩ := other "axioms:" 'a' _ rfl (by decide)
    have n1 : ∀ x, begins "axioms:" ("bound: " ++ x) = false := fun x => begins_not rfl (b x) (by decide)
    have n2 : ∀ x, begins "axioms:" ("quotient constants: " ++ x) = false := fun x => begins_not rfl (q x) (by decide)
    have n3 : (thms.map ("theorem: " ++ ·)).filter (begins "axioms:") = [] := filter_none fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact begins_not rfl (t y) (by decide)
    have y : ∀ x, begins "axioms:" ("axioms: " ++ x) = true := fun x => begins_self _ _ _ (by decide)
    simp [List.filter_append, filter_ite, h1, h2, h3, n1, n2, n3, y]
  · obtain ⟨h1, h2, h3⟩ := other "quotient constants:" 'q' _ rfl (by decide)
    have n1 : ∀ x, begins "quotient constants:" ("bound: " ++ x) = false := fun x => begins_not rfl (b x) (by decide)
    have n2 : ∀ x, begins "quotient constants:" ("axioms: " ++ x) = false := fun x => begins_not rfl (a x) (by decide)
    have n3 : (thms.map ("theorem: " ++ ·)).filter (begins "quotient constants:") = [] := filter_none fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact begins_not rfl (t y) (by decide)
    have y : ∀ x, begins "quotient constants:" ("quotient constants: " ++ x) = true := fun x => begins_self _ _ _ (by decide)
    simp [List.filter_append, filter_ite, h1, h2, h3, n1, n2, n3, y]

theorem first_trustedBy (n : String) (least : Bool) (x : String) : first (trustedWordsBy n least ++ x) = some 'p' := by
  rw [first_append, trustedWordsBy, first_append, first_append, first_append, first_append, first_append]; rfl

theorem toString_string (s : String) : toString s = s := rfl

/-- What the reports need of a kind of yes: its words are said at their places, and its own lines are none of the four kinds. -/
structure KindOk (k : YesKind) : Prop where
  trusted : ∀ x, first (k.trusted ++ x) = some 'p'
  own : ∀ l ∈ k.own, Other l

theorem other_w {l : String} (h : first l = some 'w') : Other l := ⟨'w', h, by decide, by decide, by decide, by decide⟩

theorem after_ok (a : After) (n m : String) : ∀ l ∈ a.lines n m, Other l := by
  intro l h
  unfold After.lines at h
  rcases List.mem_append.1 h with h | h
  · split at h
    · cases h
    · obtain rfl := List.mem_singleton.1 h
      unfold opaqueLine
      simp only [String.append_assoc]
      exact ⟨'o', by rw [first_append]; rfl, by decide, by decide, by decide, by decide⟩
  rcases List.mem_cons.1 h with rfl | h
  · unfold coverLine
    split
    · exact other_w (by rw [first_append]; rfl)
    · simp only [String.append_assoc]
      exact ⟨'c', by rw [first_append]; rfl, by decide, by decide, by decide, by decide⟩
  · obtain rfl := List.mem_singleton.1 h
    unfold operationsLine
    split
    · exact ⟨'T', by rw [first_append]; rfl, by decide, by decide, by decide, by decide⟩
    · simp only [String.append_assoc]
      exact ⟨'O', by rw [first_append]; rfl, by decide, by decide, by decide, by decide⟩

theorem conLeche_ok (a : After) : KindOk (.conLeche a) := ⟨fun _ => first_trustedBy _ _ _, after_ok a _ _⟩

theorem eta_ok (a : After) (needed : List String) {more : List String} (hm : ∀ l ∈ more, first l = some 'w') : KindOk (.eta a needed more) := ⟨fun _ => first_trustedBy _ _ _, fun l h => by
  rcases List.mem_cons.1 h with rfl | h
  · refine other_w ?_
    simp only [etaNeededLine, String.append_assoc]
    rw [first_append]; rfl
  · rcases List.mem_append.1 h with h | h
    · exact other_w (hm l h)
    · exact after_ok a _ _ l h⟩

theorem etaCost_first (budget : Nat) (c : ProvedCore.EtaCost) : ∀ l ∈ etaCostLines budget c, first l = some 'w' := by
  intro l h
  unfold etaCostLines at h
  split at h
  · cases h
  · obtain rfl := List.mem_singleton.1 h
    simp only [String.append_assoc]
    rw [first_append]; rfl

/-- The other lines of a report. -/
theorem others {k : YesKind} (hk : KindOk k) {a l w : String} {t : String} (ha : first a = some 'A') (hl : first l = some 'l') (hw : first w = some 'w') :
    ∀ x ∈ [a] ++ (k.own ++ [l, w, k.trusted ++ t]) ++ [], Other x := by
  intro x hx
  simp only [List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | hx | rfl | rfl | rfl
  · exact ⟨'A', ha, by decide, by decide, by decide, by decide⟩
  · exact hk.own _ hx
  · exact ⟨'l', hl, by decide, by decide, by decide, by decide⟩
  · exact ⟨'w', hw, by decide, by decide, by decide, by decide⟩
  · exact ⟨'p', hk.trusted _, by decide, by decide, by decide, by decide⟩

theorem verifyReport_lines (decls : List Checker.Translate.FDecl) (r : ProvedCore.FileCheck) (list : Bool) (N : Nat) (h : r.bound? = some N) (k : YesKind) (hk : KindOk k) :
    YesLines (verifyReport decls r list k).lines N (if list then ProvedCore.theoremNames decls else []) [] := by
  cases list <;> simp only [verifyReport, h, toString_string, String.append_assoc]
  all_goals
    refine yesLines_of (front := [_]) (mid := k.own ++ [_, _, _]) (back := []) (by
      simp only [ite_true, ite_false, Bool.false_eq_true, List.filter_nil, List.cons_append, List.nil_append, List.append_nil, List.map_nil, List.append_assoc]; rfl) (others hk ?_ ?_ ?_)
    · rw [first_append]; rfl
    · simp only [lastLine, toString_string, String.append_assoc]; rw [first_append]; rfl
    · rw [first_append]; rfl

theorem verifyReportA_lines (fs : List ProvedCore.Rec) (r : ProvedCore.FileCheckA) (list : Bool) (last : Option String) (N : Nat) (h : r.bound? = some N) (hg : r.given ≠ []) (k : YesKind) (hk : KindOk k) :
    YesLines (verifyReportA fs r list last k).lines N (if list then ProvedCore.theoremNames (ProvedCore.declsOf fs) else []) r.given := by
  by_cases hq : r.given.filter ProvedCore.quotNames.contains = []
  all_goals
    cases list <;> simp only [verifyReportA, h, hq, List.isEmpty_iff, ite_true, ite_false, toString_string, String.append_assoc]
    all_goals
      refine yesLines_of (front := [_]) (mid := k.own ++ [_, _, _]) (back := []) (by
        simp only [hg, hq, ite_true, ite_false, Bool.false_eq_true, List.cons_append, List.nil_append, List.append_nil, List.map_nil, List.append_assoc]; rfl) (others hk ?_ ?_ ?_)
      · rw [first_append]; rfl
      · simp only [lastLine, toString_string, String.append_assoc]; rw [first_append]; rfl
      · rw [first_append]; rfl

theorem etaReport_lines (a : After) (fs : List ProvedCore.Rec) (needed : List String) {more : List String} (hm : ∀ l ∈ more, first l = some 'w') (list : Bool) (last : Option String) (N : Nat) :
    YesLines (etaReport a fs needed more N list last).lines N (if list then ProvedCore.theoremNames (ProvedCore.declsOf fs) else []) (ProvedCore.givenNames fs) := by
  unfold etaReport
  split
  · rename_i hg; rw [hg]; exact verifyReport_lines _ _ list N rfl _ (eta_ok a needed hm)
  · rename_i hg; exact verifyReportA_lines fs _ list last N rfl (fun h => hg h) _ (eta_ok a needed hm)

/-! ## The first line tells the kind (0.15.0) -/

theorem begins_append (k x : String) : begins k (k ++ x) = true := by
  unfold begins
  rw [String.toList_append, List.isPrefixOf_iff_prefix]
  exact List.prefix_append _ _

theorem verifyReport_first (decls : List Checker.Translate.FDecl) (r : ProvedCore.FileCheck) (list : Bool) (N : Nat) (h : r.bound? = some N) (k : YesKind) :
    ∃ x, (verifyReport decls r list k).lines.head? = some ("ACCEPTED: " ++ (k.pre ++ ("all " ++ x))) := by
  simp only [verifyReport, h, toString_string, String.append_assoc]
  exact ⟨_, rfl⟩

theorem verifyReportA_first (fs : List ProvedCore.Rec) (r : ProvedCore.FileCheckA) (list : Bool) (last : Option String) (N : Nat) (h : r.bound? = some N) (k : YesKind) :
    ∃ x, (verifyReportA fs r list last k).lines.head? = some ("ACCEPTED: " ++ (k.pre ++ ("all " ++ x))) := by
  simp only [verifyReportA, h, toString_string, String.append_assoc]
  exact ⟨_, rfl⟩

/-- (0.18.0) The same for a file with opaque constants. -/
theorem hidingReport_lines (fs : List ProvedCore.Rec) (r : ProvedCore.FileCheckA) (hg : r.given = ProvedCore.givenNames fs) (list : Bool) (last : Option String) (N : Nat) (h : r.bound? = some N) (k : YesKind) (hk : KindOk k) :
    YesLines (hidingReport fs r list last k).lines N (if list then ProvedCore.theoremNames (ProvedCore.declsOf fs) else []) (ProvedCore.givenNames fs) := by
  unfold hidingReport
  rw [h]
  cases he : ProvedCore.givenNames fs with
  | nil => exact verifyReport_lines _ _ list N rfl _ hk
  | cons a l =>
    have h1 := verifyReportA_lines fs r list last N h (by rw [hg, he]; exact List.cons_ne_nil _ _) k hk
    rw [hg, he] at h1
    exact h1

theorem hidingReport_first (fs : List ProvedCore.Rec) (r : ProvedCore.FileCheckA) (list : Bool) (last : Option String) (N : Nat) (h : r.bound? = some N) (k : YesKind) :
    ∃ x, (hidingReport fs r list last k).lines.head? = some ("ACCEPTED: " ++ (k.pre ++ ("all " ++ x))) := by
  unfold hidingReport
  split
  · exact verifyReport_first _ _ list _ rfl k
  · exact verifyReportA_first fs r list last N h k

/-- (0.18.0) **The line that names the opaque constants is in the report of a yes to a file that has some**, whichever kind of yes it is, and its names are those that the file's records declare opaque (`mem_opaquesOf`). -/
theorem opaque_line (bytes : ByteArray) (budget : Nat) (list : Bool) (h0 : (bytesReport bytes (ProvedCore.verifyBytes bytes budget) budget list).code = 0) :
    ∃ (rd : ProvedCore.ReadBytes) (recs : {recs : List ProvedCore.Rec // rd.file.Says recs}), (ProvedCore.verifyBytes bytes budget).read = .ok rd ∧ rd.recs? = some recs ∧
      (opaquesOf rd recs.1 ≠ [] → ∃ w ∈ ["verifyBytes_hides", "verifyBytes_hides_eta"], opaqueLine w (opaquesOf rd recs.1) ∈ (bytesReport bytes (ProvedCore.verifyBytes bytes budget) budget list).lines) := by
  have own : ∀ (a : After) (x y : String), a.opaques ≠ [] → opaqueLine y a.opaques ∈ a.lines x y := fun a x y h => by simp [After.lines, h]
  have inR : ∀ ds r k N l, r.bound? = some N → ∀ x ∈ k.own, x ∈ (verifyReport ds r l k).lines := fun ds r k N l h x hx => by simp [verifyReport, h, hx]
  have inA : ∀ fs r last k N l, r.bound? = some N → ∀ x ∈ k.own, x ∈ (verifyReportA fs r l last k).lines := fun fs r last k N l h x hx => by simp [verifyReportA, h, hx]
  rcases bytesReport_cases bytes budget list (ProvedCore.verifyBytes bytes budget) with ⟨o, ho⟩ | ⟨rd, c, M, N, hr, -, hM, -, hp, -⟩ | ⟨rd, recs, e, N, hr, -, hN, -, hp, -⟩
  · rw [ho] at h0; rcases refusal_code o with h | h | h <;> rw [h] at h0 <;> exact absurd h0 (by decide)
  · obtain ⟨rd', recs, hr', hs, hb, ho⟩ := bytesReport_of_yes bytes budget list hM fun rd' h => by rw [hr] at h; cases h; exact hp
    refine ⟨rd', recs, hr', hs, fun hne => ⟨"verifyBytes_hides", by simp, ?_⟩⟩
    have ha : (After.of (ProvedCore.verifyBytes bytes budget) budget).opaques = opaquesOf rd' recs.1 := by simp only [After.of, hr', hs]
    have hm := own (.of (ProvedCore.verifyBytes bytes budget) budget) "verifyBytes_operations" "verifyBytes_hides" (by rw [ha]; exact hne)
    rw [ha] at hm
    rw [ho]
    generalize ProvedCore.checkHiding rd'.hidden.1 recs.1 budget = c' at hb ⊢
    cases c' with
    | plain ds r => exact inR _ _ _ _ _ hb _ hm
    | given r => exact inA _ _ _ _ _ _ hb _ hm
    | hidden r =>
      simp only [checkedReport, hidingReport]
      split
      · exact inR _ _ _ _ _ rfl _ hm
      · exact inA _ _ _ _ _ _ hb _ hm
  · obtain ⟨rd', recs, e, hr', hs, he, -, ho⟩ := bytesReport_of_yesEta bytes budget list hN fun rd' h => by rw [hr] at h; cases h; exact hp
    refine ⟨rd', recs, hr', hs, fun hne => ⟨"verifyBytes_hides_eta", by simp, ?_⟩⟩
    have ha : (After.of (ProvedCore.verifyBytes bytes budget) budget).opaques = opaquesOf rd' recs.1 := by simp only [After.of, hr', hs]
    have hm := own (.of (ProvedCore.verifyBytes bytes budget) budget) "verifyBytes_operationsEta" "verifyBytes_hides_eta" (by rw [ha]; exact hne)
    rw [ha] at hm
    have hk : ∀ more, opaqueLine "verifyBytes_hides_eta" (opaquesOf rd' recs.1) ∈ (YesKind.eta (.of (ProvedCore.verifyBytes bytes budget) budget) e.needed more).own := fun more => by simp [YesKind.eta, hm]
    rw [ho]
    unfold etaReport
    split
    · exact inR _ _ _ _ _ rfl _ (hk _)
    · exact inA _ _ _ _ _ _ rfl _ (hk _)

/-- Whose names these are: the constants that the file's records declare opaque. -/
theorem mem_opaquesOf (rd : ProvedCore.ReadBytes) (recs : List ProvedCore.Rec) (hs : rd.file.Says recs) (n : String) : n ∈ opaquesOf rd recs ↔ rd.file.tables.IsOpaque n := by
  unfold opaquesOf
  rw [List.mem_filter, rd.hidden.2 n]
  exact ⟨fun h => h.2, fun h => ⟨ProvedCore.ExportFile.declsSay_opaque hs.decls h, h⟩⟩

/-- **The line that names what needs structure eta** is in the report of such a yes. -/
theorem etaReport_needed (a : After) (fs : List ProvedCore.Rec) (needed more : List String) (list : Bool) (last : Option String) (N : Nat) : etaNeededLine needed ∈ (etaReport a fs needed more N list last).lines := by
  unfold etaReport
  split <;> simp [verifyReport, verifyReportA, YesKind.eta]

/-- (0.14.1) Whose names `theoremNames` are: those of the theorems that the records say. -/
theorem mem_theoremNames (fs : List ProvedCore.Rec) (x : String) : x ∈ ProvedCore.theoremNames (ProvedCore.declsOf fs) ↔ ∃ c v, ProvedCore.Rec.decl (.thm c v) ∈ fs ∧ c.name = x := by
  constructor
  · intro h
    obtain ⟨d, hd, hx⟩ := List.mem_filterMap.1 h
    obtain ⟨r, hr, hd⟩ := List.mem_filterMap.1 hd
    cases r with
    | decl d' =>
      simp only [Option.some.injEq] at hd; subst hd
      cases d' with
      | thm c v => simp only [Option.some.injEq] at hx; exact ⟨c, v, hr, hx⟩
      | _ => simp at hx
    | _ => simp at hd
  · rintro ⟨c, v, h, rfl⟩
    exact List.mem_filterMap.2 ⟨_, List.mem_filterMap.2 ⟨_, h, rfl⟩, rfl⟩

/-- (0.14.1; 0.14.2: as lists; 0.15.0: the kind) **The final report with exit code 0**, which is one of a yes. Its first line begins `ACCEPTED: all ` when that is a yes by con-leche's rules (`bound?`), and
`ACCEPTED: yes, with structure eta: all ` when it is one with structure eta (`boundEta?`), and then the line `etaNeededLine` is there with the names that the check gave. Its lines that begin `bound:`, `theorem:`, `axioms:` or `quotient constants:` are, kind by kind and
in order, exactly these: one with the bound that the theorem about bytes speaks of; with `--list` one for each theorem record that the file's records say, by its name, and without it none; when the records say an axiom or the quotient constants, one with the names of the
axioms (`axiomsWord_eq`; `none` when there are the quotient constants alone), else none; and one with the quotient constants' names when they are said, else none. (So a file with neither, one of the header alone among them, has neither line.) Its other words and its
counts are not proved; nor is it that `escapeText`, through which each line is printed, keeps what it says. -/
theorem verify_yes_lines (bytes : ByteArray) (budget : Nat) (list : Bool) (h0 : (bytesReport bytes (ProvedCore.verifyBytes bytes budget) budget list).code = 0) :
    ∃ (N : Nat) (rd : ProvedCore.ReadBytes) (recs : {recs : List ProvedCore.Rec // rd.file.Says recs}),
      (((ProvedCore.verifyBytes bytes budget).bound? = some N ∧ ∃ x, (bytesReport bytes (ProvedCore.verifyBytes bytes budget) budget list).lines.head? = some ("ACCEPTED: all " ++ x)) ∨
        ((ProvedCore.verifyBytes bytes budget).boundEta? = some N ∧ (∃ x, (bytesReport bytes (ProvedCore.verifyBytes bytes budget) budget list).lines.head? = some ("ACCEPTED: yes, with structure eta: all " ++ x)) ∧
          ∃ e, ProvedCore.checkEta rd.hidden.1 recs.1 budget (ProvedCore.checkHiding rd.hidden.1 recs.1 budget) rfl = some e ∧ etaNeededLine e.needed ∈ (bytesReport bytes (ProvedCore.verifyBytes bytes budget) budget list).lines)) ∧
      (ProvedCore.verifyBytes bytes budget).read = .ok rd ∧ rd.recs? = some recs ∧
      YesLines (bytesReport bytes (ProvedCore.verifyBytes bytes budget) budget list).lines N (if list then ProvedCore.theoremNames (ProvedCore.declsOf recs.1) else []) (ProvedCore.givenNames recs.1) ∧
      ∀ x, x ∈ ProvedCore.theoremNames (ProvedCore.declsOf recs.1) ↔ ∃ c v, ProvedCore.Rec.decl (.thm c v) ∈ recs.1 ∧ c.name = x := by
  have all1 : ∀ x : String, "ACCEPTED: " ++ ("" ++ ("all " ++ x)) = "ACCEPTED: all " ++ x := fun x => by rw [String.empty_append, ← String.append_assoc]; rfl
  have all2 : ∀ x : String, "ACCEPTED: " ++ ("yes, with structure eta: " ++ ("all " ++ x)) = "ACCEPTED: yes, with structure eta: all " ++ x := fun x => by
    rw [← String.append_assoc, ← String.append_assoc]; rfl
  rcases bytesReport_cases bytes budget list (ProvedCore.verifyBytes bytes budget) with ⟨o, ho⟩ | ⟨rd, c, M, N, hr, -, hM, -, hp, -⟩ | ⟨rd, recs, e, N, hr, -, hN, -, hp, -⟩
  · rw [ho] at h0; rcases refusal_code o with h | h | h <;> rw [h] at h0 <;> exact absurd h0 (by decide)
  · obtain ⟨rd', recs, hr', hs, hb, ho⟩ := bytesReport_of_yes bytes budget list hM fun rd' h => by rw [hr] at h; cases h; exact hp
    suffices hl : YesLines (checkedReport rd' list (.of (ProvedCore.verifyBytes bytes budget) budget) (ProvedCore.checkHiding rd'.hidden.1 recs.1 budget)).lines M (if list then ProvedCore.theoremNames (ProvedCore.declsOf recs.1) else []) (ProvedCore.givenNames recs.1) ∧
        ∃ x, (checkedReport rd' list (.of (ProvedCore.verifyBytes bytes budget) budget) (ProvedCore.checkHiding rd'.hidden.1 recs.1 budget)).lines.head? = some ("ACCEPTED: all " ++ x) by
      rw [ho]
      exact ⟨M, rd', recs, .inl ⟨hM, hl.2⟩, hr', hs, hl.1, mem_theoremNames recs.1⟩
    unfold ProvedCore.checkHiding at hb ⊢
    split at hb
    case isFalse he =>
      simp only [he, Bool.false_eq_true, ite_false, checkedReport, hs]
      obtain ⟨x, hx⟩ := hidingReport_first recs.1 _ list rd'.old.lastQuot M hb (.conLeche (.of (ProvedCore.verifyBytes bytes budget) budget))
      exact ⟨hidingReport_lines _ _ rfl _ _ _ hb _ (conLeche_ok _), x, hx.trans (congrArg some (all1 x))⟩
    rename_i he
    simp only [he, ite_true]
    unfold ProvedCore.checkDecls at hb ⊢
    split at hb
    · rename_i hg
      simp only [hg]
      obtain ⟨x, hx⟩ := verifyReport_first (ProvedCore.declsOf recs.1) _ list M hb (.conLeche (.of (ProvedCore.verifyBytes bytes budget) budget))
      exact ⟨verifyReport_lines _ _ _ _ hb _ (conLeche_ok _), x, hx.trans (congrArg some (all1 x))⟩
    · rename_i hg
      simp only [checkedReport, hs]
      obtain ⟨x, hx⟩ := verifyReportA_first recs.1 _ list rd'.old.lastQuot M hb (.conLeche (.of (ProvedCore.verifyBytes bytes budget) budget))
      exact ⟨verifyReportA_lines _ _ _ _ _ hb hg _ (conLeche_ok _), x, hx.trans (congrArg some (all1 x))⟩
  · obtain ⟨rd', recs, e, hr', hs, he, -, ho⟩ := bytesReport_of_yesEta bytes budget list hN fun rd' h => by rw [hr] at h; cases h; exact hp
    refine ⟨N, rd', recs, .inr ⟨hN, ?_, e, he, by rw [ho]; exact etaReport_needed _ _ _ _ _ _ _⟩, hr', hs, by rw [ho]; exact etaReport_lines _ _ _ (etaCost_first _ _) _ _ _, mem_theoremNames recs.1⟩
    rw [ho]
    unfold etaReport
    split
    · obtain ⟨x, hx⟩ := verifyReport_first (ProvedCore.declsOf recs.1) { st := ProvedCore.St.empty, bound? := some N } list N rfl (.eta (.of (ProvedCore.verifyBytes bytes budget) budget) e.needed (etaCostLines budget e.cost))
      exact ⟨x, hx.trans (congrArg some (all2 x))⟩
    · rename_i hg
      obtain ⟨x, hx⟩ := verifyReportA_first recs.1 { run := { items := [] }, bound? := some N, given := ProvedCore.givenNames recs.1 } list rd'.old.lastQuot N rfl (.eta (.of (ProvedCore.verifyBytes bytes budget) budget) e.needed (etaCostLines budget e.cost))
      exact ⟨x, hx.trans (congrArg some (all2 x))⟩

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
#print axioms verify_exit
#print axioms verify_exit_low_byte
#print axioms main_verify
#print axioms bytesReport_of_yes
#print axioms verify_exit_of_yes
#print axioms verifyReport_code
#print axioms headerProblem_code
#print axioms verifyReport_bound
#print axioms verifyReport_list
#print axioms toRecs_length
#print axioms verifyReportA_code
#print axioms verifyReportA_bound
#print axioms verifyReportA_list
#print axioms checkFileA_given
#print axioms verify_yes_lines
#print axioms axiomsWord_eq
#print axioms etaReport_code
#print axioms one_kind
#print axioms bytesReport_of_yesEta
#print axioms verify_exit_of_yesEta
#print axioms after_ok
#print axioms opaque_line
#print axioms mem_opaquesOf
