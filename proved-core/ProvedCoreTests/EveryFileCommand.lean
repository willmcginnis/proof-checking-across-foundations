/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.14.2 (2026-12-24; first written for 0.7.1). Elaborated alone (`lake env lean ProvedCoreTests/EveryFileCommand.lean`, after
`lake build ProvedCoreMain`) by verify-tests/run.sh; no library and no executable builds it.

The command `verify` runs the function the theorem about the bytes of a file is about: `verifyFile` is, by definition, the bytes of the file given to `ProvedCore.verifyBytes`, and its answer
printed. **Exit code 0 is a yes of that function** (`verify_exit`; any other is 1, 2 or 3), for whatever bytes were read; and a yes to a file whose header is taken is exit code 0 (`verify_exit_of_yes`).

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

theorem checkedReport_code (rd : ProvedCore.ReadBytes) (list : Bool) (c : ProvedCore.DeclsChecked) : (checkedReport rd list c).code = 0 ↔ ∃ N, c.bound? = some N := by
  cases c with
  | plain ds r => exact verifyReport_code ds r list
  | given r => exact verifyReportA_code _ r list _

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

/-- (0.14.0) What the report is: a refusal, or the report of a yes for the declarations that were checked, at the bound that was found. -/
theorem bytesReport_cases (bytes : ByteArray) (budget : Nat) (list : Bool) (r : ProvedCore.BytesCheck) :
    (∃ o, bytesReport bytes r budget list = refusal o) ∨
      ∃ rd c M N, r.read = .ok rd ∧ r.checked = some c ∧ r.bound? = some M ∧ c.bound? = some N ∧ headerProblem rd.old.file.header = none ∧ bytesReport bytes r budget list = checkedReport rd list c := by
  unfold bytesReport
  split
  · exact .inl ⟨_, rfl⟩
  · rename_i rd hr
    split
    · exact .inl ⟨_, rfl⟩
    · exact .inl ⟨_, rfl⟩
    · rename_i c hp hc
      split
      · rename_i M N hM hN; exact .inr ⟨rd, c, M, N, hr, hc, hM, hN, hp, rfl⟩
      · exact .inl ⟨_, rfl⟩
      · exact .inl ⟨_, rfl⟩

/-- (0.14.0) **The exit code is 0, 1, 2 or 3, and 0 only for a yes of `verifyBytes`** to the bytes that were read (`BoundedFragmentLink.verifyBytes_means` speaks of them), whatever the reader and the reports answer. So its low byte, which is all
that a shell sees, is 0 only for a yes. -/
theorem verify_exit (bytes : ByteArray) (budget : Nat) (list : Bool) :
    ((bytesReport bytes (ProvedCore.verifyBytes bytes budget) budget list).code = 0 ∧ ∃ N, (ProvedCore.verifyBytes bytes budget).bound? = some N) ∨
      (bytesReport bytes (ProvedCore.verifyBytes bytes budget) budget list).code ∈ [1, 2, 3] := by
  rcases bytesReport_cases bytes budget list (ProvedCore.verifyBytes bytes budget) with ⟨o, ho⟩ | ⟨rd, c, M, N, -, -, hM, hN, -, ho⟩
  · right; rw [ho]; rcases refusal_code o with h | h | h <;> simp [h]
  · left; exact ⟨by rw [ho]; exact (checkedReport_code rd list c).2 ⟨N, hN⟩, M, hM⟩

theorem verify_exit_low_byte (bytes : ByteArray) (budget : Nat) (list : Bool) (h : (bytesReport bytes (ProvedCore.verifyBytes bytes budget) budget list).code.toNat % 256 = 0) :
    ∃ N, (ProvedCore.verifyBytes bytes budget).bound? = some N := by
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
    ∃ (rd : ProvedCore.ReadBytes) (recs : {recs : List ProvedCore.Rec // rd.file.Says recs}), (ProvedCore.verifyBytes bytes budget).read = .ok rd ∧ rd.recs? = some recs ∧ (ProvedCore.checkDecls recs.1 budget).bound? = some N ∧
      bytesReport bytes (ProvedCore.verifyBytes bytes budget) budget list = checkedReport rd list (ProvedCore.checkDecls recs.1 budget) := by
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
      · rename_i hk
        simp only at h
        split at h
        · rename_i hw
          refine ⟨r, recs, by simp, hrecs, h, ?_⟩
          have h1 := hh r (by simp [hk])
          unfold bytesReport
          simp only [hw, ite_true, h1, h]
        · cases h
      · cases h

/-- (0.12.0) And a yes is exit code 0. -/
theorem verify_exit_of_yes (bytes : ByteArray) (budget : Nat) (list : Bool) {N : Nat} (h : (ProvedCore.verifyBytes bytes budget).bound? = some N)
    (hh : ∀ rd, (ProvedCore.verifyBytes bytes budget).read = .ok rd → headerProblem rd.old.file.header = none) :
    (bytesReport bytes (ProvedCore.verifyBytes bytes budget) budget list).code = 0 := by
  obtain ⟨rd, recs, -, -, hb, ho⟩ := bytesReport_of_yes bytes budget list h hh
  rw [ho]; exact (checkedReport_code rd list _).2 ⟨N, hb⟩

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

theorem yesLines_of {lines : List String} {N : Nat} {thms named front mid back : List String}
    (h : lines = front ++ ["bound: " ++ toString N] ++ (if named = [] then [] else ["axioms: " ++ axiomsWord named]) ++
      (if named.filter ProvedCore.quotNames.contains = [] then [] else ["quotient constants: " ++ ", ".intercalate (named.filter ProvedCore.quotNames.contains)]) ++ mid ++ thms.map ("theorem: " ++ ·) ++ back)
    (ho : ∀ l ∈ front ++ mid ++ back, first l = some 'A' ∨ first l = some 'l' ∨ first l = some 'w' ∨ first l = some 'p') : YesLines lines N thms named := by
  have b : ∀ x, first ("bound: " ++ x) = some 'b' := fun x => by rw [first_append]; rfl
  have t : ∀ x, first ("theorem: " ++ x) = some 't' := fun x => by rw [first_append]; rfl
  have a : ∀ x, first ("axioms: " ++ x) = some 'a' := fun x => by rw [first_append]; rfl
  have q : ∀ x, first ("quotient constants: " ++ x) = some 'q' := fun x => by rw [first_append]; rfl
  -- the other lines begin with none of the four
  have other : ∀ (k : String) (c : Char) (r : List Char), k.toList = c :: r → c ≠ 'A' → c ≠ 'l' → c ≠ 'w' → c ≠ 'p' → front.filter (begins k) = [] ∧ mid.filter (begins k) = [] ∧ back.filter (begins k) = [] := by
    intro k c r hk h1 h2 h3 h4
    have key : ∀ l ∈ front ++ mid ++ back, begins k l = false := fun l hl => by
      rcases ho l hl with h | h | h | h
      · exact begins_not hk h h1
      · exact begins_not hk h h2
      · exact begins_not hk h h3
      · exact begins_not hk h h4
    exact ⟨filter_none fun x hx => key x (by simp [hx]), filter_none fun x hx => key x (by simp [hx]), filter_none fun x hx => key x (by simp [hx])⟩
  subst h
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := other "bound:" 'b' _ rfl (by decide) (by decide) (by decide) (by decide)
    have n1 : ∀ x, begins "bound:" ("axioms: " ++ x) = false := fun x => begins_not rfl (a x) (by decide)
    have n2 : ∀ x, begins "bound:" ("quotient constants: " ++ x) = false := fun x => begins_not rfl (q x) (by decide)
    have n3 : (thms.map ("theorem: " ++ ·)).filter (begins "bound:") = [] := filter_none fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact begins_not rfl (t y) (by decide)
    have y : ∀ x, begins "bound:" ("bound: " ++ x) = true := fun x => begins_self _ _ _ (by decide)
    simp [List.filter_append, filter_ite, h1, h2, h3, n1, n2, n3, y]
  · obtain ⟨h1, h2, h3⟩ := other "theorem:" 't' _ rfl (by decide) (by decide) (by decide) (by decide)
    have n1 : ∀ x, begins "theorem:" ("axioms: " ++ x) = false := fun x => begins_not rfl (a x) (by decide)
    have n2 : ∀ x, begins "theorem:" ("quotient constants: " ++ x) = false := fun x => begins_not rfl (q x) (by decide)
    have n3 : ∀ x, begins "theorem:" ("bound: " ++ x) = false := fun x => begins_not rfl (b x) (by decide)
    have y : (thms.map ("theorem: " ++ ·)).filter (begins "theorem:") = thms.map ("theorem: " ++ ·) := List.filter_eq_self.2 fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact begins_self _ _ _ (by decide)
    simp [List.filter_append, filter_ite, h1, h2, h3, n1, n2, n3, y]
  · obtain ⟨h1, h2, h3⟩ := other "axioms:" 'a' _ rfl (by decide) (by decide) (by decide) (by decide)
    have n1 : ∀ x, begins "axioms:" ("bound: " ++ x) = false := fun x => begins_not rfl (b x) (by decide)
    have n2 : ∀ x, begins "axioms:" ("quotient constants: " ++ x) = false := fun x => begins_not rfl (q x) (by decide)
    have n3 : (thms.map ("theorem: " ++ ·)).filter (begins "axioms:") = [] := filter_none fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact begins_not rfl (t y) (by decide)
    have y : ∀ x, begins "axioms:" ("axioms: " ++ x) = true := fun x => begins_self _ _ _ (by decide)
    simp [List.filter_append, filter_ite, h1, h2, h3, n1, n2, n3, y]
  · obtain ⟨h1, h2, h3⟩ := other "quotient constants:" 'q' _ rfl (by decide) (by decide) (by decide) (by decide)
    have n1 : ∀ x, begins "quotient constants:" ("bound: " ++ x) = false := fun x => begins_not rfl (b x) (by decide)
    have n2 : ∀ x, begins "quotient constants:" ("axioms: " ++ x) = false := fun x => begins_not rfl (a x) (by decide)
    have n3 : (thms.map ("theorem: " ++ ·)).filter (begins "quotient constants:") = [] := filter_none fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact begins_not rfl (t y) (by decide)
    have y : ∀ x, begins "quotient constants:" ("quotient constants: " ++ x) = true := fun x => begins_self _ _ _ (by decide)
    simp [List.filter_append, filter_ite, h1, h2, h3, n1, n2, n3, y]

theorem first_trusted (x : String) : first (trustedWords ++ x) = some 'p' := by
  rw [first_append, trustedWords, first_append]; rfl

theorem toString_string (s : String) : toString s = s := rfl

/-- The other lines of a report. -/
theorem others {a l w : String} {t : String} (ha : first a = some 'A') (hl : first l = some 'l') (hw : first w = some 'w') :
    ∀ x ∈ [a] ++ [l, w, trustedWords ++ t] ++ [], first x = some 'A' ∨ first x = some 'l' ∨ first x = some 'w' ∨ first x = some 'p' := by
  intro x hx
  simp only [List.cons_append, List.nil_append, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact .inl ha
  · exact .inr (.inl hl)
  · exact .inr (.inr (.inl hw))
  · exact .inr (.inr (.inr (first_trusted _)))

theorem verifyReport_lines (decls : List Checker.Translate.FDecl) (r : ProvedCore.FileCheck) (list : Bool) (N : Nat) (h : r.bound? = some N) :
    YesLines (verifyReport decls r list).lines N (if list then ProvedCore.theoremNames decls else []) [] := by
  cases list <;> simp only [verifyReport, h, toString_string, String.append_assoc]
  all_goals
    refine yesLines_of (front := [_]) (mid := [_, _, _]) (back := []) (by
      simp only [ite_true, ite_false, Bool.false_eq_true, List.filter_nil, List.cons_append, List.nil_append, List.append_nil, List.map_nil]; rfl) (others ?_ ?_ ?_)
    · rw [first_append]; rfl
    · simp only [lastLine, toString_string, String.append_assoc]; rw [first_append]; rfl
    · rw [first_append]; rfl

theorem verifyReportA_lines (fs : List ProvedCore.Rec) (r : ProvedCore.FileCheckA) (list : Bool) (last : Option String) (N : Nat) (h : r.bound? = some N) (hg : r.given ≠ []) :
    YesLines (verifyReportA fs r list last).lines N (if list then ProvedCore.theoremNames (ProvedCore.declsOf fs) else []) r.given := by
  by_cases hq : r.given.filter ProvedCore.quotNames.contains = []
  all_goals
    cases list <;> simp only [verifyReportA, h, hq, List.isEmpty_iff, ite_true, ite_false, toString_string, String.append_assoc]
    all_goals
      refine yesLines_of (front := [_]) (mid := [_, _, _]) (back := []) (by
        simp only [hg, hq, ite_true, ite_false, Bool.false_eq_true, List.cons_append, List.nil_append, List.append_nil, List.map_nil]; rfl) (others ?_ ?_ ?_)
      · rw [first_append]; rfl
      · simp only [lastLine, toString_string, String.append_assoc]; rw [first_append]; rfl
      · rw [first_append]; rfl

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

/-- (0.14.1; 0.14.2: as lists) **The final report with exit code 0**, which is one of a yes. Its lines that begin `bound:`, `theorem:`, `axioms:` or `quotient constants:` are, kind by kind and in order, exactly these: one with the bound that the theorem about bytes speaks of; with
`--list` one for each theorem record that the file's records say, by its name, and without it none; when the records say an axiom or the quotient constants, one with the names of the axioms (`axiomsWord_eq`; `none` when there are the quotient constants alone), else none; and one with the
quotient constants' names when they are said, else none. (So a file with neither, one of the header alone among them, has neither line.) Its other words and its counts are not proved; nor is it that `escapeText`, through which each line is printed, keeps what it says. -/
theorem verify_yes_lines (bytes : ByteArray) (budget : Nat) (list : Bool) (h0 : (bytesReport bytes (ProvedCore.verifyBytes bytes budget) budget list).code = 0) :
    ∃ (N : Nat) (rd : ProvedCore.ReadBytes) (recs : {recs : List ProvedCore.Rec // rd.file.Says recs}),
      (ProvedCore.verifyBytes bytes budget).bound? = some N ∧ (ProvedCore.verifyBytes bytes budget).read = .ok rd ∧ rd.recs? = some recs ∧
      YesLines (bytesReport bytes (ProvedCore.verifyBytes bytes budget) budget list).lines N (if list then ProvedCore.theoremNames (ProvedCore.declsOf recs.1) else []) (ProvedCore.givenNames recs.1) ∧
      ∀ x, x ∈ ProvedCore.theoremNames (ProvedCore.declsOf recs.1) ↔ ∃ c v, ProvedCore.Rec.decl (.thm c v) ∈ recs.1 ∧ c.name = x := by
  rcases bytesReport_cases bytes budget list (ProvedCore.verifyBytes bytes budget) with ⟨o, ho⟩ | ⟨rd, c, M, N, hr, -, hM, -, hp, -⟩
  · rw [ho] at h0; rcases refusal_code o with h | h | h <;> rw [h] at h0 <;> exact absurd h0 (by decide)
  · obtain ⟨rd', recs, hr', hs, hb, ho⟩ := bytesReport_of_yes bytes budget list hM fun rd' h => by rw [hr] at h; cases h; exact hp
    suffices hl : YesLines (checkedReport rd' list (ProvedCore.checkDecls recs.1 budget)).lines M (if list then ProvedCore.theoremNames (ProvedCore.declsOf recs.1) else []) (ProvedCore.givenNames recs.1) by
      rw [ho]
      exact ⟨M, rd', recs, hM, hr', hs, hl, mem_theoremNames recs.1⟩
    unfold ProvedCore.checkDecls at hb ⊢
    split at hb
    · rename_i hg
      simp only [hg]
      exact verifyReport_lines _ _ _ _ hb
    · rename_i hg
      simp only [checkedReport, hs]
      exact verifyReportA_lines _ _ _ _ _ hb hg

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
