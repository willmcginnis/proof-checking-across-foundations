/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.12.0 (2026-12-23; 0.14.0: every constant that Lean's kernel knows by name; 0.14.4: these are looked at last). New: the check of a list of bytes.
-/
import ProvedCore.SayDecls
import ProvedCore.AxiomReader
import ProvedCore.EtaFile
import ProvedCore.KernelNames
import ProvedCore.OpaqueNames

/-!
# The check of the bytes of a file

`verifyBytes bytes budget` answers for a list of bytes. A yes (`bound? = some N`) means that four things were found:

1. the bytes are what the exporter writes for a header and a list of records (`ExportFile.File`): the records are written back, and every byte compared; and each record stands after those it speaks of;
2. the records say the declarations that were checked (`ExportFile.File.Says`): each was made with a proof of it (`SayDecls.lean`);
3. the check of these declarations says yes (`checkHiding`): `checkFile` when they are declarations alone, `checkFileA` when an axiom or the quotient constants are among them, and (0.18.0) `checkFileH`, whatever else they are, when the file has opaque constants, whose values it hides;
4. the constants that Lean's kernel writes numbers and strings with, if the file has any, and `Nat.add` and the other operations that the kernel computes, and `Bool.true`, if the file declares them, are Lean's own (`KernelNamesOk`, KernelNames.lean), and none of these, nor what they are made of, is an opaque constant of the file (`LibraryShown`, OpaqueNames.lean).

What a yes implies is `BoundedFragmentLink.verifyBytes_yes` and `verifyBytes_means` (bounded-fragment/link/), whose only hypothesis it is.
(0.15.0) There is a second kind of yes, with structure eta (`boundEta? = some N`): then the third point is `checkEta`'s, after a first check that was no yes, and what follows is `verifyBytes_means_eta`.

**Nothing vouches for how the records are found** (`fileOf`): the vendored parser reads the bytes, and what it says is turned into a header and records. If it misread a byte, what is written back differs from the
file, and there is no yes. The guards and the lines that say why a file is declined are those of `readBytesA`, at the same places; its literal pins are not asked any more (0.14.0), since the fourth point asks more, with a proof.
-/

namespace ProvedCore

open Checker (Export.File)
open Reader (Mark ReadA)

namespace ExportFile

/-! ## The text, written fast -/

/-- `File.text`, each line put at the end of the one text. -/
def linesOnto (out : String) (k : Next) : List Record → String
  | [] => out
  | r :: rs => linesOnto (out ++ r.line k) (k.after r) rs

theorem linesOnto_eq (rs : List Record) : ∀ (out : String) (k : Next), linesOnto out k rs = out ++ lines k rs := by
  induction rs with
  | nil => intro out k; simp [linesOnto, lines]
  | cons r rs ih => intro out k; rw [linesOnto, ih, lines, String.append_assoc]

def File.bytesFast (f : File) : ByteArray := (linesOnto f.header.line {} f.records).toUTF8

/-- The compiled program runs the second for the first. -/
@[csimp] theorem File.bytes_eq : @File.bytes = @File.bytesFast := by
  funext f; rw [File.bytes, File.bytesFast, linesOnto_eq]; rfl

/-! ## The records, found by the vendored parser -/

open Checker.Export in
def binderOf : BInfo → Binder
  | .default => .default | .implicit => .implicit | .strictImplicit => .strictImplicit | .instImplicit => .instImplicit

def nameOf : Checker.Export.NameEnt → NameRec
  | .anon => .str 0 ""
  | .str p s => .str p s
  | .num p n => .num p n

def levelOf : Checker.Export.LevelEnt → LevelRec
  | .zero => .succ 0
  | .succ u => .succ u
  | .max a b => .max a b
  | .imax a b => .imax a b
  | .param n => .param n

def termOf : Checker.Export.ExprEnt → TermRec
  | .bvar k => .bvar k
  | .sort u => .sort u
  | .const n us => .const n us
  | .app f a => .app f a
  | .lam x b t e => .lam x (binderOf b) t e
  | .forallE x b t e => .forallE x (binderOf b) t e
  | .letE x d t v e => .letE x d t v e
  | .proj n k s => .proj n k s
  | .natVal n => .natVal n
  | .strVal s => .strVal s

def constOf (c : Checker.Export.CV) : Const := ⟨c.name, c.levelParams, c.type⟩

def hintsOf : Option Checker.Export.Hints → Hints
  | some .abbrev => .abbrev
  | some (.regular n) => .regular n
  | _ => .opaque

def safetyOf (s : String) : Safety := if s == "safe" then .safe else if s == "partial" then .partial else .unsafe

def quotKindOf (s : String) : QuotKind := if s == "type" then .type else if s == "ctor" then .ctor else if s == "lift" then .lift else .ind

/-- A key that is missing is given some value: the file has no such record then, and what is written back differs. -/
def declOf : Checker.Export.DeclEnt → DeclRec
  | .axiomD c u => .axiomD (constOf c) u
  | .defnD c v h s all => .defnD (constOf c) v (hintsOf h) (safetyOf s) (all.getD [])
  | .thmD c v all => .thmD (constOf c) v (all.getD [])
  | .opaqueD c v u all => .opaqueD (constOf c) v u (all.getD [])
  | .quotD c k => .quotD (constOf c) (quotKindOf k)
  | .indD b => .indD (b.types.map fun t => ⟨constOf t.cv, t.all.getD [], t.ctors, t.isRec, t.isReflexive, t.isUnsafe, t.numIndices, t.numNested, t.numParams⟩)
      (b.ctors.map fun c => ⟨constOf c.cv, c.cidx.getD 0, c.induct.getD 0, c.isUnsafe, c.numFields, c.numParams⟩)
      (b.recs.map fun r => ⟨constOf r.cv, r.all.getD [], r.isUnsafe, r.k, r.numIndices, r.numMinors, r.numMotives, r.numParams, r.rules.map fun x => ⟨x.ctor, x.nfields, x.rhs⟩⟩)

/-- The strings of the header line. -/
def headerOf (line : String) : Header :=
  let b := line.toUTF8
  let v : Checker.Json.Value := match Checker.Json.parseValue b (b.size + 2) 0 0 with
    | .ok (v, _) => v
    | .error _ => .null
  let at_ (path : List String) : String :=
    match path.foldl (fun (v : Checker.Json.Value) k => match v with | .obj kvs => (kvs.lookup k).getD .null | _ => .null) v with
    | .str s => s
    | _ => ""
  ⟨at_ ["meta", "exporter", "name"], at_ ["meta", "exporter", "version"], at_ ["meta", "lean", "githash"], at_ ["meta", "lean", "version"]⟩

/-- Where the line ends in which byte `i` stands: at its line feed, or at the end of the file. -/
def lineEnd (b : ByteArray) (i : Nat) : Nat :=
  if h : i < b.size then if b[i] == 10 then i else lineEnd b (i + 1) else i
termination_by b.size - i

/-- The records of the lines from byte `start` on, put after `out`: `a`, `l`, `t`, `d` are the numbers of the next name, level, term and declaration of `f`, `line` that of the line. The first `Nat`
bounds the lines. -/
def recordsGo (b : ByteArray) (f : Export.File) : Nat → (start line a l t d : Nat) → Array Record → Array Record
  | 0, _, _, _, _, _, _, out => out
  | fuel + 1, start, line, a, l, t, d, out =>
    if start < b.size then
      let next := lineEnd b start + 1
      match f.decls[d]? with
      | some (e, n) =>
        if n == line then recordsGo b f fuel next (line + 1) a l t (d + 1) (out.push (.decl (declOf e)))
        else other fuel next out start line a l t d
      | none => other fuel next out start line a l t d
    else out
where
  /-- A line that is no declaration's: one that begins `{"in"` is the next name, one that begins `{"il"` the next level, any other the next term. -/
  @[inline] other (fuel next : Nat) (out : Array Record) (start line a l t d : Nat) : Array Record :=
    let x := b.get! (start + 2)
    let y := b.get! (start + 3)
    if x == 105 && y == 110 then recordsGo b f fuel next (line + 1) (a + 1) l t d (out.push (.name (nameOf (f.names.getD a .anon))))
    else if x == 105 && y == 108 then recordsGo b f fuel next (line + 1) a (l + 1) t d (out.push (.level (levelOf (f.levels.getD l .zero))))
    else recordsGo b f fuel next (line + 1) a l (t + 1) d (out.push (.term (termOf (f.exprs.getD t (.bvar 0)))))

/-- The header, and the records in the order of the lines. -/
def fileOf (b : ByteArray) (f : Export.File) : File :=
  let n := f.names.size + f.levels.size + f.exprs.size + f.decls.size
  ⟨headerOf (f.header.getD ""), (recordsGo b f (n + 1) (lineEnd b 0 + 1) 2 1 1 0 0 (Array.mkEmpty n)).toList⟩

/-- The first byte at which `a` differs from `b`, or `a`'s end. -/
def differsAt (a b : ByteArray) (i : Nat) : Nat :=
  if h : i < a.size ∧ i < b.size then if a[i]'h.1 == b[i]'h.2 then differsAt a b (i + 1) else i else i
termination_by a.size - i

/-- The first line in which `a` differs from `b`: its number, and its text in `a` (300 bytes at most), white space at its end included. For the report. -/
def firstDifference (a b : ByteArray) : Nat × String := Id.run do
  let i := differsAt a b 0
  let mut line := 1
  let mut start := 0
  repeat
    let e := lineEnd a start
    if e < i && e + 1 < a.size then
      line := line + 1
      start := e + 1
    else break
  return (line, (String.fromUTF8? (a.extract start (min (lineEnd a start) (start + 300)))).getD "")

end ExportFile

/-! ## Reading -/

/-- What was read: what 0.11.2's `readBytesA` gives; the file as a header and records; and, unless a projection could not be rewritten, the declarations the records say. -/
structure ReadBytes where
  old : ReadA
  file : ExportFile.File
  recs? : Option {recs : List Rec // file.Says recs}
  /-- (0.18.0) The names of the file's opaque constants. -/
  hidden : {H : Std.HashSet Fragment.Name // ∀ n, H.contains n = true ↔ file.tables.IsOpaque n}

def outcomeOf (m : String) : Reader.Outcome := ⟨if m.startsWith "DECLINED" then 2 else 3, [if m.startsWith "DECLINED" || m.startsWith "ERROR" then m else "ERROR: malformed input: " ++ m]⟩

def orOutcome {α : Type} : Except String α → Except Reader.Outcome α
  | .ok a => .ok a
  | .error m => .error (outcomeOf m)

/-- **The reader.** The steps of `Reader.readBytesA`, in its order and with its words; the names, levels, terms and declarations are made from the records, with proofs. (0.14.3) The rewrite
of projections may spend `Rewrite.rewriteBudgetFor budget`, `budget` being what the check of a declaration may. -/
def readRecords (bytes : ByteArray) (budget : Nat) : Except Reader.Outcome ReadBytes := do
  match Reader.scan bytes with
    | .ok () => pure ()
    | .error (line, .malformed msg) => throw (Reader.Outcome.mk 3 [s!"ERROR: malformed input: line {line}: {msg}"])
    | .error (line, .declined msg) => throw (Reader.Outcome.mk 2 [s!"DECLINED: line {line}: {msg}"])
  let f₀ ← match Checker.Export.parseBytes bytes with
    | .ok f => pure f
    | .error msg => throw (Reader.Outcome.mk 3 [s!"ERROR: malformed input: {msg}"])
  let f := Reader.opaquesIn (Reader.standIns f₀)
  let rs := Reader.frontDoorReasons f
  unless rs.isEmpty do
    throw (Reader.Outcome.mk 2 [s!"DECLINED: outside the supported part: {" ".intercalate rs}"])
  let file := ExportFile.fileOf bytes f₀
  let N ← orOutcome (ExportFile.readNames file.tables bytes.size)
  let names := N.texts
  if let some line := Reader.longNameGuard f names then throw (Reader.Outcome.mk 2 [line])
  if let some line := Reader.largeLiteralGuard f names then throw (Reader.Outcome.mk 2 [line])
  if let some line := Reader.strLiteralGuard f names then throw (Reader.Outcome.mk 2 [line])
  let L ← orOutcome (ExportFile.readLevels N)
  let A ← orOutcome (ExportFile.readTerms N L)
  let ones := ExportFile.sayOnesGo N A Reader.Rewrite.depthBound 0 {} {} (.new (Reader.Rewrite.rewriteBudgetFor budget) file.tables.terms.size) ⟨#[], rfl, fun _ _ _ _ h => by simp at h⟩ #[]
  let H ← orOutcome (ExportFile.opaqueNames N)
  let marks := f₀.decls.toList.map fun (d, _) => Reader.markOf d
  for (d, _) in f₀.decls do
    if Reader.markOf d == .ax then
      let n := Reader.recordName names d
      unless coveredAxioms.contains n do throw (Reader.Outcome.mk 2 [Reader.otherAxiomLine n])
  unless Reader.quotRuns marks do throw (Reader.Outcome.mk 2 [Reader.quotRunsLine])
  if marks.any (· != .decl) then
    if let some line := Reader.auxNameLine f₀ names then throw (Reader.Outcome.mk 2 [line])
  let tr : Except Checker.Translate.Failure Reader.Rewrite.Result := match ones with
    | .ok r => .ok ⟨r.pinned, r.rewritten⟩
    | .error e => .error e
  let lastQuot := f₀.decls.back?.bind fun (d, _) => match Reader.markOf d with
    | .quot _ => some (Reader.recordName names d)
    | _ => none
  let old : ReadA := ⟨f₀, tr, marks, lastQuot⟩
  match ones with
  | .error _ => pure ⟨old, file, none, H⟩
  | .ok r =>
    match r.decls? with
    | some recs => pure ⟨old, file, some ⟨recs.1, recs.2, N.apart⟩, H⟩
    | none => throw (Reader.Outcome.mk 2 [Reader.quotRunsLine])

/-! ## The check -/

/-- What was asked of the declarations: `checkFile` when they are declarations alone, `checkFileA` when an axiom or the quotient constants are among them, and (0.18.0) `checkFileH` when the file has opaque constants. -/
inductive DeclsChecked where
  | plain (decls : List Checker.Translate.FDecl) (r : FileCheck)
  | given (r : FileCheckA)
  | hidden (r : FileCheckA)

def DeclsChecked.bound? : DeclsChecked → Option Nat
  | .plain _ r => r.bound?
  | .given r => r.bound?
  | .hidden r => r.bound?

/-- The check of declarations, at the bounds the command tries. -/
def checkDecls (recs : List Rec) (budget : Nat) : DeclsChecked :=
  match givenNames recs with
  | [] => .plain (declsOf recs) (checkFile verifyBounds (declsOf recs) budget)
  | _ => .given (checkFileA verifyBounds recs budget)

/-- (0.18.0) The check of declarations, the values of the opaque constants `H` hidden from what follows them. Without such constants it is `checkDecls`. -/
def checkHiding (H : Std.HashSet Fragment.Name) (recs : List Rec) (budget : Nat) : DeclsChecked :=
  if H.isEmpty then checkDecls recs budget else .hidden (checkFileH (fun n => H.contains n) verifyBounds recs budget)

/-- (0.15.0) What became of each record in the first check. -/
def DeclsChecked.items : DeclsChecked → List RecItem
  | .plain _ r => itemsOfRun r.st
  | .given r => r.run.items
  | .hidden r => r.run.items

/-- (0.15.0) The names of the declined definitions and theorems whose first check came to a place where structure eta would have been asked. -/
def DeclsChecked.asked : DeclsChecked → List Fragment.Name
  | .plain _ r => r.st.askedR
  | .given r => r.run.asked
  | .hidden r => r.run.asked

theorem contains_none {H : Std.HashSet Fragment.Name} (h : H.isEmpty = true) : (fun n => H.contains n) = noneHidden := funext fun _ => Std.HashSet.contains_of_isEmpty h

theorem known_decls {recs : List Rec} {budget : Nat} : Known noneHidden (checkDecls recs budget).items := by
  unfold checkDecls
  split
  · exact known_run _
  · exact known_runA

theorem known_items {H : Std.HashSet Fragment.Name} {recs : List Rec} {budget : Nat} : Known (fun n => H.contains n) (checkHiding H recs budget).items := by
  unfold checkHiding
  split
  · rename_i h
    rw [contains_none h]
    exact known_decls
  · exact known_runH

theorem decls_srcs {recs : List Rec} {budget : Nat} (h : (checkDecls recs budget).items.length = recs.length) : (checkDecls recs budget).items.map (·.src) = recs := by
  unfold checkDecls at h ⊢
  split at h
  · rename_i hg
    obtain ⟨ds, rfl⟩ := eq_decls_of_givenNames hg
    have hd : declsOf (ds.map .decl) = ds := by simp [declsOf, List.filterMap_map, Function.comp_def]
    rw [hd] at h ⊢
    exact run_srcs (by simpa [DeclsChecked.items, itemsOfRun, checkFile] using h)
  · exact runA_srcs h

theorem items_srcs {H : Std.HashSet Fragment.Name} {recs : List Rec} {budget : Nat} (h : (checkHiding H recs budget).items.length = recs.length) :
    (checkHiding H recs budget).items.map (·.src) = recs := by
  unfold checkHiding at h ⊢
  by_cases he : H.isEmpty = true
  · rw [ite_eq_left he] at h ⊢
    exact decls_srcs h
  · rw [ite_eq_right he] at h ⊢
    exact runH_srcs h

/-- **What a yes to declarations says**: `N` is one of the bounds tried, every declaration is accepted where it stands (`FileOk`), and the level census passes at `N`. -/
def Accepted (recs : List Rec) (N : Nat) : Prop :=
  N ∈ verifyBounds ∧ FileOk false Fragment.Env.empty recs ∧ ∃ A, BoundedFragment.levelCensus N A (fileDeclsA recs) = true ∧ coversZero A (fileDeclsA recs) = true

theorem checkDecls_accepted {recs : List Rec} {budget N : Nat} (h : (checkDecls recs budget).bound? = some N) : Accepted recs N := by
  unfold checkDecls at h
  split at h
  · rename_i hg
    obtain ⟨ds, rfl⟩ := eq_decls_of_givenNames hg
    have hd : declsOf (ds.map .decl) = ds := by simp [declsOf, List.filterMap_map, Function.comp_def]
    rw [hd] at h
    exact checkFileA_yes ((checkFileA_bound_decls _ _ _ _).trans h)
  · exact checkFileA_yes h

/-- (0.18.0) **What a yes to declarations with opaque constants says**: as `Accepted`, and every declaration is accepted where the values of the opaque constants before it are hidden. -/
theorem checkHiding_accepted {H : Std.HashSet Fragment.Name} {recs : List Rec} {budget N : Nat} (h : (checkHiding H recs budget).bound? = some N) :
    Accepted recs N ∧ FileOkH (fun n => H.contains n) false Fragment.Env.empty recs := by
  unfold checkHiding at h
  split at h
  · rename_i he
    have h1 := checkDecls_accepted h
    exact ⟨h1, by rw [contains_none he]; exact h1.2.1.toH⟩
  · obtain ⟨h1, h2, h3⟩ := checkFileH_yes h
    exact ⟨⟨h1, h2.fileOk .empty, h3⟩, h2⟩

/-- (0.15.0) The answer of the second look at the declarations, with structure eta (`EtaFile.lean`). -/
structure EtaCheck where
  /-- `some N`: the declarations are accepted with structure eta, at the bound `N`. -/
  bound? : Option Nat
  /-- The definitions and theorems that need the rule, when every record is accepted. -/
  needed : List Fragment.Name := []
  /-- The first record that is not accepted with structure eta either, and why. -/
  stopped : Option EtaStop := none
  /-- What it cost, for the report. -/
  cost : EtaCost := {}

/-- **The second look**, at declarations that con-leche's rules did not settle: `c` is the first check's answer. None when it would be in vain (`mayPass`): a record was rejected, or one was declined that has the same environment in the second run and never came to a place where the rule would be asked. -/
def checkEta (H : Std.HashSet Fragment.Name) (recs : List Rec) (budget : Nat) (c : DeclsChecked) (hc : c = checkHiding H recs budget) : Option EtaCheck :=
  if h : c.items.length = recs.length ∧ mayPass (fun n => H.contains n) (Std.HashSet.ofList c.asked).contains c.items = true ∧ (c.items.any fun it => match it.outcome with | .accepted => false | _ => true) = true then
    match etaRun (fun n => H.contains n) budget c.items (by subst hc; exact known_items) with
    | .error e => some { bound? := none, stopped := some e, cost := e.cost }
    | .ok ⟨(ns, cost), _⟩ => some { bound? := firstBound verifyBounds (fileDeclsA recs) defaultLevelBudget, needed := ns, cost }
  else none

/-- **What a yes of the second look was found to be**: every record is accepted where it stands, by con-leche's rules and structure eta, and the level census passes at the bound. -/
theorem checkEta_yes {H : Std.HashSet Fragment.Name} {recs : List Rec} {budget N : Nat} {c : DeclsChecked} {hc : c = checkHiding H recs budget} {e : EtaCheck} (h : checkEta H recs budget c hc = some e) (hN : e.bound? = some N) :
    N ∈ verifyBounds ∧ FileOkHE (fun n => H.contains n) false Fragment.Env.empty recs ∧ ∃ A, BoundedFragment.levelCensus N A (fileDeclsA recs) = true ∧ coversZero A (fileDeclsA recs) = true := by
  unfold checkEta at h
  split at h
  · rename_i h0
    split at h
    · cases h; cases hN
    · rename_i ns hok _
      cases h
      have h1 : firstBound verifyBounds (fileDeclsA recs) defaultLevelBudget = some N := hN
      unfold firstBound at h1
      have h2 := List.find?_some h1
      simp only [levelsBelow, Bool.and_eq_true] at h2
      refine ⟨List.mem_of_find?_eq_some h1, ?_, _, h2.1, h2.2⟩
      subst hc
      rw [items_srcs h0.1] at hok
      exact hok
  · cases h

/-- (0.18.0) The test of the constants that Lean's kernel knows by name: they are Lean's own (`kernelNamesOk?`), and neither they nor what they are made of is opaque in the file (`libraryShown?`). -/
def namesOk? (f : ExportFile.File) (recs : List Rec) (H : Std.HashSet Fragment.Name) : Except String (PLift (KernelNamesOk f recs ∧ LibraryShown fun n => H.contains n)) :=
  match libraryShown? ExportFile.fileOf H with
  | .error e => .error e
  | .ok ⟨h1⟩ => match kernelNamesOk? ExportFile.fileOf f recs with
    | .error e => .error e
    | .ok ⟨h2⟩ => .ok ⟨h2, h1⟩

/-- The answer of `verifyBytes`. -/
structure BytesCheck where
  /-- What was read, or the line that ended the reading. -/
  read : Except Reader.Outcome ReadBytes
  /-- What became of the declarations, if they were read. -/
  checked : Option DeclsChecked := none
  /-- Are the bytes what the exporter writes for the records, each after those it speaks of? -/
  written : Bool := false
  /-- The first reason why the constants that Lean's kernel knows by name are not Lean's own. None when they are (`KernelNamesOk`); and (0.14.4) none when they were not looked at, because there is another reason for a no: the
  declarations are not accepted at a bound, or the bytes are not what the exporter writes. The command names that other reason, as before. -/
  names : Option String := none
  /-- `some N`: yes by con-leche's rules, at the bound `N`. `none`: no yes of this kind; there may be one of the other, `boundEta?`. -/
  bound? : Option Nat := none
  /-- (0.15.0) The second look, with structure eta, if there was one. -/
  eta : Option EtaCheck := none
  /-- (0.15.0) `some N`: **yes with structure eta**, at the bound `N`: con-leche's rules alone did not settle the file (`bound?` is none), and with the one rule more every declaration is accepted. -/
  boundEta? : Option Nat := none

/-- **The check of a list of bytes.** (0.15.0) When con-leche's rules do not settle the declarations, they may be looked at once more, with structure eta (`checkEta` says when); a yes of that look is told apart: it is in `boundEta?`, and `bound?` stays none. (0.14.4) The constants that Lean's kernel knows by name are looked at last, and only when all else says yes. Until 0.14.3 they were looked at in every successfully translated file: also in one that the check had refused because
its terms are too large, and what `kernelNamesOk?` makes of the declarations has no budget. -/
def verifyBytes (bytes : ByteArray) (budget : Nat) : BytesCheck :=
  match readRecords bytes budget with
  | .error o => { read := .error o }
  | .ok r =>
    match r.recs? with
    | none => { read := .ok r }
    | some recs =>
      let written : Bool := decide (r.file.bytes = bytes) && r.file.inOrder
      let c := checkHiding r.hidden.1 recs.1 budget
      match c.bound?, written with
      | some N, true =>
        match namesOk? r.file recs.1 r.hidden.1 with
        | .ok _ => { read := .ok r, checked := some c, written := true, bound? := some N }
        | .error why => { read := .ok r, checked := some c, written := true, names := some why }
      | none, true =>
        match checkEta r.hidden.1 recs.1 budget c rfl with
        | some e => match e.bound? with
          | some N =>
            match namesOk? r.file recs.1 r.hidden.1 with
            | .ok _ => { read := .ok r, checked := some c, written := true, eta := some e, boundEta? := some N }
            | .error why => { read := .ok r, checked := some c, written := true, eta := some e, names := some why }
          | none => { read := .ok r, checked := some c, written := true, eta := some e }
        | none => { read := .ok r, checked := some c, written := true }
      | _, false => { read := .ok r, checked := some c, written := false }

/-- **What a yes was found to be**, of what the answer holds. -/
theorem verifyBytes_read {bytes : ByteArray} {budget N : Nat} (h : (verifyBytes bytes budget).bound? = some N) :
    ∃ r recs, (verifyBytes bytes budget).read = .ok r ∧ r.recs? = some recs ∧ r.file.bytes = bytes ∧ r.file.inOrder = true ∧ (KernelNamesOk r.file recs.1 ∧ LibraryShown fun n => r.hidden.1.contains n) ∧
      (checkHiding r.hidden.1 recs.1 budget).bound? = some N := by
  unfold verifyBytes at h ⊢
  split at h
  · cases h
  · rename_i r hr
    split at h
    · cases h
    · rename_i recs hrecs
      simp only at h
      split at h
      · rename_i hc hw
        split at h
        · rename_i hl hk
          have hw' := hw
          rw [Bool.and_eq_true, decide_eq_true_eq] at hw
          cases h
          refine ⟨r, recs, ?_, hrecs, hw.1, hw.2, hl.down, hc⟩
          simp only [hc, hw']
        · cases h
      · split at h
        · split at h
          · split at h <;> cases h
          · cases h
        · cases h
      · cases h

/-- **What a yes with structure eta was found to be**, of what the answer holds. (0.15.0) -/
theorem verifyBytes_readHE {bytes : ByteArray} {budget N : Nat} (h : (verifyBytes bytes budget).boundEta? = some N) :
    ∃ r recs, (verifyBytes bytes budget).read = .ok r ∧ r.recs? = some recs ∧ r.file.bytes = bytes ∧ r.file.inOrder = true ∧ (KernelNamesOk r.file recs.1 ∧ LibraryShown fun n => r.hidden.1.contains n) ∧
      N ∈ verifyBounds ∧ FileOkHE (fun n => r.hidden.1.contains n) false Fragment.Env.empty recs.1 ∧ ∃ A, BoundedFragment.levelCensus N A (fileDeclsA recs.1) = true ∧ coversZero A (fileDeclsA recs.1) = true := by
  unfold verifyBytes at h ⊢
  split at h
  · cases h
  · rename_i r hr
    split at h
    · cases h
    · rename_i recs hrecs
      simp only at h
      split at h
      · split at h <;> cases h
      · rename_i hc hw
        split at h
        · rename_i e he
          split at h
          · rename_i N' hN
            split at h
            · rename_i hl hk
              have hw' := hw
              rw [Bool.and_eq_true, decide_eq_true_eq] at hw
              cases h
              refine ⟨r, recs, ?_, hrecs, hw.1, hw.2, hl.down, checkEta_yes he hN⟩
              simp only [hc, hw', he, hN]
            · cases h
          · cases h
        · cases h
      · cases h

/-- **What a yes was found to be.** -/
theorem verifyBytes_found {bytes : ByteArray} {budget N : Nat} (h : (verifyBytes bytes budget).bound? = some N) :
    ∃ (f : ExportFile.File) (recs : List Rec), f.bytes = bytes ∧ f.inOrder = true ∧ f.Says recs ∧ KernelNamesOk f recs ∧ Accepted recs N := by
  obtain ⟨r, recs, -, -, h1, h2, h3, h4⟩ := verifyBytes_read h
  exact ⟨r.file, recs.1, h1, h2, recs.2, h3.1, (checkHiding_accepted h4).1⟩

/-- **What a yes with structure eta was found to be.** (0.15.0) The parts about the bytes are those of `verifyBytes_found`. -/
theorem verifyBytes_foundEta {bytes : ByteArray} {budget N : Nat} (h : (verifyBytes bytes budget).boundEta? = some N) :
    ∃ (f : ExportFile.File) (recs : List Rec), f.bytes = bytes ∧ f.inOrder = true ∧ f.Says recs ∧ KernelNamesOk f recs ∧
      N ∈ verifyBounds ∧ FileOkE false Fragment.Env.empty recs ∧ ∃ A, BoundedFragment.levelCensus N A (fileDeclsA recs) = true ∧ coversZero A (fileDeclsA recs) = true := by
  obtain ⟨r, recs, -, -, h1, h2, h3, h4, h5, h6⟩ := verifyBytes_readHE h
  exact ⟨r.file, recs.1, h1, h2, recs.2, h3.1, h4, h5.fileOkE .empty, h6⟩

end ProvedCore
