/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.14.4 (2026-12-24; 0.14.4: the environment only for a file with numbers or strings; 0.14.1: `Bool.true` among the names; until 0.13.0 LiteralBasis.lean, for numbers and strings alone). New: what a yes asks of a file's constants that Lean's kernel knows by name, and the test of it, with a proof.
-/
import ProvedCore.SayDecls
import ProvedCore.LeansLibrary_4_34_1
import ProvedCore.LeansLibrary_4_36_0

/-!
# The constants that Lean's kernel knows by name have to be Lean's own

Lean's kernel treats some constants by their names alone, whatever the file declares under them (`type_checker.cpp` and `inductive.cpp` of Lean 4.36.0; the whole list of what it does so is a table in docs/what-a-yes-rests-on.md):

* it computes with numbers: `Nat.succ` and fourteen operations, `Nat.add` to `Nat.shiftRight`, on `Nat.zero` and numbers (`kernelNames`), by its own arithmetic and not by the file's definitions, also where the file has no number written `5`;
* it takes two constants called `Bool.true` for equal without a look at their universe levels (`is_def_eq_core`, a shortcut for proofs by `decide`). With a structure of the file's own called `Bool.true.{u}` that is an equation between two of its levels, and a proof
  of every proposition follows, for the kernel (known upstream: github.com/leanprover/lean4/issues/17202);
* it takes a number for `Nat.succ` so many times at `Nat.zero`, of type `Nat`, and a string for `String.ofList` of a list, made with `List.cons`, `List.nil`, of characters, each `Char.ofNat` of a number, of type `String` (`numberNames`, `stringNames`).

With another `Nat.add` in the file, the same term is one thing to the kernel and another to the file's definitions. That is how Lean's kernel is meant: it "makes no guarantees when fed other definitions here" (Lean's own words, `primitiveTargets` in
`src/lake/Lake/CLI/Check.lean` of 4.36.0; and github.com/leanprover/lean4/issues/17202, 2026-12-15: "the official kernel expects prelude definitions to be as they are in the prelude"). So for a yes the file has to declare Lean's own:

* each of `kernelNames` that it declares at all;
* with a number in it, `Nat`; with a string, also `String.ofList`, `Char.ofNat`, `List` and `Char`.

**`LeansOwn recs n` says that `n` is Lean's own in the file, with all it is made of**, and this is the part to read: `leansLibraries` are the texts of two export files, made from the libraries of Lean 4.34.1 and Lean 4.36.0 by lean4export; `part`
is a part of what the records of one of them say (`File.Says`, the same reading as of any file); it declares `n`, and every constant that something in it names; and all of it is among the declarations `recs`; of a theorem the same statement is
enough. That the texts are of Lean's own library is trusted; they can be read, and made again (`tools/verify-bytes/make_basis.py`). A file with the constants of another version of Lean, where these differ, gets no yes.

Beside this, for the proof in bounded-fragment/link/: above 256, where a number is written with `Nat.add` and `Nat.mul`, that the environment stores the values and rules that the arithmetic with these two needs (`LeansArithmetic`; not each
constant they are made of is compared there, only what the computation unfolds).

And no constant's name begins with `_nested`: the kernel keeps this prefix for itself while it adds an inductive type, and refuses a file that uses it there (`isNested`).

And two limits, so that no number and no string of a file is so large that Lean's kernel would treat it otherwise (it counts the characters of a string in 32 bits, and refuses numbers above a size): `numberMax`, `stringMax`.
-/

namespace ProvedCore

open Fragment (Expr Name Env applyAll)
open Checker.Translate (FConst FRule FIndType FCtor FRec FDecl)

deriving instance DecidableEq for FConst, FRule, FIndType, FCtor, FRec, FDecl
deriving instance DecidableEq for Rec

/-! ## What is asked -/

/-- **The constants that have to be Lean's own wherever a file declares them**: the names in `reduce_nat` of `type_checker.cpp`, Lean 4.36.0; `Nat.zero`, which it takes for the number 0; and `Bool.true`, which it compares by name alone. (The other names that
this kernel knows, and what is asked of each, or why nothing: docs/what-a-yes-rests-on.md, "The names in the kernel's source". `eagerReduce` is not asked: it changes only the order of computing.) -/
def kernelNames : List Name :=
  ["Bool.true", "Nat.zero", "Nat.succ", "Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.mod", "Nat.div", "Nat.beq", "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight"]

/-- What a number is built from (`Nat` is one record with its constructors and its recursor). -/
def numberNames : List Name := ["Nat"]

/-- What a string is built from, beside its numbers. -/
def stringNames : List Name := ["String.ofList", "Char.ofNat", "List", "Char"]

/-- Is the first part of the name `_nested`? -/
def isNested (n : Name) : Bool := n == "_nested" || "_nested.".toList.isPrefixOf n.toList

/-- The names of the constants that a record declares. -/
def Rec.declares : Rec → List Name
  | .ax c => [c.name]
  | .quot cs => cs.map (·.name)
  | .decl (.defn c _) => [c.name]
  | .decl (.thm c _) => [c.name]
  | .decl (.induct ts cs rs) => ts.map (·.c.name) ++ cs.map (·.c.name) ++ rs.map (·.c.name)

/-- The names of the constants in a term. -/
def constantsIn : Expr → List Name
  | .const c _ => [c]
  | .app f a => constantsIn f ++ constantsIn a
  | .lam A b => constantsIn A ++ constantsIn b
  | .pi A b => constantsIn A ++ constantsIn b
  | .letE A v b => constantsIn A ++ constantsIn v ++ constantsIn b
  | .bvar _ => []
  | .sort _ => []

/-- The names of the constants that a record's terms name. -/
def Rec.mentions : Rec → List Name
  | .ax c => constantsIn c.type
  | .quot cs => cs.flatMap fun c => constantsIn c.type
  | .decl (.defn c v) => constantsIn c.type ++ constantsIn v
  | .decl (.thm c v) => constantsIn c.type ++ constantsIn v
  | .decl (.induct ts cs rs) => (ts.flatMap fun t => constantsIn t.c.type) ++ (cs.flatMap fun c => constantsIn c.c.type) ++ rs.flatMap fun r => constantsIn r.c.type ++ r.rules.flatMap fun x => constantsIn x.rhs

/-- `r` is among the declarations `recs`; an axiom, also as a theorem with that name, level parameters and statement. -/
def Declared (recs : List Rec) : Rec → Prop
  | .ax c => Rec.ax c ∈ recs ∨ ∃ v, Rec.decl (.thm c v) ∈ recs
  | r => r ∈ recs

/-- The parts of Lean's own library that hold the constants above and all they are made of, as texts of export files; of a theorem its statement alone, as an axiom record. -/
def leansLibraries : List String := [leansLibrary_4_34_1, leansLibrary_4_36_0]

/-- **The constant `n` of the declarations `recs` is Lean's own, with all it is made of.** -/
def LeansOwn (recs : List Rec) (n : Name) : Prop :=
  ∃ library ∈ leansLibraries, ∃ (g : ExportFile.File) (own part : List Rec), g.bytes = library.toUTF8 ∧ g.Says own ∧ (∀ r ∈ part, r ∈ own) ∧
    n ∈ part.flatMap Rec.declares ∧ (∀ r ∈ part, ∀ c ∈ r.mentions, c ∈ part.flatMap Rec.declares) ∧ ∀ r ∈ part, Declared recs r

/-- A number of a file is below this. (Lean's kernel refuses a number of more than 2^27 bytes; this one has some 4,150.) -/
def numberMax : Nat := 10 ^ 10000

/-- A string of a file has at most so many characters. (Lean's kernel counts them in 32 bits.) -/
def stringMax : Nat := 10000

/-! ## Numbers above 256 -/

/-- Is a number above 256 written for this record: itself, or a character's code? -/
def ExportFile.TermRec.big : ExportFile.TermRec → Bool
  | .natVal n => natLitSmall < n
  | .strVal s => s.toList.any fun c => natLitSmall < c.toNat
  | _ => false

def natT : Expr := .const "Nat" []
/-- `Nat → Nat → Nat`. -/
def natBinT : Expr := .pi natT (.pi natT natT)

/-- What the arithmetic of numbers above 256 needs of `env`: under `Nat.add` and `Nat.mul`, and the constants that computing with them unfolds, it stores the values and rules written in Numbers/Stored.lean. (Not every constant that these are made
of is compared here; that is `LeansOwn`.) -/
structure LeansArithmetic (env : Env) : Prop where
  mul : Numbers.MulOk env
  addT : Numbers.IsConst env "Nat.add" [] natBinT
  mulT : Numbers.IsConst env "Nat.mul" [] natBinT

/-- The types of the constants that a number is built from. (They follow from `LeansOwn recs "Nat"`; found by a look at the environment.) -/
structure NatTypes (env : Env) : Prop where
  zero : Numbers.IsConst env "Nat.zero" [] natT
  succ : Numbers.IsConst env "Nat.succ" [] (.pi natT natT)

def charT : Expr := .const "Char" []
def listT (a : Expr) (u : Fragment.Level) : Expr := .app (.const "List" [u]) a

/-- The types of the constants that a string is built from. -/
structure StringTypes (env : Env) : Prop where
  char : Numbers.IsConst env "Char" [] (.sort (.succ .zero))
  nil : Numbers.IsConst env "List.nil" ["u"] (.pi (.sort (.succ (.param "u"))) (listT (.bvar 0) (.param "u")))
  cons : Numbers.IsConst env "List.cons" ["u"]
    (.pi (.sort (.succ (.param "u"))) (.pi (.bvar 0) (.pi (listT (.bvar 1) (.param "u")) (listT (.bvar 2) (.param "u")))))
  ofNat : Numbers.IsConst env "Char.ofNat" [] (.pi natT charT)
  ofList : Numbers.IsConst env "String.ofList" [] (.pi (listT charT .zero) (.const "String" []))

/-- The environment of a file's declarations. -/
abbrev envOf (recs : List Rec) : Env := applyAll (fileDeclsA recs) Env.empty

/-- **What a yes asks of a file for the constants that Lean's kernel knows by name.** -/
structure KernelNamesOk (f : ExportFile.File) (recs : List Rec) : Prop where
  names : ∀ n ∈ kernelNames, n ∈ recs.flatMap Rec.declares → LeansOwn recs n
  nested : ∀ n ∈ recs.flatMap Rec.declares, isNested n = false
  number : ∀ i n : Nat, f.tables.terms[i]? = some (ExportFile.TermRec.natVal n) → n < numberMax ∧ LeansOwn recs "Nat" ∧ NatTypes (envOf recs)
  string : ∀ (i : Nat) (s : String), f.tables.terms[i]? = some (ExportFile.TermRec.strVal s) →
    s.toList.length ≤ stringMax ∧ LeansOwn recs "Nat" ∧ NatTypes (envOf recs) ∧ (∀ n ∈ stringNames, LeansOwn recs n) ∧ StringTypes (envOf recs)
  big : ∀ (i : Nat) (t : ExportFile.TermRec), f.tables.terms[i]? = some t → t.big = true → LeansArithmetic (envOf recs)

/-! ## The test -/

/-- An export file's text read, with the proof that it says what was read. (As `readRecords`, without the words for a report.) -/
def readLibrary (fileOf : ByteArray → Checker.Export.File → ExportFile.File) (library : String) : Option {own : List Rec // ∃ g : ExportFile.File, g.bytes = library.toUTF8 ∧ g.Says own} :=
  let b := library.toUTF8
  match Checker.Export.parseBytes b with
  | .error _ => none
  | .ok p =>
    let g := fileOf b p
    if h : g.bytes = b then
      match ExportFile.readNames g.tables b.size with
      | .error _ => none
      | .ok N =>
        match ExportFile.readLevels N with
        | .error _ => none
        | .ok L =>
          match ExportFile.readTerms N L with
          | .error _ => none
          | .ok A =>
            match ExportFile.sayOnesGo N A Reader.Rewrite.depthBound 0 {} {} (.new Reader.Rewrite.rewriteBudget g.tables.terms.size) ⟨#[], rfl, fun _ _ _ _ h => by simp at h⟩ #[] with
            | .error _ => none
            | .ok r => r.decls?.map fun own => ⟨own.1, g, h, own.2, N.apart⟩
    else none

def declared? (recs : List Rec) : (r : Rec) → Option (PLift (Declared recs r))
  | .ax c =>
    if h : Rec.ax c ∈ recs then some ⟨.inl h⟩
    else match hf : recs.find? fun r => match r with | .decl (.thm c' _) => decide (c' = c) | _ => false with
      | some (.decl (.thm c' v)) => if hc : c' = c then some ⟨.inr ⟨v, hc ▸ List.mem_of_find?_eq_some hf⟩⟩ else none
      | _ => none
  | .decl d => if h : Rec.decl d ∈ recs then some ⟨h⟩ else none
  | .quot cs => if h : Rec.quot cs ∈ recs then some ⟨h⟩ else none

/-- A test of every member of a list, with the proof. -/
def allOf {α : Type} {P : α → Prop} (test : (a : α) → Option (PLift (P a))) : (as : List α) → Option (PLift (∀ a ∈ as, P a))
  | [] => some ⟨fun _ h => by cases h⟩
  | a :: as => match test a with
    | some ⟨h⟩ => (allOf test as).map fun ⟨hs⟩ => ⟨fun x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ h) (hs x)⟩
    | none => none

/-- The records of `own` that the constants `ns` are made of: found, not proved; what comes out is tested. The first `Nat` bounds the rounds. -/
def partFor (own : Array (Rec × List Name)) (at_ : Std.HashMap Name Nat) (ns : List Name) : List Rec := Id.run do
  let mut keep : Std.HashSet Nat := {}
  let mut todo := ns
  for _ in [0 : 1000000] do
    match todo with
    | [] => break
    | n :: rest =>
      todo := rest
      if let some i := at_[n]? then
        unless keep.contains i do
          keep := keep.insert i
          todo := (own.getD i (.quot [], [])).2 ++ todo
  let mut out := []
  for i in [0 : own.size] do
    let j := own.size - 1 - i
    if keep.contains j then out := (own.getD j (.quot [], [])).1 :: out
  return out

/-- Are all of `ns` Lean's own in `recs`, by the one library? -/
def leansOwnIn? (fileOf : ByteArray → Checker.Export.File → ExportFile.File) (library : String) (hl : library ∈ leansLibraries) (recs : List Rec) (ns : List Name) : Option (PLift (∀ n ∈ ns, LeansOwn recs n)) :=
  match readLibrary fileOf library with
  | none => none
  | some ⟨own, hg⟩ =>
    let table := own.toArray.map fun r => (r, r.mentions.eraseDups)
    let at_ := Id.run do
      let mut m : Std.HashMap Name Nat := {}
      let mut i := 0
      for (r, _) in table do
        for n in r.declares do m := m.insert n i
        i := i + 1
      return m
    let part := partFor table at_ ns
    let names := Std.HashSet.ofList (part.flatMap Rec.declares)
    let inPart (n : Name) : Option (PLift (n ∈ part.flatMap Rec.declares)) := if h : names.contains n then some ⟨by simpa [names] using h⟩ else none
    match allOf (fun r => if h : r ∈ own then some (PLift.up h) else none) part, allOf (declared? recs) part, allOf (fun r : Rec => allOf inPart r.mentions) part, allOf inPart ns with
    | some ⟨h1⟩, some ⟨h2⟩, some ⟨h3⟩, some ⟨h4⟩ => some ⟨fun n hn => let ⟨g, hb, hs⟩ := hg; ⟨library, hl, g, own, part, hb, hs, h1, h4 n hn, h3, h2⟩⟩
    | _, _, _, _ => none

/-- Are all of `ns` Lean's own in `recs`, by one of the libraries? -/
def leansOwn? (fileOf : ByteArray → Checker.Export.File → ExportFile.File) (recs : List Rec) (ns : List Name) : Option (PLift (∀ n ∈ ns, LeansOwn recs n)) :=
  if h : ns = [] then some ⟨fun n hn => by simp [h] at hn⟩ else
    leansOwnIn? fileOf leansLibrary_4_34_1 (by simp [leansLibraries]) recs ns <|> leansOwnIn? fileOf leansLibrary_4_36_0 (by simp [leansLibraries]) recs ns

def lookIn (env : Env) : Numbers.Look env := fun c => ⟨env.find? c, rfl⟩

def leansArithmetic? (env : Env) : Option (PLift (LeansArithmetic env)) := do
  let ⟨a⟩ ← (Numbers.NumEnv.check (lookIn env)).mul
  let ⟨b⟩ ← Numbers.isConst? (lookIn env) "Nat.add" [] natBinT
  let ⟨c⟩ ← Numbers.isConst? (lookIn env) "Nat.mul" [] natBinT
  pure ⟨⟨a, b, c⟩⟩

def natTypes? (env : Env) : Option (PLift (NatTypes env)) := do
  let ⟨a⟩ ← Numbers.isConst? (lookIn env) "Nat.zero" [] natT
  let ⟨b⟩ ← Numbers.isConst? (lookIn env) "Nat.succ" [] (.pi natT natT)
  pure ⟨⟨a, b⟩⟩

def stringTypes? (env : Env) : Option (PLift (StringTypes env)) := do
  let ⟨a⟩ ← Numbers.isConst? (lookIn env) "Char" [] _
  let ⟨b⟩ ← Numbers.isConst? (lookIn env) "List.nil" ["u"] _
  let ⟨c⟩ ← Numbers.isConst? (lookIn env) "List.cons" ["u"] _
  let ⟨d⟩ ← Numbers.isConst? (lookIn env) "Char.ofNat" [] _
  let ⟨e⟩ ← Numbers.isConst? (lookIn env) "String.ofList" [] _
  pure ⟨⟨a, b, c, d, e⟩⟩

theorem not_of_any {a : Array ExportFile.TermRec} {p : ExportFile.TermRec → Bool} (h : ¬ a.any p = true) {i : Nat} {t : ExportFile.TermRec} (ht : a[i]? = some t) : p t = false := by
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.1 ht
  cases hp : p a[i] with
  | false => rfl
  | true => exact absurd (Array.any_eq_true.2 ⟨i, hi, hp⟩) h

def _root_.ProvedCore.ExportFile.TermRec.isNumber : ExportFile.TermRec → Bool
  | .natVal _ => true
  | _ => false
def _root_.ProvedCore.ExportFile.TermRec.isString : ExportFile.TermRec → Bool
  | .strVal _ => true
  | _ => false
/-- A number or a string too large? -/
def _root_.ProvedCore.ExportFile.TermRec.tooLarge : ExportFile.TermRec → Bool
  | .natVal n => decide (numberMax ≤ n)
  | .strVal s => decide (stringMax < s.toList.length)
  | _ => false

/-- The names asked for, of a file with the records `terms` and the declarations `recs`: those of `kernelNames` that it declares, and those that its numbers and strings need. -/
def askedNames (terms : Array ExportFile.TermRec) (recs : List Rec) : List Name :=
  let declared := recs.flatMap Rec.declares
  kernelNames.filter (declared.contains ·) ++ (if terms.any (fun t => t.isNumber || t.isString) then numberNames else []) ++ if terms.any (·.isString) then stringNames else []

/-- What became of the test: the proof, or the line that says what is not Lean's own. -/
abbrev NamesTest (f : ExportFile.File) (recs : List Rec) : Type := Except String (PLift (KernelNamesOk f recs))

/-- **The test**: what `KernelNamesOk` asks, or the reason why not. `fileOf` finds the records of an export's text; nothing is known of it.
Nothing here has a budget: `envOf` makes the recursors and rules of the file's blocks, however large. So `verifyBytes` asks it last, of declarations that the check has accepted, which it does only of blocks below its caps (0.14.4). -/
def kernelNamesOk? (fileOf : ByteArray → Checker.Export.File → ExportFile.File) (f : ExportFile.File) (recs : List Rec) : NamesTest f recs :=
  let terms := f.tables.terms
  if hl : terms.any (·.tooLarge) = true then .error s!"the file has a number of more than 10,000 digits or a string of more than {stringMax} characters"
  else if hn : (recs.flatMap Rec.declares).any isNested = true then .error "the name of one of its constants begins with _nested, a prefix that Lean's kernel keeps for itself"
  else match leansOwn? fileOf recs (askedNames terms recs) with
  | none =>
    -- words alone: the first name that is not Lean's own by itself
    let wrong := (askedNames terms recs).find? fun n => (leansOwn? fileOf recs [n]).isNone
    .error s!"Lean's kernel knows {wrong.getD "a constant of the file"} by name, and the file's, with the constants it is made of, is not that of Lean 4.34.1's or 4.36.0's own library"
  | some ⟨own⟩ =>
    have small : ∀ {i : Nat} {t : ExportFile.TermRec}, terms[i]? = some t → t.tooLarge = false := fun h => not_of_any hl h
    have names : ∀ n ∈ kernelNames, n ∈ recs.flatMap Rec.declares → LeansOwn recs n := fun n hn hd => own n (by
      simp only [askedNames, List.mem_append, List.mem_filter]
      exact .inl (.inl ⟨hn, by simpa using hd⟩))
    have nested : ∀ n ∈ recs.flatMap Rec.declares, isNested n = false := fun n h => by
      cases hp : isNested n with
      | false => rfl
      | true => exact absurd (List.any_eq_true.2 ⟨n, h, hp⟩) hn
    if h : terms.any (fun t => t.isNumber || t.isString) = true then
      -- the environment is worked out here, where it is asked for: it makes every block's recursor and rules
      let env := envOf recs
      match natTypes? env with
      | none => .error "the file's Nat.zero and Nat.succ do not have the types of Lean's"
      | some ⟨nat⟩ =>
        have number : LeansOwn recs "Nat" := own _ (by simp [askedNames, h, numberNames])
        let str : Option (PLift ((∃ (i : Nat) (t : ExportFile.TermRec), terms[i]? = some t ∧ t.isString = true) → (∀ n ∈ stringNames, LeansOwn recs n) ∧ StringTypes env)) :=
          if hs : terms.any (·.isString) = true then (stringTypes? env).map fun ⟨a⟩ => ⟨fun _ => ⟨fun n hn => own n (by simp only [askedNames, hs, ite_true, List.mem_append]; exact .inr hn), a⟩⟩
          else some ⟨fun ⟨_, _, ht, he⟩ => absurd he (by rw [not_of_any hs ht]; decide)⟩
        let big : Option (PLift ((∃ (i : Nat) (t : ExportFile.TermRec), terms[i]? = some t ∧ t.big = true) → LeansArithmetic env)) :=
          if hb : terms.any ExportFile.TermRec.big = true then (leansArithmetic? env).map fun ⟨a⟩ => ⟨fun _ => a⟩
          else some ⟨fun ⟨_, _, ht, he⟩ => absurd he (by rw [not_of_any hb ht]; decide)⟩
        match str, big with
        | some ⟨b⟩, some ⟨c⟩ => .ok ⟨{
            names := names, nested := nested
            number := fun i n hi => ⟨by simpa [ExportFile.TermRec.tooLarge] using small hi, number, nat⟩
            string := fun i s hi => let ⟨z, w⟩ := b ⟨i, _, hi, rfl⟩; ⟨by simpa [ExportFile.TermRec.tooLarge] using small hi, number, nat, z, w⟩
            big := fun i _ hi hb => c ⟨i, _, hi, hb⟩ }⟩
        | none, _ => .error "the constants that the file's strings are built from do not have the types of Lean's"
        | _, none => .error "the file has a number above 256, or a character with such a code, and does not declare Lean's own Nat.add and Nat.mul"
    else
      have no : ∀ {i : Nat} {t : ExportFile.TermRec}, terms[i]? = some t → (t.isNumber || t.isString) = false := fun hi => not_of_any h hi
      .ok ⟨{
        names := names, nested := nested
        number := fun i n hi => absurd (no hi) (by simp [ExportFile.TermRec.isNumber])
        string := fun i s hi => absurd (no hi) (by simp [ExportFile.TermRec.isString])
        big := fun i t hi hb => by
          have := no hi
          cases t <;> simp [ExportFile.TermRec.isNumber, ExportFile.TermRec.isString, ExportFile.TermRec.big] at this hb }⟩

end ProvedCore
