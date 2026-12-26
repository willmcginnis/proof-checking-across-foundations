/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.18.0 (2026-12-25). New: which constants of a file are opaque, by the file's own records; and that none of them is one that Lean's kernel knows by name, or one that such a constant is made of.
-/
import ProvedCore.KernelNames
import ProvedCore.HiddenFile
import ProvedCore.SayStructure
import ProvedCore.ExportFileInj

/-!
# The opaque constants of a file

`Tables.IsOpaque n`: the file has a record `opaque` whose name is `n`. It is read off the records, not off the declarations made from them, in which such a constant is a definition (`Tables.DeclSays`).

`LibraryShown H`: no constant of the parts of Lean's own library that `LeansOwn` speaks of (`leansLibraries`: what Lean's kernel computes, compares by name or writes numbers and strings with, and all these are made of) is hidden. `LeansOwn` compares the declarations, and there an opaque
`Nat.add` with Lean's value looks like Lean's own. It is not: Lean's `Nat.add` can be unfolded. So a file in which one of these is opaque gets no yes.

The kernel knows three names more, `semiOutParam`, `optParam` and `autoParam` (and `outParam`, which the library's parts have): it takes them off binder types when it looks at an inductive type. They are not among these constants. A file with an opaque one can have a yes. A block is declined when the comparison of its recursor
takes the annotation off too (`annConsumedRec`, InductSpec.lean): then `annIdentB` asks for a definition with the identity's value. One place is an exception, where a file can have a yes here and a no from Lean: the binder of the hypothesis for a reflexive field, as in `mk (f : semiOutParam D → W) : W`. The kernel takes the annotation off there, the comparison
does not ("The exception", InductSpec.lean), and with `semiOutParam` opaque Lean refuses the block that this check accepts (`semiOutParam-on-a-hypothesis-opaque`, tools/verify-bytes/opaque_files.py; nanoda and con-leche accept it). What the yes says of the model is true of it all the same.
-/

namespace ProvedCore

namespace ExportFile

open Fragment (Name)

/-- **The file declares `n` as an opaque constant**: one of its records is `opaque`, and `n` is its name. -/
def Tables.IsOpaque (T : Tables) (n : Name) : Prop := ∃ (c : Const) (v : Nat) (u : Bool) (al : List Nat), DeclRec.opaqueD c v u al ∈ T.decls.toList ∧ T.NameSays c.name n

/-- The number of the name, for an opaque constant's record. -/
def opaqueName? : DeclRec → Option Nat
  | .opaqueD c _ _ _ => some c.name
  | _ => none

/-- The names of the file's opaque constants. -/
def opaqueNames {T : Tables} (N : NamesRead T) : Except String {H : Std.HashSet Name // ∀ n, H.contains n = true ↔ T.IsOpaque n} := do
  let ns ← N.getAll (T.decls.toList.filterMap opaqueName?)
  pure ⟨.ofList ns.1, fun n => by
    have key : ∀ {is : List Nat} {ns : List Name}, Each T.NameSays is ns → (n ∈ ns ↔ ∃ i ∈ is, T.NameSays i n) := by
      intro is ns h
      induction h with
      | nil => simp
      | @cons i m is ns h1 _ ih =>
        constructor
        · intro h
          rcases List.mem_cons.1 h with rfl | h
          · exact ⟨i, List.mem_cons_self, h1⟩
          · obtain ⟨j, hj, h2⟩ := ih.1 h
            exact ⟨j, List.mem_cons_of_mem _ hj, h2⟩
        · rintro ⟨j, hj, h2⟩
          rcases List.mem_cons.1 hj with rfl | hj
          · rw [Tables.NameSays.unique h2 h1]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih.2 ⟨j, hj, h2⟩)
    rw [Std.HashSet.contains_ofList, List.contains_iff_mem, key ns.2]
    constructor
    · rintro ⟨i, hi, h⟩
      obtain ⟨d, hd, hi⟩ := List.mem_filterMap.1 hi
      cases d with
      | opaqueD c v u al => cases hi; exact ⟨c, v, u, al, hd, h⟩
      | _ => cases hi
    · rintro ⟨c, v, u, al, hd, h⟩
      exact ⟨c.name, List.mem_filterMap.2 ⟨_, hd, rfl⟩, h⟩⟩

/-! ## The names that records declare are the file's -/

variable {T : Tables}

theorem each_names {α β : Type} {R R' : α → β → Prop} {name : β → Name} (hR : ∀ a b b', R a b → R' a b' → name b = name b') :
    ∀ {as : List α} {bs bs' : List β}, Each R as bs → Each R' as bs' → bs.map name = bs'.map name
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h hs, .cons h' hs' => by rw [List.map_cons, List.map_cons, hR _ _ _ h h', each_names hR hs hs']

theorem constSays_name {c : Const} {C C' : Checker.Translate.FConst} (h : T.ConstSays c C) (h' : T.ConstSays c C') : C.name = C'.name := Tables.NameSays.unique h.1 h'.1

theorem declSays_declares {d : DeclRec} {f f' : Rec} (h : T.DeclSays d f) (h' : T.DeclSays d f') : f.declares = f'.declares := by
  cases h <;> cases h'
  case ind.ind h1 h2 h3 _ _ _ h1' h2' h3' =>
    simp only [Rec.declares, List.map_cons, List.map_nil]
    rw [constSays_name h1.1 h1'.1, each_names (name := fun x => x.c.name) (fun _ _ _ a b => constSays_name a.1 b.1) h2 h2', each_names (name := fun x => x.c.name) (fun _ _ _ a b => constSays_name a.1 b.1) h3 h3']
  all_goals exact congrArg (· :: []) (constSays_name (by assumption) (by assumption))

/-- Whatever declarations a file is read as, their names are the same. -/
theorem declsSay_declares {ds : List DeclRec} {fs fs' : List Rec} (h : T.DeclsSay ds fs) : T.DeclsSay ds fs' → fs.flatMap Rec.declares = fs'.flatMap Rec.declares := by
  induction h generalizing fs' with
  | nil => intro h'; cases h'; rfl
  | one h _ ih =>
    intro h'
    cases h' with
    | one h1 h2 => rw [List.flatMap_cons, List.flatMap_cons, declSays_declares h h1, ih h2]
    | quot => cases h
    | quot' => cases h
  | quot h1 h2 h3 h4 _ ih =>
    intro h'
    cases h' with
    | one h => cases h
    | quot h1' h2' h3' h4' h' =>
      rw [List.flatMap_cons, List.flatMap_cons, ih h']
      simp only [Rec.declares, List.map_cons, List.map_nil, constSays_name h1 h1', constSays_name h2 h2', constSays_name h3 h3', constSays_name h4 h4']
  | quot' h1 h2 h3 h4 _ ih =>
    intro h'
    cases h' with
    | one h => cases h
    | quot' h1' h2' h3' h4' h' =>
      rw [List.flatMap_cons, List.flatMap_cons, ih h']
      simp only [Rec.declares, List.map_cons, List.map_nil, constSays_name h1 h1', constSays_name h2 h2', constSays_name h3 h3', constSays_name h4 h4']

/-- An opaque constant's name is one that the declarations declare. -/
theorem declsSay_opaque {ds : List DeclRec} {fs : List Rec} (h : T.DeclsSay ds fs) {n : Name} (hn : ∃ (c : Const) (v : Nat) (u : Bool) (al : List Nat), DeclRec.opaqueD c v u al ∈ ds ∧ T.NameSays c.name n) : n ∈ fs.flatMap Rec.declares := by
  obtain ⟨c, v, u, al, hm, hn⟩ := hn
  induction h with
  | nil => cases hm
  | one h _ ih =>
    rw [List.flatMap_cons, List.mem_append]
    rcases List.mem_cons.1 hm with rfl | hm
    · cases h with
      | opaq h1 _ => exact .inl (by rw [Tables.NameSays.unique hn h1.1]; exact List.mem_cons_self)
    · exact .inr (ih hm)
  | quot _ _ _ _ _ ih | quot' _ _ _ _ _ ih =>
    rw [List.flatMap_cons, List.mem_append]
    exact .inr (ih (by simpa using hm))

end ExportFile

/-! ## Lean's own constants are not hidden -/

open Fragment (Name)

/-- **None of the constants of Lean's library that `LeansOwn` speaks of is named by `H`.** -/
def LibraryShown (H : Name → Bool) : Prop :=
  ∀ library ∈ leansLibraries, ∀ (g : ExportFile.File) (own : List Rec), g.bytes = library.toUTF8 → g.Says own → ∀ n ∈ own.flatMap Rec.declares, H n = false

theorem libraryShown_none : LibraryShown fun _ => false := fun _ _ _ _ _ _ _ _ => rfl

/-- The test for one library; else a name of it that is hidden. -/
def shownIn? (fileOf : ByteArray → Checker.Export.File → ExportFile.File) (library : String) (H : Name → Bool) :
    Except String (PLift (∀ (g : ExportFile.File) (own : List Rec), g.bytes = library.toUTF8 → g.Says own → ∀ n ∈ own.flatMap Rec.declares, H n = false)) :=
  match readLibrary fileOf library with
  | none => .error "the constants of Lean's library were not read"
  | some ⟨own, ho⟩ =>
    let names := own.flatMap Rec.declares
    match hf : names.find? H with
    | some n => .error s!"{n} is an opaque constant in the file, and Lean's kernel knows it by name, or a constant that is made of it"
    | none => .ok ⟨fun g' own' hb' hs' n hn => by
        obtain ⟨g, hb, hs⟩ := ho
        obtain rfl := ExportFile.File.bytes_injective (hb'.trans hb.symm)
        rw [ExportFile.declsSay_declares hs'.decls hs.decls] at hn
        simpa using List.find?_eq_none.1 hf n hn⟩

/-- **The test**: is none of them hidden? A file without opaque constants does not need it. -/
def libraryShown? (fileOf : ByteArray → Checker.Export.File → ExportFile.File) (H : Std.HashSet Name) : Except String (PLift (LibraryShown (fun n => H.contains n))) :=
  if h : H.isEmpty = true then .ok ⟨by
    rw [show (fun n => H.contains n) = fun _ => false from funext fun n => Std.HashSet.contains_of_isEmpty h]
    exact libraryShown_none⟩
  else match shownIn? fileOf leansLibrary_4_34_1 (fun n => H.contains n) with
    | .error e => .error e
    | .ok ⟨h1⟩ => match shownIn? fileOf leansLibrary_4_36_0 (fun n => H.contains n) with
      | .error e => .error e
      | .ok ⟨h2⟩ => .ok ⟨fun library hl => by
          simp only [leansLibraries, List.mem_cons, List.not_mem_nil, or_false] at hl
          rcases hl with rfl | rfl
          · exact h1
          · exact h2⟩

/-- So a constant that is Lean's own, and everything it is made of, is not hidden: no constant of the part that `LeansOwn` finds is. -/
theorem LibraryShown.of_leansOwn {H : Name → Bool} (h : LibraryShown H) {recs : List Rec} {n : Name} (hn : LeansOwn recs n) :
    ∃ part : List Rec, n ∈ part.flatMap Rec.declares ∧ (∀ r ∈ part, ∀ c ∈ r.mentions, c ∈ part.flatMap Rec.declares) ∧ (∀ r ∈ part, Declared recs r) ∧ ∀ c ∈ part.flatMap Rec.declares, H c = false := by
  obtain ⟨library, hl, g, own, part, hb, hs, h1, h2, h3, h4⟩ := hn
  refine ⟨part, h2, h3, h4, fun c hc => h library hl g own hb hs c ?_⟩
  obtain ⟨r, hr, hc⟩ := List.mem_flatMap.1 hc
  exact List.mem_flatMap.2 ⟨r, h1 r hr, hc⟩

end ProvedCore
