/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.12.0 (2026-12-23). New: two export files are never written as the same bytes.
-/
import ProvedCore.ExportFile

/-!
# One reading

`File.bytes_injective`: if two export files have the same bytes, they are the same file, header and records. So "the file with these bytes" is one file.

The proof is a reader so plain that it undoes the writer: `record? (r.line k ++ s) = some (r, s)`. It is a device of the proof, and never run.
-/

namespace ProvedCore.ExportFile

namespace OneReading

abbrev S := List Char

/-! ## Numbers, fixed text, strings -/

def num? (s : S) : Option (Nat × S) :=
  if s.takeWhile Char.isDigit = [] then none else some (Nat.ofDigitChars 10 (s.takeWhile Char.isDigit) 0, s.dropWhile Char.isDigit)

theorem takeWhile_digits {l : S} (h : ∀ c ∈ l, c.isDigit = true) {c : Char} (hc : c.isDigit = false) (s : S) :
    (l ++ c :: s).takeWhile Char.isDigit = l ∧ (l ++ c :: s).dropWhile Char.isDigit = c :: s := by
  induction l with
  | nil => simp [hc]
  | cons a l ih =>
    have ha := h a (by simp)
    have := ih (fun c hc => h c (by simp [hc]))
    simp [ha, this.1, this.2]

@[simp] theorem num?_num (n : Nat) (c : Char) (s : S) (hc : c.isDigit = false) : num? ((nat n).toList ++ c :: s) = some (n, c :: s) := by
  have t := takeWhile_digits (l := Nat.toDigits 10 n) (fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc) hc s
  unfold num? nat
  rw [Nat.toList_repr, t.1, t.2, ite_eq_right_iff.2 (fun h => absurd h Nat.toDigits_ne_nil), Nat.ofDigitChars_ten_toDigits]

def lit? : S → S → Option S
  | [], s => some s
  | _ :: _, [] => none
  | c :: p, d :: s => if c = d then lit? p s else none

def hexV (c : Char) : Nat := if c.toNat < 58 then c.toNat - 48 else c.toNat - 87

theorem hex_ok : ∀ n, n < 32 → 16 * hexV (Nat.digitChar (n / 16)) + hexV (Nat.digitChar (n % 16)) = n := by decide

def chars? : S → Option (S × S)
  | '"' :: s => some ([], s)
  | '\\' :: 'u' :: '0' :: '0' :: a :: b :: s => (chars? s).map fun (l, s) => (Char.ofNat (16 * hexV a + hexV b) :: l, s)
  | '\\' :: 'n' :: s => (chars? s).map fun (l, s) => ('\n' :: l, s)
  | '\\' :: 'r' :: s => (chars? s).map fun (l, s) => ('\r' :: l, s)
  | '\\' :: c :: s => (chars? s).map fun (l, s) => (c :: l, s)
  | c :: s => (chars? s).map fun (l, s) => (c :: l, s)
  | [] => none

theorem chars?_escape (c : Char) (s : S) : chars? ((escape c).toList ++ s) = (chars? s).map fun (l, s) => (c :: l, s) := by
  unfold escape
  split
  · subst c; simp [chars?]
  split
  · subst c; simp [chars?]
  split
  · subst c; simp [chars?]
  split
  · subst c; simp [chars?]
  split
  · rename_i h
    have : Char.ofNat (16 * hexV (Nat.digitChar (c.toNat / 16)) + hexV (Nat.digitChar (c.toNat % 16))) = c := by
      rw [hex_ok _ h]; exact Char.ofNat_toNat c
    simp [chars?, this]
  · rename_i h1 h2 h3 h4 h5
    simp only [String.toList_ofList, List.cons_append, List.nil_append]
    rw [chars?.eq_def]
    split <;> simp_all

theorem foldl_escape (l : S) (out : String) : (l.foldl (fun out c => out ++ escape c) out).toList = out.toList ++ l.flatMap fun c => (escape c).toList := by
  induction l generalizing out with
  | nil => simp
  | cons c l ih => simp [ih]

theorem toList_quote (x : String) : (quote x).toList = '"' :: (x.toList.flatMap (fun c => (escape c).toList) ++ ['"']) := by
  simp [quote, String.foldl_eq_foldl_toList, foldl_escape]

theorem chars?_all (l s : S) : chars? (l.flatMap (fun c => (escape c).toList) ++ '"' :: s) = some (l, s) := by
  induction l with
  | nil => simp [chars?]
  | cons c l ih => rw [List.flatMap_cons, List.append_assoc, chars?_escape, ih]; rfl

def str? : S → Option (String × S)
  | '"' :: s => (chars? s).map fun (l, s) => (String.ofList l, s)
  | _ => none

@[simp] theorem str?_quote (x : String) (s : S) : str? ((quote x).toList ++ s) = some (x, s) := by
  simp [toList_quote, str?, chars?_all]

def bool? (s : S) : Option (Bool × S) := ((lit? "true".toList s).map (true, ·)).or ((lit? "false".toList s).map (false, ·))
@[simp] theorem bool?_bool (b : Bool) (s : S) : bool? ((bool b).toList ++ s) = some (b, s) := by cases b <;> simp [bool, bool?, lit?]

/-! ## Lists -/

/-- `item?` undoes `item` when no digit follows. -/
def Undoes {α : Type} (item? : S → Option (α × S)) (item : α → String) : Prop :=
  ∀ x c s, c.isDigit = false → item? ((item x).toList ++ c :: s) = some (x, c :: s)

def listRest? {α : Type} (item? : S → Option (α × S)) : Nat → S → Option (List α × S)
  | 0, _ => none
  | k + 1, s =>
    match s with
    | ']' :: s => some ([], s)
    | ',' :: s => do
      let (b, s) ← item? s
      let (l, s) ← listRest? item? k s
      some (b :: l, s)
    | _ => none

def list? {α : Type} (item? : S → Option (α × S)) (s : S) : Option (List α × S) :=
  (((lit? "[]".toList s).map ([], ·))).or (do
    let s ← lit? "[".toList s
    let (a, s) ← item? s
    let (l, s) ← listRest? item? s.length s
    some (a :: l, s))

/-- The items after the first, and the end. -/
def listRest {α : Type} (item : α → String) : List α → String
  | [] => "]"
  | x :: xs => "," ++ item x ++ listRest item xs

theorem foldl_listRest {α : Type} (item : α → String) (xs : List α) (out : String) :
    xs.foldl (fun out y => out ++ "," ++ item y) out ++ "]" = out ++ listRest item xs := by
  induction xs generalizing out with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, ih, listRest]; simp only [String.append_assoc]

theorem list_cons {α : Type} (item : α → String) (x : α) (xs : List α) : list item (x :: xs) = "[" ++ item x ++ listRest item xs := foldl_listRest item xs _

theorem listRest_head {α : Type} (item : α → String) (l : List α) (s : S) :
    ∃ c t, (listRest item l).toList ++ s = c :: t ∧ c.isDigit = false := by
  cases l with
  | nil => exact ⟨']', s, by simp [listRest], by decide⟩
  | cons b l => exact ⟨',', (item b).toList ++ (listRest item l).toList ++ s, by simp [listRest], by decide⟩

theorem undoes_rest {α : Type} {item? : S → Option (α × S)} {item : α → String} (h : Undoes item? item) (x : α) (l : List α) (s : S) :
    item? ((item x).toList ++ ((listRest item l).toList ++ s)) = some (x, (listRest item l).toList ++ s) := by
  obtain ⟨c, t, h1, hc⟩ := listRest_head item l s
  rw [h1, h x c t hc]

theorem listRest?_listRest {α : Type} {item? : S → Option (α × S)} {item : α → String} (h : Undoes item? item) (l : List α) (s : S) :
    ∀ k, l.length < k → listRest? item? k ((listRest item l).toList ++ s) = some (l, s) := by
  induction l with
  | nil => intro k hk; cases k with | zero => simp at hk | succ k => simp [listRest, listRest?]
  | cons b l ih =>
    intro k hk
    cases k with
    | zero => simp at hk
    | succ k =>
      have h1 := ih k (by simpa using hk)
      simp [listRest, listRest?, undoes_rest h, h1]

theorem listRest_length {α : Type} (item : α → String) (l : List α) : l.length < (listRest item l).toList.length := by
  induction l with
  | nil => simp [listRest]
  | cons b l ih => simp only [listRest, String.toList_append, List.length_cons, List.length_append]; simp; omega

/-- No item begins with the end of the list. -/
theorem list?_list {α : Type} {item? : S → Option (α × S)} {item : α → String} (h : Undoes item? item)
    (h1 : ∀ t, item? (']' :: t) = none) (l : List α) (s : S) : list? item? ((list item l).toList ++ s) = some (l, s) := by
  cases l with
  | nil => simp [list, list?, lit?]
  | cons a l =>
    have h4 : listRest? item? ((listRest item l).toList ++ s).length ((listRest item l).toList ++ s) = some (l, s) :=
      listRest?_listRest h l s _ (by have := listRest_length item l; simp only [List.length_append]; omega)
    have h5 := undoes_rest h a l s
    have h6 : lit? "[]".toList ((list item (a :: l)).toList ++ s) = none := by
      cases h2 : (item a).toList with
      | nil =>
        obtain ⟨c, t, h7, -⟩ := listRest_head item l s
        have h8 := h a ']' [] (by decide)
        rw [h2, List.nil_append, h1] at h8
        cases h8
      | cons c t =>
        rw [h2, List.cons_append] at h5
        by_cases h3 : ']' = c
        · rw [← h3, h1] at h5; cases h5
        · simp [list_cons, lit?, h2, h3]
    unfold list?
    rw [h6]
    simp only [List.length_append] at h4
    simp [list_cons, lit?, h5, h4]

theorem num?_end (t : S) : num? (']' :: t) = none := by simp [num?]

def nums? : S → Option (List Nat × S) := list? num?

@[simp] theorem nums?_nums (l : List Nat) (s : S) : nums? ((nats l).toList ++ s) = some (l, s) :=
  list?_list (fun _ _ _ hc => num?_num _ _ _ hc) num?_end l s

/-! ## Small words -/

def binder? (s : S) : Option (Binder × S) :=
  ((lit? "\"default\"".toList s).map (Binder.default, ·)).or (((lit? "\"implicit\"".toList s).map (Binder.implicit, ·)).or
    (((lit? "\"strictImplicit\"".toList s).map (Binder.strictImplicit, ·)).or ((lit? "\"instImplicit\"".toList s).map (Binder.instImplicit, ·))))

@[simp] theorem binder?_text (b : Binder) (s : S) : binder? (b.text.toList ++ s) = some (b, s) := by cases b <;> simp [Binder.text, binder?, lit?]

def hints? (s : S) : Option (Hints × S) :=
  ((lit? "\"abbrev\"".toList s).map (Hints.abbrev, ·)).or (((lit? "\"opaque\"".toList s).map (Hints.opaque, ·)).or
    (do let s ← lit? "{\"regular\":".toList s; let (n, s) ← num? s; let s ← lit? "}".toList s; some (Hints.regular n, s)))

@[simp] theorem hints?_text (h : Hints) (s : S) : hints? (h.text.toList ++ s) = some (h, s) := by cases h <;> simp [Hints.text, hints?, lit?]

def safety? (s : S) : Option (Safety × S) :=
  ((lit? "\"safe\"".toList s).map (Safety.safe, ·)).or (((lit? "\"unsafe\"".toList s).map (Safety.unsafe, ·)).or ((lit? "\"partial\"".toList s).map (Safety.partial, ·)))

@[simp] theorem safety?_text (h : Safety) (s : S) : safety? (h.text.toList ++ s) = some (h, s) := by cases h <;> simp [Safety.text, safety?, lit?]

def quotKind? (s : S) : Option (QuotKind × S) :=
  ((lit? "\"type\"".toList s).map (QuotKind.type, ·)).or (((lit? "\"ctor\"".toList s).map (QuotKind.ctor, ·)).or
    (((lit? "\"lift\"".toList s).map (QuotKind.lift, ·)).or ((lit? "\"ind\"".toList s).map (QuotKind.ind, ·))))

@[simp] theorem quotKind?_text (h : QuotKind) (s : S) : quotKind? (h.text.toList ++ s) = some (h, s) := by cases h <;> simp [QuotKind.text, quotKind?, lit?]

/-! ## Records -/

/-- The lines that begin with the number of the term. -/
def ie? (s : S) : Option (TermRec × S) :=
  (do let s ← lit? ",\"sort\":".toList s; let (u, s) ← num? s; let s ← lit? "}\n".toList s; some (TermRec.sort u, s)).or <|
  (do let s ← lit? ",\"lam\":{\"binderInfo\":".toList s; let (b, s) ← binder? s; let s ← lit? ",\"body\":".toList s; let (e, s) ← num? s; let s ← lit? ",\"name\":".toList s; let (n, s) ← num? s
      let s ← lit? ",\"type\":".toList s; let (t, s) ← num? s; let s ← lit? "}}\n".toList s; some (TermRec.lam n b t e, s)).or <|
  (do let s ← lit? ",\"letE\":{\"body\":".toList s; let (e, s) ← num? s; let s ← lit? ",\"name\":".toList s; let (n, s) ← num? s; let s ← lit? ",\"nondep\":".toList s; let (d, s) ← bool? s
      let s ← lit? ",\"type\":".toList s; let (t, s) ← num? s; let s ← lit? ",\"value\":".toList s; let (v, s) ← num? s; let s ← lit? "}}\n".toList s; some (TermRec.letE n d t v e, s)).or <|
  (do let s ← lit? ",\"proj\":{\"idx\":".toList s; let (k, s) ← num? s; let s ← lit? ",\"struct\":".toList s; let (e, s) ← num? s; let s ← lit? ",\"typeName\":".toList s; let (n, s) ← num? s
      let s ← lit? "}}\n".toList s; some (TermRec.proj n k e, s)).or <|
  (do let s ← lit? ",\"natVal\":\"".toList s; let (n, s) ← num? s; let s ← lit? "\"}\n".toList s; some (TermRec.natVal n, s)).or <|
  (do let s ← lit? ",\"strVal\":".toList s; let (x, s) ← str? s; let s ← lit? "}\n".toList s; some (TermRec.strVal x, s))

def term? (s : S) : Option (TermRec × S) :=
  (do let s ← lit? "{\"ie\":".toList s; let (_, s) ← num? s; ie? s).or <|
  (do let s ← lit? "{\"bvar\":".toList s; let (k, s) ← num? s; let s ← lit? ",\"ie\":".toList s; let (_, s) ← num? s; let s ← lit? "}\n".toList s; some (TermRec.bvar k, s)).or <|
  (do let s ← lit? "{\"const\":{\"name\":".toList s; let (n, s) ← num? s; let s ← lit? ",\"us\":".toList s; let (us, s) ← nums? s; let s ← lit? "},\"ie\":".toList s; let (_, s) ← num? s
      let s ← lit? "}\n".toList s; some (TermRec.const n us, s)).or <|
  (do let s ← lit? "{\"app\":{\"arg\":".toList s; let (a, s) ← num? s; let s ← lit? ",\"fn\":".toList s; let (f, s) ← num? s; let s ← lit? "},\"ie\":".toList s; let (_, s) ← num? s
      let s ← lit? "}\n".toList s; some (TermRec.app f a, s)).or <|
  (do let s ← lit? "{\"forallE\":{\"binderInfo\":".toList s; let (b, s) ← binder? s; let s ← lit? ",\"body\":".toList s; let (e, s) ← num? s; let s ← lit? ",\"name\":".toList s; let (n, s) ← num? s
      let s ← lit? ",\"type\":".toList s; let (t, s) ← num? s; let s ← lit? "},\"ie\":".toList s; let (_, s) ← num? s; let s ← lit? "}\n".toList s; some (TermRec.forallE n b t e, s))

def name? (s : S) : Option (NameRec × S) := do
  let s ← lit? "{\"in\":".toList s; let (_, s) ← num? s
  (do let s ← lit? ",\"str\":{\"pre\":".toList s; let (p, s) ← num? s; let s ← lit? ",\"str\":".toList s; let (x, s) ← str? s; let s ← lit? "}}\n".toList s; some (NameRec.str p x, s)).or <|
  (do let s ← lit? ",\"num\":{\"i\":".toList s; let (n, s) ← num? s; let s ← lit? ",\"pre\":".toList s; let (p, s) ← num? s; let s ← lit? "}}\n".toList s; some (NameRec.num p n, s))

def level? (s : S) : Option (LevelRec × S) := do
  let s ← lit? "{\"il\":".toList s; let (_, s) ← num? s
  (do let s ← lit? ",\"succ\":".toList s; let (u, s) ← num? s; let s ← lit? "}\n".toList s; some (LevelRec.succ u, s)).or <|
  (do let s ← lit? ",\"max\":[".toList s; let (a, s) ← num? s; let s ← lit? ",".toList s; let (b, s) ← num? s; let s ← lit? "]}\n".toList s; some (LevelRec.max a b, s)).or <|
  (do let s ← lit? ",\"imax\":[".toList s; let (a, s) ← num? s; let s ← lit? ",".toList s; let (b, s) ← num? s; let s ← lit? "]}\n".toList s; some (LevelRec.imax a b, s)).or <|
  (do let s ← lit? ",\"param\":".toList s; let (n, s) ← num? s; let s ← lit? "}\n".toList s; some (LevelRec.param n, s))

theorem name?_line (i : Nat) (n : NameRec) (s : S) : name? ((n.line i).toList ++ s) = some (n, s) := by
  cases n <;> simp [NameRec.line, name?, lit?]

theorem level?_line (i : Nat) (l : LevelRec) (s : S) : level? ((l.line i).toList ++ s) = some (l, s) := by
  cases l <;> simp [LevelRec.line, level?, lit?]

theorem term?_line (i : Nat) (t : TermRec) (s : S) : term? ((t.line i).toList ++ s) = some (t, s) := by
  cases t <;> simp [TermRec.line, term?, ie?, lit?]

/-! ### Declarations -/

/-- The part of a block's type up to its level parameters. (In two parts, because `simp` takes the square of the length.) -/
def type1? (s : S) : Option ((List Nat × List Nat × Bool × Bool × Bool × List Nat) × S) := do
  let s ← lit? "{\"all\":".toList s; let (al, s) ← nums? s; let s ← lit? ",\"ctors\":".toList s; let (cs, s) ← nums? s; let s ← lit? ",\"isRec\":".toList s; let (r, s) ← bool? s
  let s ← lit? ",\"isReflexive\":".toList s; let (x, s) ← bool? s; let s ← lit? ",\"isUnsafe\":".toList s; let (u, s) ← bool? s; let s ← lit? ",\"levelParams\":".toList s; let (ps, s) ← nums? s
  some ((al, cs, r, x, u, ps), s)

theorem type1?_ok (al cs : List Nat) (r x u : Bool) (ps : List Nat) (s : S) :
    type1? ("{\"all\":".toList ++ ((nats al).toList ++ (",\"ctors\":".toList ++ ((nats cs).toList ++ (",\"isRec\":".toList ++ ((bool r).toList ++
      (",\"isReflexive\":".toList ++ ((bool x).toList ++ (",\"isUnsafe\":".toList ++ ((bool u).toList ++ (",\"levelParams\":".toList ++ ((nats ps).toList ++ s)))))))))))) =
      some ((al, cs, r, x, u, ps), s) := by
  simp [type1?, lit?]

def type2? (s : S) : Option ((Nat × Nat × Nat × Nat × Nat) × S) := do
  let s ← lit? ",\"name\":".toList s; let (n, s) ← num? s; let s ← lit? ",\"numIndices\":".toList s; let (a, s) ← num? s; let s ← lit? ",\"numNested\":".toList s; let (b, s) ← num? s
  let s ← lit? ",\"numParams\":".toList s; let (c, s) ← num? s; let s ← lit? ",\"type\":".toList s; let (t, s) ← num? s; let s ← lit? "}".toList s
  some ((n, a, b, c, t), s)

theorem type2?_ok (n a b c t : Nat) (s : S) :
    type2? (",\"name\":".toList ++ ((nat n).toList ++ (",\"numIndices\":".toList ++ ((nat a).toList ++ (",\"numNested\":".toList ++ ((nat b).toList ++
      (",\"numParams\":".toList ++ ((nat c).toList ++ (",\"type\":".toList ++ ((nat t).toList ++ ("}".toList ++ s))))))))))) = some ((n, a, b, c, t), s) := by
  simp [type2?, lit?]

def type? (s : S) : Option (TypeRec × S) := do
  let ((al, cs, r, x, u, ps), s) ← type1? s
  let ((n, a, b, c, t), s) ← type2? s
  some (⟨⟨n, ps, t⟩, al, cs, r, x, u, a, b, c⟩, s)

theorem type?_text (t : TypeRec) (s : S) : type? (t.text.toList ++ s) = some (t, s) := by
  unfold TypeRec.text
  simp only [String.toList_append, List.append_assoc, -String.reduceToList]
  unfold type?
  rw [type1?_ok, Option.bind_eq_bind, Option.bind_some]
  simp only []
  rw [type2?_ok, Option.bind_eq_bind, Option.bind_some]

theorem type?_end (t : S) : type? (']' :: t) = none := by simp [type?, type1?, lit?]

def ctor? (s : S) : Option (CtorRec × S) := do
  let s ← lit? "{\"cidx\":".toList s; let (i, s) ← num? s; let s ← lit? ",\"induct\":".toList s; let (d, s) ← num? s; let s ← lit? ",\"isUnsafe\":".toList s; let (u, s) ← bool? s
  let s ← lit? ",\"levelParams\":".toList s; let (ps, s) ← nums? s; let s ← lit? ",\"name\":".toList s; let (n, s) ← num? s; let s ← lit? ",\"numFields\":".toList s; let (a, s) ← num? s
  let s ← lit? ",\"numParams\":".toList s; let (b, s) ← num? s; let s ← lit? ",\"type\":".toList s; let (t, s) ← num? s; let s ← lit? "}".toList s
  some (⟨⟨n, ps, t⟩, i, d, u, a, b⟩, s)

theorem ctor?_text (t : CtorRec) (s : S) : ctor? (t.text.toList ++ s) = some (t, s) := by
  simp [CtorRec.text, ctor?, lit?]

def rule? (s : S) : Option (RuleRec × S) := do
  let s ← lit? "{\"ctor\":".toList s; let (c, s) ← num? s; let s ← lit? ",\"nfields\":".toList s; let (n, s) ← num? s; let s ← lit? ",\"rhs\":".toList s; let (r, s) ← num? s
  let s ← lit? "}".toList s; some (⟨c, n, r⟩, s)

theorem rule?_text (t : RuleRec) (s : S) : rule? (t.text.toList ++ s) = some (t, s) := by
  simp [RuleRec.text, rule?, lit?]

def rules? : S → Option (List RuleRec × S) := list? rule?

@[simp] theorem rules?_list (l : List RuleRec) (s : S) : rules? ((list RuleRec.text l).toList ++ s) = some (l, s) :=
  list?_list (fun _ _ _ _ => rule?_text _ _) (fun t => by simp [rule?, lit?]) l s

def recr1? (s : S) : Option ((List Nat × Bool × Bool × List Nat) × S) := do
  let s ← lit? "{\"all\":".toList s; let (al, s) ← nums? s; let s ← lit? ",\"isUnsafe\":".toList s; let (u, s) ← bool? s; let s ← lit? ",\"k\":".toList s; let (k, s) ← bool? s
  let s ← lit? ",\"levelParams\":".toList s; let (ps, s) ← nums? s
  some ((al, u, k, ps), s)

theorem recr1?_ok (al : List Nat) (u k : Bool) (ps : List Nat) (s : S) :
    recr1? ("{\"all\":".toList ++ ((nats al).toList ++ (",\"isUnsafe\":".toList ++ ((bool u).toList ++ (",\"k\":".toList ++ ((bool k).toList ++
      (",\"levelParams\":".toList ++ ((nats ps).toList ++ s)))))))) = some ((al, u, k, ps), s) := by
  simp [recr1?, lit?]

def recr2? (s : S) : Option ((Nat × Nat × Nat × Nat × Nat × List RuleRec × Nat) × S) := do
  let s ← lit? ",\"name\":".toList s; let (n, s) ← num? s; let s ← lit? ",\"numIndices\":".toList s; let (a, s) ← num? s
  let s ← lit? ",\"numMinors\":".toList s; let (b, s) ← num? s; let s ← lit? ",\"numMotives\":".toList s; let (c, s) ← num? s; let s ← lit? ",\"numParams\":".toList s; let (d, s) ← num? s
  let s ← lit? ",\"rules\":".toList s; let (rs, s) ← rules? s; let s ← lit? ",\"type\":".toList s; let (t, s) ← num? s; let s ← lit? "}".toList s
  some ((n, a, b, c, d, rs, t), s)

theorem recr2?_ok (n a b c d : Nat) (rs : List RuleRec) (t : Nat) (s : S) :
    recr2? (",\"name\":".toList ++ ((nat n).toList ++ (",\"numIndices\":".toList ++ ((nat a).toList ++ (",\"numMinors\":".toList ++ ((nat b).toList ++
      (",\"numMotives\":".toList ++ ((nat c).toList ++ (",\"numParams\":".toList ++ ((nat d).toList ++ (",\"rules\":".toList ++ ((list RuleRec.text rs).toList ++
      (",\"type\":".toList ++ ((nat t).toList ++ ("}".toList ++ s))))))))))))))) = some ((n, a, b, c, d, rs, t), s) := by
  simp [recr2?, lit?]

def recr? (s : S) : Option (RecRec × S) := do
  let ((al, u, k, ps), s) ← recr1? s
  let ((n, a, b, c, d, rs, t), s) ← recr2? s
  some (⟨⟨n, ps, t⟩, al, u, k, a, b, c, d, rs⟩, s)

theorem recr?_text (t : RecRec) (s : S) : recr? (t.text.toList ++ s) = some (t, s) := by
  unfold RecRec.text
  simp only [String.toList_append, List.append_assoc, -String.reduceToList]
  unfold recr?
  rw [recr1?_ok, Option.bind_eq_bind, Option.bind_some]
  simp only []
  rw [recr2?_ok, Option.bind_eq_bind, Option.bind_some]

theorem recr?_end (t : S) : recr? (']' :: t) = none := by simp [recr?, recr1?, lit?]

@[simp] theorem types?_list (l : List TypeRec) (s : S) : list? type? ((list TypeRec.text l).toList ++ s) = some (l, s) :=
  list?_list (fun _ _ _ _ => type?_text _ _) type?_end l s
@[simp] theorem ctors?_list (l : List CtorRec) (s : S) : list? ctor? ((list CtorRec.text l).toList ++ s) = some (l, s) :=
  list?_list (fun _ _ _ _ => ctor?_text _ _) (fun t => by simp [ctor?, lit?]) l s
@[simp] theorem recs?_list (l : List RecRec) (s : S) : list? recr? ((list RecRec.text l).toList ++ s) = some (l, s) :=
  list?_list (fun _ _ _ _ => recr?_text _ _) recr?_end l s

def decl? (s : S) : Option (DeclRec × S) :=
  (do let s ← lit? "{\"axiom\":{\"isUnsafe\":".toList s; let (u, s) ← bool? s; let s ← lit? ",\"levelParams\":".toList s; let (ps, s) ← nums? s; let s ← lit? ",\"name\":".toList s
      let (n, s) ← num? s; let s ← lit? ",\"type\":".toList s; let (t, s) ← num? s; let s ← lit? "}}\n".toList s; some (DeclRec.axiomD ⟨n, ps, t⟩ u, s)).or <|
  (do let s ← lit? "{\"def\":{\"all\":".toList s; let (al, s) ← nums? s; let s ← lit? ",\"hints\":".toList s; let (h, s) ← hints? s; let s ← lit? ",\"levelParams\":".toList s
      let (ps, s) ← nums? s; let s ← lit? ",\"name\":".toList s; let (n, s) ← num? s; let s ← lit? ",\"safety\":".toList s; let (y, s) ← safety? s; let s ← lit? ",\"type\":".toList s
      let (t, s) ← num? s; let s ← lit? ",\"value\":".toList s; let (v, s) ← num? s; let s ← lit? "}}\n".toList s; some (DeclRec.defnD ⟨n, ps, t⟩ v h y al, s)).or <|
  (do let s ← lit? "{\"thm\":{\"all\":".toList s; let (al, s) ← nums? s; let s ← lit? ",\"levelParams\":".toList s; let (ps, s) ← nums? s; let s ← lit? ",\"name\":".toList s
      let (n, s) ← num? s; let s ← lit? ",\"type\":".toList s; let (t, s) ← num? s; let s ← lit? ",\"value\":".toList s; let (v, s) ← num? s; let s ← lit? "}}\n".toList s
      some (DeclRec.thmD ⟨n, ps, t⟩ v al, s)).or <|
  (do let s ← lit? "{\"opaque\":{\"all\":".toList s; let (al, s) ← nums? s; let s ← lit? ",\"isUnsafe\":".toList s; let (u, s) ← bool? s; let s ← lit? ",\"levelParams\":".toList s
      let (ps, s) ← nums? s; let s ← lit? ",\"name\":".toList s; let (n, s) ← num? s; let s ← lit? ",\"type\":".toList s; let (t, s) ← num? s; let s ← lit? ",\"value\":".toList s
      let (v, s) ← num? s; let s ← lit? "}}\n".toList s; some (DeclRec.opaqueD ⟨n, ps, t⟩ v u al, s)).or <|
  (do let s ← lit? "{\"quot\":{\"kind\":".toList s; let (k, s) ← quotKind? s; let s ← lit? ",\"levelParams\":".toList s; let (ps, s) ← nums? s; let s ← lit? ",\"name\":".toList s
      let (n, s) ← num? s; let s ← lit? ",\"type\":".toList s; let (t, s) ← num? s; let s ← lit? "}}\n".toList s; some (DeclRec.quotD ⟨n, ps, t⟩ k, s)).or <|
  (do let s ← lit? "{\"inductive\":{\"ctors\":".toList s; let (cs, s) ← list? ctor? s; let s ← lit? ",\"recs\":".toList s; let (rs, s) ← list? recr? s; let s ← lit? ",\"types\":".toList s
      let (ts, s) ← list? type? s; let s ← lit? "}}\n".toList s; some (DeclRec.indD ts cs rs, s))

theorem decl?_line (d : DeclRec) (s : S) : decl? (d.line.toList ++ s) = some (d, s) := by
  cases d <;> simp [DeclRec.line, decl?, lit?]

def record? (s : S) : Option (Record × S) :=
  ((name? s).map fun (x, s) => (Record.name x, s)).or <| ((level? s).map fun (x, s) => (Record.level x, s)).or <|
    ((term? s).map fun (x, s) => (Record.term x, s)).or <| (decl? s).map fun (x, s) => (Record.decl x, s)

theorem record?_line (k : Next) (r : Record) (s : S) : record? ((r.line k).toList ++ s) = some (r, s) := by
  cases r with
  | name n => rw [record?, Record.line, name?_line]; rfl
  | level l =>
    have : name? ((l.line k.level).toList ++ s) = none := by cases l <;> simp [LevelRec.line, name?, lit?]
    rw [record?, Record.line, level?_line, this]; rfl
  | term t =>
    have h1 : name? ((t.line k.term).toList ++ s) = none := by cases t <;> simp [TermRec.line, name?, lit?]
    have h2 : level? ((t.line k.term).toList ++ s) = none := by cases t <;> simp [TermRec.line, level?, lit?]
    rw [record?, Record.line, term?_line, h1, h2]; rfl
  | decl d =>
    have h1 : name? (d.line.toList ++ s) = none := by cases d <;> simp [DeclRec.line, name?, lit?]
    have h2 : level? (d.line.toList ++ s) = none := by cases d <;> simp [DeclRec.line, level?, lit?]
    have h3 : term? (d.line.toList ++ s) = none := by cases d <;> simp [DeclRec.line, term?, lit?]
    rw [record?, Record.line, decl?_line, h1, h2, h3]; rfl

theorem record?_nil : record? [] = none := by simp [record?, name?, level?, term?, decl?, lit?]

theorem record?_lines (k : Next) (r : Record) (rs : List Record) : record? (lines k (r :: rs)).toList = some (r, (lines (k.after r) rs).toList) := by
  rw [show lines k (r :: rs) = r.line k ++ lines (k.after r) rs from rfl, String.toList_append]
  exact record?_line k r _

theorem lines_injective : ∀ (rs rs' : List Record) (k k' : Next), (lines k rs).toList = (lines k' rs').toList → rs = rs'
  | [], [], _, _, _ => rfl
  | [], r :: rs, k, k', h => by
    have h1 := record?_lines k' r rs
    rw [← h] at h1
    simp [lines, record?_nil] at h1
  | r :: rs, [], k, k', h => by
    have h1 := record?_lines k r rs
    rw [h] at h1
    simp [lines, record?_nil] at h1
  | r :: rs, r' :: rs', k, k', h => by
    have h1 := record?_lines k r rs
    rw [h, record?_lines k' r' rs'] at h1
    simp only [Option.some.injEq, Prod.mk.injEq] at h1
    rw [h1.1, lines_injective rs rs' _ _ h1.2.symm]

def header? (s : S) : Option (Header × S) := do
  let s ← lit? "{\"meta\":{\"exporter\":{\"name\":".toList s; let (a, s) ← str? s; let s ← lit? ",\"version\":".toList s; let (b, s) ← str? s
  let s ← lit? "},\"format\":{\"version\":\"3.1.0\"},\"lean\":{\"githash\":".toList s; let (c, s) ← str? s; let s ← lit? ",\"version\":".toList s; let (d, s) ← str? s
  let s ← lit? "}}}\n".toList s
  some (⟨a, b, c, d⟩, s)

theorem header?_line (h : Header) (s : S) : header? (h.line.toList ++ s) = some (h, s) := by
  simp [Header.line, header?, lit?]

end OneReading

open OneReading in
/-- Two export files with one text are the same file. -/
theorem File.text_injective {f g : File} (h : f.text = g.text) : f = g := by
  have h1 := header?_line f.header (lines {} f.records).toList
  have h2 := header?_line g.header (lines {} g.records).toList
  have h3 := congrArg String.toList h
  simp only [File.text, String.toList_append] at h3
  rw [h3, h2] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  have h4 := lines_injective _ _ _ _ h1.2
  cases f; cases g
  simp_all

/-- **One reading**: two export files with the same bytes are the same file. -/
theorem File.bytes_injective {f g : File} (h : f.bytes = g.bytes) : f = g :=
  File.text_injective (String.toByteArray_inj.1 h)

end ProvedCore.ExportFile
