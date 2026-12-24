/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.12.0 (2026-12-23). New: what a file's records of names and levels say, worked out with proofs.
-/
import ProvedCore.ExportFile
import ProvedCore.Reader

/-!
# The names and levels of an export file

`readNames` gives every name's text, each with a proof that the file's records say it (`Tables.NameSays`), and a proof that no two names have one text; `readLevels` gives every level, with proofs.
They do what `Reader.nameTable` and the vendored `Read.levelTerms` do, with the same caps and the same words when the names are too long or two of them have one text.
-/

namespace ProvedCore.ExportFile

open Fragment (Level)

/-! ## Facts about the relations -/

theorem part_ne_empty (s : String) : part s ≠ "" := by
  unfold part
  intro e
  by_cases h : s = ""
  · subst h
    have := congrArg String.toList e
    simp at this
  · have quoted : "«" ++ s ++ "»" ≠ "" := fun e => by
      have := congrArg String.toList e
      simp at this
    split at e
    · simp at e
    · split at e
      · exact h e
      · exact quoted e

theorem nameText_eq_empty {n : Lean.Name} (h : nameText n = "") : n = .anonymous := by
  cases n with
  | anonymous => rfl
  | str p s =>
    cases p with
    | anonymous => exact absurd h (part_ne_empty s)
    | _ => have := congrArg String.toList h; simp [nameText] at this
  | num p n =>
    cases p with
    | anonymous =>
      have := congrArg String.toList h
      simp only [nameText, Nat.toList_repr] at this
      exact absurd this Nat.toDigits_ne_nil
    | _ => have := congrArg String.toList h; simp [nameText] at this

theorem Each.append {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (h : Each R as bs) {a : α} {b : β} (h' : R a b) : Each R (as ++ [a]) (bs ++ [b]) := by
  induction h with
  | nil => exact .cons h' .nil
  | cons h _ ih => exact .cons h ih

/-- `f` on every item, in order, with proofs. (A loop, so that a long list costs no stack.) -/
@[specialize] def mapEachGo {α β : Type} {m : Type → Type} [Monad m] {R : α → β → Prop} (f : (a : α) → m {b : β // R a b}) (all : List α) :
    (rest : List α) → {ys : Array β // ∃ done, done ++ rest = all ∧ Each R done ys.toList} → m {ys : List β // Each R all ys}
  | [], ys => pure ⟨ys.1.toList, by obtain ⟨ys, d, h, h'⟩ := ys; rw [List.append_nil] at h; exact h ▸ h'⟩
  | x :: xs, ys => do
    let y ← f x
    mapEachGo f all xs ⟨ys.1.push y.1, by
      obtain ⟨ys, d, h, h'⟩ := ys
      exact ⟨d ++ [x], by simpa using h, by simpa using h'.append y.2⟩⟩

@[inline] def mapEach {α β : Type} {m : Type → Type} [Monad m] {R : α → β → Prop} (f : (a : α) → m {b : β // R a b}) (all : List α) : m {ys : List β // Each R all ys} :=
  mapEachGo f all all ⟨#[], [], rfl, .nil⟩

variable {T : Tables}

theorem Tables.NameIs.unique {i : Nat} {a b : Lean.Name} (ha : T.NameIs i a) (hb : T.NameIs i b) : a = b := by
  induction ha generalizing b with
  | anonymous => cases hb; rfl
  | str h _ ih =>
    cases hb with
    | str h' hP => rw [h] at h'; cases h'; rw [ih hP]
    | num h' hP => rw [h] at h'; cases h'
  | num h _ ih =>
    cases hb with
    | str h' hP => rw [h] at h'; cases h'
    | num h' hP => rw [h] at h'; cases h'; rw [ih hP]

theorem Tables.NameIs.le {i : Nat} {a : Lean.Name} (ha : T.NameIs i a) : i ≤ T.names.size := by
  cases ha with
  | anonymous => exact Nat.zero_le _
  | str h _ => exact (Array.getElem?_eq_some_iff.1 h).1
  | num h _ => exact (Array.getElem?_eq_some_iff.1 h).1

/-! ## The names -/

def NameRec.pre : NameRec → Nat
  | .str p _ => p
  | .num p _ => p

/-- The record with the number of its shorter name replaced by that of the first name that is the same. -/
def NameRec.key (sames : Array Nat) : NameRec → NameRec
  | .str p s => .str (sames.getD p 0) s
  | .num p n => .num (sames.getD p 0) n

deriving instance Hashable for NameRec

/-- What the pass over the names has: every name's text; the number of the first name that is the same; the number of the first record with a key; what
a text belongs to; the bytes so far. -/
structure NameRows where
  texts : Array String
  sames : Array Nat
  met : Std.HashMap NameRec Nat
  seen : Std.HashMap String Nat
  total : Nat

/-- What holds after `k` records. -/
structure NameRows.Ok (T : Tables) (k : Nat) (r : NameRows) : Prop where
  size : r.texts.size = k + 1
  sizeS : r.sames.size = k + 1
  says : ∀ i s, r.texts[i]? = some s → T.NameSays i s
  same : ∀ i m, r.sames[i]? = some m → ∀ n, T.NameIs i n → T.NameIs m n
  met : ∀ key m, r.met[key]? = some m → ∃ e j, m = j + 1 ∧ j < k ∧ T.names[j]? = some e ∧ e.pre ≤ k ∧ e.key r.sames = key
  seen : ∀ i s : Nat, ∀ t, r.texts[i]? = some t → r.sames[i]? = some s → r.seen[t]? = some s

theorem NameRows.ok_start : NameRows.Ok T 0 ⟨#[""], #[0], {}, ({} : Std.HashMap String Nat).insert "" 0, 0⟩ where
  size := rfl
  sizeS := rfl
  says := by
    intro i s h
    obtain ⟨hi, h⟩ := Array.getElem?_eq_some_iff.1 h
    obtain rfl : i = 0 := by simpa using hi
    exact ⟨.anonymous, .anonymous, by simpa [nameText] using h⟩
  same := by
    intro i m h n hn
    obtain ⟨hi, h⟩ := Array.getElem?_eq_some_iff.1 h
    obtain rfl : i = 0 := by simpa using hi
    obtain rfl : 0 = m := by simpa using h
    exact hn
  met := by intro key m h; simp at h
  seen := by
    intro i s t h h'
    obtain ⟨hi, h⟩ := Array.getElem?_eq_some_iff.1 h
    obtain ⟨hi', h'⟩ := Array.getElem?_eq_some_iff.1 h'
    obtain rfl : i = 0 := by simpa using hi
    obtain rfl : "" = t := by simpa using h
    obtain rfl : 0 = s := by simpa using h'
    simp

theorem getElem?_push_some {α : Type} {a : Array α} {x y : α} {i : Nat} (h : (a.push x)[i]? = some y) : (i < a.size ∧ a[i]? = some y) ∨ (i = a.size ∧ x = y) := by
  rw [Array.getElem?_push] at h
  split at h
  · exact .inr ⟨‹_›, Option.some.inj h⟩
  · exact .inl ⟨(Array.getElem?_eq_some_iff.1 h).1, h⟩

theorem NameRec.key_push {sames : Array Nat} {e : NameRec} (h : e.pre < sames.size) (x : Nat) : e.key (sames.push x) = e.key sames := by
  cases e <;> simp only [NameRec.pre] at h <;> simp [NameRec.key, Array.getElem?_push, Nat.ne_of_lt h]

/-- The text of the name that `e` adds to a name of the text `pre`. -/
def NameRec.text (pre : String) : NameRec → String
  | .str _ s => if pre = "" then part s else pre ++ "." ++ part s
  | .num _ n => if pre = "" then n.repr else pre ++ "." ++ n.repr

theorem NameRec.text_says {k : Nat} {e : NameRec} {t : String} (he : T.names[k]? = some e) (h : T.NameSays e.pre t) : T.NameSays (k + 1) (e.text t) := by
  obtain ⟨P, hP, rfl⟩ := h
  cases e with
  | str p s =>
    refine ⟨.str P s, .str he hP, ?_⟩
    simp only [NameRec.text]
    split
    · rename_i h; rw [nameText_eq_empty h]; rfl
    · rename_i h; cases P with | anonymous => exact absurd rfl h | _ => rfl
  | num p n =>
    refine ⟨.num P n, .num he hP, ?_⟩
    simp only [NameRec.text]
    split
    · rename_i h; rw [nameText_eq_empty h]; rfl
    · rename_i h; cases P with | anonymous => exact absurd rfl h | _ => rfl

/-- Two records with one key are the same name. -/
theorem NameRows.Ok.same_of_key {k : Nat} {r : NameRows} (h : r.Ok T k) {e e' : NameRec} {j : Nat} (he : T.names[k]? = some e) (he' : T.names[j]? = some e')
    (hp : e.pre ≤ k) (hp' : e'.pre ≤ k) (hk : e'.key r.sames = e.key r.sames) {n : Lean.Name} (hn : T.NameIs (k + 1) n) : T.NameIs (j + 1) n := by
  have key : ∀ p p' : Nat, p ≤ k → p' ≤ k → r.sames.getD p' 0 = r.sames.getD p 0 → ∀ P, T.NameIs p P → T.NameIs p' P := by
    intro p p' hp hp' hs P hP
    have h1 : r.sames[p]? = some (r.sames.getD p 0) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [h.sizeS]; omega)]; rfl
    have h2 : r.sames[p']? = some (r.sames.getD p' 0) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [h.sizeS]; omega)]; rfl
    obtain ⟨P', hP', -⟩ := h.says p' _ (Array.getElem?_eq_getElem (by rw [h.size]; omega))
    have h3 := h.same _ _ h1 _ hP
    have h4 := h.same _ _ h2 _ hP'
    rw [hs] at h4
    rwa [h4.unique h3] at hP'
  cases e with
  | str p s =>
    cases e' with
    | num p' n' => simp [NameRec.key] at hk
    | str p' s' =>
      simp only [NameRec.key, NameRec.str.injEq] at hk
      obtain ⟨hk, rfl⟩ := hk
      cases hn with
      | num h' _ => rw [he] at h'; cases h'
      | str h' hP => rw [he] at h'; cases h'; exact .str he' (key _ _ hp hp' hk _ hP)
  | num p s =>
    cases e' with
    | str p' n' => simp [NameRec.key] at hk
    | num p' s' =>
      simp only [NameRec.key, NameRec.num.injEq] at hk
      obtain ⟨hk, rfl⟩ := hk
      cases hn with
      | str h' _ => rw [he] at h'; cases h'
      | num h' hP => rw [he] at h'; cases h'; exact .num he' (key _ _ hp hp' hk _ hP)

/-- One record more, with the number `m` of the first name that is the same, and the new tables. -/
theorem NameRows.Ok.push {k : Nat} {texts : Array String} {sames : Array Nat} {met : Std.HashMap NameRec Nat} {seen : Std.HashMap String Nat} {total : Nat}
    (h : NameRows.Ok T k ⟨texts, sames, met, seen, total⟩) {e : NameRec} (he : T.names[k]? = some e) {t : String} (ht : texts[e.pre]? = some t)
    {m : Nat} {met' : Std.HashMap NameRec Nat}
    (hm : (met[e.key sames]? = some m ∧ met' = met) ∨ (m = k + 1 ∧ met' = met.insert (e.key sames) (k + 1)))
    {seen' : Std.HashMap String Nat} (hs : (seen[e.text t]? = some m ∧ seen' = seen) ∨ (seen[e.text t]? = none ∧ seen' = seen.insert (e.text t) m)) (total' : Nat) :
    NameRows.Ok T (k + 1) ⟨texts.push (e.text t), sames.push m, met', seen', total'⟩ := by
  have hz := h.size
  have hzS := h.sizeS
  simp only at hz hzS
  have hp : e.pre ≤ k := by have := (Array.getElem?_eq_some_iff.1 ht).1; omega
  have hkey : ∀ key m, met[key]? = some m → ∃ e' j, m = j + 1 ∧ j < k ∧ T.names[j]? = some e' ∧ e'.pre ≤ k ∧ e'.key sames = key := h.met
  refine ⟨by simp [hz], by simp [hzS], ?_, ?_, ?_, ?_⟩
  · intro i s hi
    rcases getElem?_push_some hi with ⟨-, hi⟩ | ⟨rfl, rfl⟩
    · exact h.says i s hi
    · rw [hz]; exact NameRec.text_says he (h.says _ _ ht)
  · intro i m' hi n hn
    rcases getElem?_push_some hi with ⟨-, hi⟩ | ⟨rfl, rfl⟩
    · exact h.same i m' hi n hn
    · rw [hzS] at hn
      rcases hm with ⟨hm, -⟩ | ⟨rfl, -⟩
      · obtain ⟨e', j, rfl, -, he', hp', hk⟩ := hkey _ _ hm
        exact h.same_of_key he he' hp hp' hk hn
      · exact hn
  · intro key m' hk
    have old : ∀ key m, met[key]? = some m → ∃ e' j, m = j + 1 ∧ j < k + 1 ∧ T.names[j]? = some e' ∧ e'.pre ≤ k + 1 ∧ e'.key (sames.push m') = key := by
      intro key m hk
      obtain ⟨e', j, h1, h2, h3, h4, h5⟩ := hkey _ _ hk
      exact ⟨e', j, h1, by omega, h3, by omega, by rw [NameRec.key_push (by omega), h5]⟩
    have old' : ∀ key m x, met[key]? = some m → ∃ e' j, m = j + 1 ∧ j < k + 1 ∧ T.names[j]? = some e' ∧ e'.pre ≤ k + 1 ∧ e'.key (sames.push x) = key := by
      intro key m x hk
      obtain ⟨e', j, h1, h2, h3, h4, h5⟩ := hkey _ _ hk
      exact ⟨e', j, h1, by omega, h3, by omega, by rw [NameRec.key_push (by omega), h5]⟩
    rcases hm with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
    · exact old' _ _ _ hk
    · simp only [Std.HashMap.getElem?_insert] at hk
      split at hk
      · rename_i hkk
        obtain rfl := Option.some.inj hk
        exact ⟨e, k, rfl, by omega, he, by omega, by rw [NameRec.key_push (by omega)]; exact eq_of_beq hkk⟩
      · exact old' _ _ _ hk
  · intro i s t' hi hi'
    rcases getElem?_push_some hi with ⟨hl, hi⟩ | ⟨rfl, rfl⟩
    · rcases getElem?_push_some hi' with ⟨-, hi'⟩ | ⟨rfl, -⟩
      · have h1 := h.seen i s t' hi hi'
        simp only at h1
        rcases hs with ⟨-, rfl⟩ | ⟨h2, rfl⟩
        · exact h1
        · simp only [Std.HashMap.getElem?_insert]
          split
          · rename_i h3; rw [eq_of_beq h3, h1] at h2; cases h2
          · exact h1
      · omega
    · rcases getElem?_push_some hi' with ⟨hl, -⟩ | ⟨-, rfl⟩
      · omega
      · rcases hs with ⟨h2, rfl⟩ | ⟨-, rfl⟩
        · exact h2
        · simp

/-- Every name's text, with proofs, and that no two have one. -/
structure NamesRead (T : Tables) where
  texts : Array String
  says : ∀ i s, texts[i]? = some s → T.NameSays i s
  apart : ∀ i j a b, T.NameIs i a → T.NameIs j b → nameText a = nameText b → a = b

theorem NameRows.Ok.apart {r : NameRows} (h : r.Ok T T.names.size) {i j : Nat} {a b : Lean.Name} (ha : T.NameIs i a) (hb : T.NameIs j b) (he : nameText a = nameText b) : a = b := by
  have row : ∀ {i : Nat} {a : Lean.Name}, T.NameIs i a → r.texts[i]? = some (nameText a) ∧ ∃ m, r.sames[i]? = some m := by
    intro i a ha
    have hi := ha.le
    have h0 : i < r.texts.size := by rw [h.size]; omega
    have h1 : r.texts[i]? = some r.texts[i] := Array.getElem?_eq_getElem h0
    obtain ⟨a', ha', h2⟩ := h.says _ _ h1
    rw [h1, ← h2, ha'.unique ha]
    exact ⟨rfl, _, Array.getElem?_eq_getElem (by rw [h.sizeS]; omega)⟩
  obtain ⟨h1, m, h2⟩ := row ha
  obtain ⟨h3, m', h4⟩ := row hb
  have h5 := h.seen _ _ _ h1 h2
  have h6 := h.seen _ _ _ h3 h4
  rw [← he, h5] at h6
  obtain rfl := Option.some.inj h6
  exact (h.same _ _ h2 _ ha).unique (h.same _ _ h4 _ hb)

/-- The pass over the names, from record `k` on. `size`: the bytes of the file. -/
def readNamesGo (T : Tables) (size : Nat) (k : Nat) (r : {r : NameRows // r.Ok T k}) : Except String (NamesRead T) :=
  if h : k < T.names.size then
    match r with
    | ⟨⟨texts, sames, met, seen, total⟩, hr⟩ =>
      let e := T.names[k]
      have he : T.names[k]? = some e := Array.getElem?_eq_getElem h
      match ht : texts[e.pre]? with
      | none => .error s!"ERROR: malformed input: name {k + 1} is longer than a name that is not there"
      | some pre =>
        let text := e.text pre
        let total := total + text.utf8ByteSize
        if total > Reader.namesMax size then .error s!"DECLINED: the file's names have more than {Reader.namesMax size} bytes together"
        else
          let key := e.key sames
          let clash := s!"DECLINED: two different names both render as {text}"
          match hm : met[key]? with
          | some m =>
            match hs : seen[text]? with
            | some j =>
              if hj : j = m then readNamesGo T size (k + 1) ⟨⟨texts.push text, sames.push m, met, seen, total⟩, hr.push he ht (.inl ⟨hm, rfl⟩) (.inl ⟨by rw [← hj]; exact hs, rfl⟩) _⟩
              else .error clash
            | none => readNamesGo T size (k + 1) ⟨⟨texts.push text, sames.push m, met, seen.insert text m, total⟩, hr.push he ht (.inl ⟨hm, rfl⟩) (.inr ⟨hs, rfl⟩) _⟩
          | none =>
            match hs : seen[text]? with
            | some j =>
              if hj : j = k + 1 then
                readNamesGo T size (k + 1) ⟨⟨texts.push text, sames.push (k + 1), met.insert key (k + 1), seen, total⟩, hr.push he ht (.inr ⟨rfl, rfl⟩) (.inl ⟨by rw [← hj]; exact hs, rfl⟩) _⟩
              else .error clash
            | none =>
              readNamesGo T size (k + 1) ⟨⟨texts.push text, sames.push (k + 1), met.insert key (k + 1), seen.insert text (k + 1), total⟩, hr.push he ht (.inr ⟨rfl, rfl⟩) (.inr ⟨hs, rfl⟩) _⟩
  else if hk : k = T.names.size then
    .ok ⟨r.1.texts, r.2.says, by
      obtain ⟨r, hr⟩ := r
      subst hk
      exact fun _ _ _ _ ha hb => hr.apart ha hb⟩
  else .error "names"
termination_by T.names.size - k

/-- **The names of a file**: `Reader.nameTable`, with proofs. -/
def readNames (T : Tables) (size : Nat) : Except String (NamesRead T) :=
  readNamesGo T size 0 ⟨_, NameRows.ok_start⟩

/-- Name number `i`. -/
def NamesRead.get (N : NamesRead T) (i : Nat) : Except String {s : String // T.NameSays i s} :=
  match h : N.texts[i]? with
  | some s => .ok ⟨s, N.says i s h⟩
  | none => .error s!"name index {i} is not bound"

/-- The names with the numbers `is`. -/
def NamesRead.getAll (N : NamesRead T) (is : List Nat) : Except String {ss : List String // Each T.NameSays is ss} := mapEach N.get is

/-! ## The levels -/

/-- Every level, with proofs. -/
abbrev LevelsRead (T : Tables) := {a : Array Level // ∀ i u, a[i]? = some u → T.LevelSays i u}

def LevelsRead.get (L : LevelsRead T) (i : Nat) : Except String {u : Level // T.LevelSays i u} :=
  match h : L.1[i]? with
  | some u => .ok ⟨u, L.2 i u h⟩
  | none => .error s!"level index {i} is not bound"

def LevelsRead.getAll (L : LevelsRead T) (is : List Nat) : Except String {us : List Level // Each T.LevelSays is us} := mapEach L.get is

/-- The level that record `k` makes of those before it. -/
def readLevel (N : NamesRead T) (L : LevelsRead T) (k : Nat) (e : LevelRec) (he : T.levels[k]? = some e) : Except String {u : Level // T.LevelSays (k + 1) u} :=
  match e, he with
  | .succ a, he => match L.get a with
    | .ok u => .ok ⟨.succ u.1, .succ he u.2⟩
    | .error m => .error m
  | .max a b, he => match L.get a, L.get b with
    | .ok u, .ok v => .ok ⟨.max u.1 v.1, .max he u.2 v.2⟩
    | .error m, _ => .error m
    | _, .error m => .error m
  | .imax a b, he => match L.get a, L.get b with
    | .ok u, .ok v => .ok ⟨.imax u.1 v.1, .imax he u.2 v.2⟩
    | .error m, _ => .error m
    | _, .error m => .error m
  | .param n, he => match N.get n with
    | .ok s => .ok ⟨.param s.1, .param he s.2⟩
    | .error m => .error m

def readLevelsGo (N : NamesRead T) (k : Nat) (L : {a : Array Level // a.size = k + 1 ∧ ∀ i u, a[i]? = some u → T.LevelSays i u}) : Except String (LevelsRead T) :=
  if h : k < T.levels.size then
    match readLevel N ⟨L.1, L.2.2⟩ k T.levels[k] (Array.getElem?_eq_getElem h) with
    | .ok u => readLevelsGo N (k + 1) ⟨L.1.push u.1, by simp [L.2.1], fun i v hi => by
        rcases getElem?_push_some hi with ⟨-, hi⟩ | ⟨rfl, rfl⟩
        · exact L.2.2 i v hi
        · rw [L.2.1]; exact u.2⟩
    | .error m => .error m
  else .ok ⟨L.1, L.2.2⟩
termination_by T.levels.size - k

/-- **The levels of a file.** -/
def readLevels (N : NamesRead T) : Except String (LevelsRead T) :=
  readLevelsGo N 0 ⟨#[.zero], rfl, fun i u h => by
    obtain ⟨hi, h⟩ := Array.getElem?_eq_some_iff.1 h
    obtain rfl : i = 0 := by simpa using hi
    obtain rfl : Level.zero = u := by simpa using h
    exact .zero⟩

end ProvedCore.ExportFile
