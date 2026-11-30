/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.1.0 (2026-11-29). Soundness of the level procedure of
`LevelDefs.lean`.
-/
import ProvedCore.LevelDefs

/-!
# The level procedure is sound

`le a b = true` implies `eval φ a ≤ eval φ b` for every valuation `φ`, and
`eq a b = true` implies `eval φ a = eval φ b`; so each `true` agrees with the
fragment's `LevelOracle`, and `eqList` with the fragment's `Level.eqList`.
Completeness is not proved and not needed: the fragment's rules use a level
verdict only as a premise `… = true`.

The proof, for a fixed `φ`: the branch `zs` where exactly the split
parameters with `φ p = 0` are zero is one of `subsets (splitParams a b)`.
In it, `φ` agrees with the normal form read at `shift φ sp` (a split
parameter `p` not in `zs` is `p' + 1` with `p'` at `φ p - 1`), and `NF.le`
implies `≤` between the values of two normal forms at any valuation.
-/

namespace ProvedCore.Level

open Fragment

/-! ## Values of normal forms -/

/-- The largest `φ p + k` over a list of terms, `0` for none. -/
def termsMax (φ : Name → Nat) : List (Name × Nat) → Nat
  | [] => 0
  | t :: ts => Max.max (φ t.1 + t.2) (termsMax φ ts)

/-- The value of a normal form under a valuation. -/
def NF.val (φ : Name → Nat) (x : NF) : Nat := Max.max x.const (termsMax φ x.terms)

theorem natMax_eq (a b : Nat) : Nat.max a b = Max.max a b := rfl

theorem termsMax_insertTerm (φ : Name → Nat) : ∀ (ts : List (Name × Nat)) (t : Name × Nat),
    termsMax φ (NF.insertTerm ts t) = Max.max (termsMax φ ts) (φ t.1 + t.2)
  | [], (p, k) => by simp [NF.insertTerm, termsMax] <;> omega
  | (q, j) :: rest, (p, k) => by
    by_cases hqp : q = p
    · subst hqp
      simp [NF.insertTerm, termsMax, natMax_eq] <;> omega
    · have hb : (q == p) = false := by simpa using hqp
      simp [NF.insertTerm, hb, termsMax, termsMax_insertTerm φ rest (p, k)] <;> omega

theorem termsMax_foldl (φ : Name → Nat) : ∀ (bs as : List (Name × Nat)),
    termsMax φ (bs.foldl NF.insertTerm as) = Max.max (termsMax φ as) (termsMax φ bs)
  | [], as => by
    show termsMax φ as = Max.max (termsMax φ as) 0
    omega
  | b :: bs, as => by
    simp only [List.foldl_cons, termsMax_foldl φ bs, termsMax_insertTerm, termsMax]
    omega

theorem val_zero (φ : Name → Nat) : NF.val φ NF.zero = 0 := by
  show Max.max 0 0 = 0
  omega

theorem val_max (φ : Name → Nat) (a b : NF) :
    NF.val φ (a.max b) = Max.max (NF.val φ a) (NF.val φ b) := by
  simp only [NF.val, NF.max, natMax_eq, termsMax_foldl]
  omega

theorem termsMax_succ (φ : Name → Nat) : ∀ (ts : List (Name × Nat)) (c : Nat),
    Max.max (c + 1) (termsMax φ (NF.succ ⟨c, ts⟩).terms) = Max.max c (termsMax φ ts) + 1
  | [], c => by
    show Max.max (c + 1) 0 = Max.max c 0 + 1
    omega
  | (p, k) :: ts, c => by
    have ih := termsMax_succ φ ts (Max.max c (φ p + k))
    simp only [NF.succ, List.map_cons, termsMax] at ih ⊢
    omega

theorem val_succ (φ : Name → Nat) (a : NF) : NF.val φ a.succ = NF.val φ a + 1 := by
  cases a with
  | mk c ts => exact termsMax_succ φ ts c

theorem foldl_atZero_le (φ : Name → Nat) : ∀ (ts : List (Name × Nat)) (c : Nat),
    ts.foldl (fun m t => Nat.max m t.2) c ≤ Max.max c (termsMax φ ts)
  | [], c => by
    show c ≤ Max.max c 0
    omega
  | t :: ts, c => by
    have ih := foldl_atZero_le φ ts (Nat.max c t.2)
    simp only [List.foldl_cons, termsMax, natMax_eq] at ih ⊢
    omega

theorem atZero_le_val (φ : Name → Nat) (x : NF) : x.atZero ≤ NF.val φ x :=
  foldl_atZero_le φ x.terms x.const

theorem mem_of_lookup (p : Name) (k : Nat) :
    ∀ ts : List (Name × Nat), ts.lookup p = some k → (p, k) ∈ ts
  | [], h => by simp [List.lookup] at h
  | (q, j) :: ts, h => by
    by_cases hpq : p = q
    · subst hpq
      simp [List.lookup] at h
      subst h
      simp
    · have hb : (p == q) = false := by simpa using hpq
      simp only [List.lookup, hb] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup p k ts h)

theorem le_termsMax_of_mem (φ : Name → Nat) (p : Name) (k : Nat) :
    ∀ ts : List (Name × Nat), (p, k) ∈ ts → φ p + k ≤ termsMax φ ts
  | [], h => by simp at h
  | (q, j) :: ts, h => by
    simp only [termsMax]
    rcases List.mem_cons.mp h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      omega
    · have := le_termsMax_of_mem φ p k ts h
      omega

theorem termsMax_le (φ : Name → Nat) (B : Nat) :
    ∀ ts : List (Name × Nat), (∀ t ∈ ts, φ t.1 + t.2 ≤ B) → termsMax φ ts ≤ B
  | [], _ => Nat.zero_le _
  | t :: ts, h => by
    have h1 := h t (by simp)
    have h2 := termsMax_le φ B ts (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))
    simp only [termsMax]
    omega

/-- `NF.le` implies `≤` between the values, at every valuation. -/
theorem val_le_of_le (φ : Name → Nat) {x y : NF} (h : x.le y = true) :
    NF.val φ x ≤ NF.val φ y := by
  simp only [NF.le, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hc, ht⟩ := h
  have hz := atZero_le_val φ y
  have hterms : termsMax φ x.terms ≤ NF.val φ y := by
    apply termsMax_le
    intro ⟨p, k⟩ hmem
    have hpk := ht (p, k) hmem
    show φ p + k ≤ Max.max y.const (termsMax φ y.terms)
    cases hl : y.terms.lookup p with
    | none => simp [hl] at hpk
    | some k' =>
      simp [hl] at hpk
      have := le_termsMax_of_mem φ p k' y.terms (mem_of_lookup p k' y.terms hl)
      omega
  show Max.max x.const (termsMax φ x.terms) ≤ NF.val φ y
  omega

/-! ## Which parameters a level has -/

/-- Every parameter of the level satisfies `S`. -/
def AllParams (S : Name → Prop) : Level → Prop
  | .zero => True
  | .succ l => AllParams S l
  | .max a b => AllParams S a ∧ AllParams S b
  | .imax a b => AllParams S a ∧ AllParams S b
  | .param n => S n

/-- Every parameter of the second argument of an `imax` in the level
satisfies `S`. -/
def ImaxParams (S : Name → Prop) : Level → Prop
  | .zero => True
  | .succ l => ImaxParams S l
  | .max a b => ImaxParams S a ∧ ImaxParams S b
  | .imax a b => ImaxParams S a ∧ AllParams S b
  | .param _ => True

theorem allParams_mono {S T : Name → Prop} (hST : ∀ n, S n → T n) :
    ∀ l : Level, AllParams S l → AllParams T l
  | .zero, _ => trivial
  | .succ l, h => by
    simp only [AllParams] at h ⊢
    exact allParams_mono hST l h
  | .max a b, h => by
    simp only [AllParams] at h ⊢
    exact ⟨allParams_mono hST a h.1, allParams_mono hST b h.2⟩
  | .imax a b, h => by
    simp only [AllParams] at h ⊢
    exact ⟨allParams_mono hST a h.1, allParams_mono hST b h.2⟩
  | .param n, h => hST n h

theorem imaxParams_mono {S T : Name → Prop} (hST : ∀ n, S n → T n) :
    ∀ l : Level, ImaxParams S l → ImaxParams T l
  | .zero, _ => trivial
  | .succ l, h => by
    simp only [ImaxParams] at h ⊢
    exact imaxParams_mono hST l h
  | .max a b, h => by
    simp only [ImaxParams] at h ⊢
    exact ⟨imaxParams_mono hST a h.1, imaxParams_mono hST b h.2⟩
  | .imax a b, h => by
    simp only [ImaxParams] at h ⊢
    exact ⟨imaxParams_mono hST a h.1, allParams_mono hST b h.2⟩
  | .param _, _ => trivial

theorem imaxParams_of_allParams {S : Name → Prop} :
    ∀ l : Level, AllParams S l → ImaxParams S l
  | .zero, _ => trivial
  | .succ l, h => by
    simp only [AllParams, ImaxParams] at h ⊢
    exact imaxParams_of_allParams l h
  | .max a b, h => by
    simp only [AllParams, ImaxParams] at h ⊢
    exact ⟨imaxParams_of_allParams a h.1, imaxParams_of_allParams b h.2⟩
  | .imax a b, h => by
    simp only [AllParams, ImaxParams] at h ⊢
    exact ⟨imaxParams_of_allParams a h.1, h.2⟩
  | .param _, _ => trivial

theorem mem_addName_of_mem {acc : List Name} {n x : Name} (h : x ∈ acc) : x ∈ addName acc n := by
  unfold addName
  split <;> simp [h]

theorem mem_addName_self (acc : List Name) (n : Name) : n ∈ addName acc n := by
  unfold addName
  split
  · rename_i h
    exact List.contains_iff_mem.mp h
  · simp

theorem mem_paramsInto_of_mem {x : Name} :
    ∀ (l : Level) (acc : List Name), x ∈ acc → x ∈ paramsInto acc l
  | .zero, _, h => by simp only [paramsInto]; exact h
  | .succ l, acc, h => by simp only [paramsInto]; exact mem_paramsInto_of_mem l acc h
  | .max a b, acc, h => by
    simp only [paramsInto]
    exact mem_paramsInto_of_mem b _ (mem_paramsInto_of_mem a acc h)
  | .imax a b, acc, h => by
    simp only [paramsInto]
    exact mem_paramsInto_of_mem b _ (mem_paramsInto_of_mem a acc h)
  | .param _, _, h => by simp only [paramsInto]; exact mem_addName_of_mem h

theorem allParams_paramsInto : ∀ (l : Level) (acc : List Name), AllParams (· ∈ paramsInto acc l) l
  | .zero, _ => trivial
  | .succ l, acc => by
    simp only [AllParams, paramsInto]
    exact allParams_paramsInto l acc
  | .max a b, acc => by
    simp only [AllParams, paramsInto]
    exact ⟨allParams_mono (fun _ h => mem_paramsInto_of_mem b _ h) a (allParams_paramsInto a acc),
      allParams_paramsInto b _⟩
  | .imax a b, acc => by
    simp only [AllParams, paramsInto]
    exact ⟨allParams_mono (fun _ h => mem_paramsInto_of_mem b _ h) a (allParams_paramsInto a acc),
      allParams_paramsInto b _⟩
  | .param n, acc => by
    simp only [AllParams, paramsInto]
    exact mem_addName_self acc n

theorem mem_imaxParamsInto_of_mem {x : Name} :
    ∀ (l : Level) (acc : List Name), x ∈ acc → x ∈ imaxParamsInto acc l
  | .zero, _, h => by simp only [imaxParamsInto]; exact h
  | .succ l, acc, h => by simp only [imaxParamsInto]; exact mem_imaxParamsInto_of_mem l acc h
  | .max a b, acc, h => by
    simp only [imaxParamsInto]
    exact mem_imaxParamsInto_of_mem b _ (mem_imaxParamsInto_of_mem a acc h)
  | .imax a b, acc, h => by
    simp only [imaxParamsInto]
    exact mem_paramsInto_of_mem b _ (mem_imaxParamsInto_of_mem a acc h)
  | .param _, _, h => by simp only [imaxParamsInto]; exact h

theorem imaxParams_imaxParamsInto :
    ∀ (l : Level) (acc : List Name), ImaxParams (· ∈ imaxParamsInto acc l) l
  | .zero, _ => trivial
  | .succ l, acc => by
    simp only [ImaxParams, imaxParamsInto]
    exact imaxParams_imaxParamsInto l acc
  | .max a b, acc => by
    simp only [ImaxParams, imaxParamsInto]
    exact ⟨imaxParams_mono (fun _ h => mem_imaxParamsInto_of_mem b _ h) a
        (imaxParams_imaxParamsInto a acc),
      imaxParams_imaxParamsInto b _⟩
  | .imax a b, acc => by
    simp only [ImaxParams, imaxParamsInto]
    exact ⟨imaxParams_mono (fun _ h => mem_paramsInto_of_mem b _ h) a
        (imaxParams_imaxParamsInto a acc),
      allParams_paramsInto b _⟩
  | .param _, _ => trivial

theorem imaxParams_split_left (a b : Level) : ImaxParams (· ∈ splitParams a b) a :=
  imaxParams_mono (fun _ h => mem_imaxParamsInto_of_mem b _ h) a (imaxParams_imaxParamsInto a [])

theorem imaxParams_split_right (a b : Level) : ImaxParams (· ∈ splitParams a b) b :=
  imaxParams_imaxParamsInto b _

/-! ## One branch: the level's value is its normal form's -/

/-- The valuation of a branch: a split parameter `p`, read as `p' + 1`,
gives `p'` the value `φ p - 1`. -/
def shift (φ : Name → Nat) (sp : List Name) (p : Name) : Nat := if p ∈ sp then φ p - 1 else φ p

theorem isZeroIn_iff (φ : Name → Nat) {sp zs : List Name}
    (hz : ∀ p ∈ sp, zs.contains p = true ↔ φ p = 0) :
    ∀ l : Level, AllParams (· ∈ sp) l → (isZeroIn zs l = true ↔ Level.eval φ l = 0)
  | .zero, _ => by simp [isZeroIn]
  | .succ _, _ => by simp [isZeroIn]
  | .max a b, h => by
    simp only [AllParams] at h
    simp only [isZeroIn, Bool.and_eq_true, Level.eval_max, isZeroIn_iff φ hz a h.1,
      isZeroIn_iff φ hz b h.2]
    constructor
    · intro hab
      omega
    · intro h0
      exact ⟨by omega, by omega⟩
  | .imax a b, h => by
    simp only [AllParams] at h
    simp only [isZeroIn, Level.eval_imax, isZeroIn_iff φ hz b h.2, Level.imaxNat_eq_zero_iff]
  | .param p, h => by
    simp only [AllParams] at h
    simp only [isZeroIn, Level.eval_param]
    exact hz p h

theorem eval_eq_val_nf (φ : Name → Nat) {sp zs : List Name}
    (hz : ∀ p ∈ sp, zs.contains p = true ↔ φ p = 0)
    (hzs : ∀ p, zs.contains p = true → p ∈ sp) :
    ∀ l : Level, ImaxParams (· ∈ sp) l → Level.eval φ l = NF.val (shift φ sp) (nf sp zs l)
  | .zero, _ => by simp only [nf, Level.eval_zero, val_zero]
  | .succ l, h => by
    simp only [ImaxParams] at h
    simp only [Level.eval_succ, nf, val_succ, eval_eq_val_nf φ hz hzs l h]
  | .max a b, h => by
    simp only [ImaxParams] at h
    simp only [Level.eval_max, nf, val_max, eval_eq_val_nf φ hz hzs a h.1,
      eval_eq_val_nf φ hz hzs b h.2]
  | .imax a b, h => by
    simp only [ImaxParams] at h
    have hb := imaxParams_of_allParams b h.2
    by_cases h0 : Level.eval φ b = 0
    · have hzb : isZeroIn zs b = true := (isZeroIn_iff φ hz b h.2).mpr h0
      rw [Level.eval_imax, (Level.imaxNat_eq_zero_iff _ _).mpr h0]
      simp [nf, hzb, val_zero]
    · have hzb : isZeroIn zs b = false := by
        cases hc : isZeroIn zs b with
        | false => rfl
        | true => exact absurd ((isZeroIn_iff φ hz b h.2).mp hc) h0
      rw [Level.eval_imax, Level.imaxNat_of_ne_zero h0]
      simp [nf, hzb, val_max, eval_eq_val_nf φ hz hzs a h.1, eval_eq_val_nf φ hz hzs b hb]
  | .param p, _ => by
    rw [Level.eval_param]
    simp only [nf]
    by_cases h1 : zs.contains p = true
    · have h0 := (hz p (hzs p h1)).mp h1
      rw [ite_eq_left h1, val_zero, h0]
    · by_cases h2 : p ∈ sp
      · have hne : φ p ≠ 0 := fun h0 => h1 ((hz p h2).mpr h0)
        have hc : sp.contains p = true := List.contains_iff_mem.mpr h2
        have hs : shift φ sp p = φ p - 1 := ite_eq_left h2
        rw [ite_eq_right h1, ite_eq_left hc]
        show φ p = Max.max 1 (Max.max (shift φ sp p + 1) 0)
        omega
      · have hc : ¬ sp.contains p = true := fun h => h2 (List.contains_iff_mem.mp h)
        have hs : shift φ sp p = φ p := ite_eq_right h2
        rw [ite_eq_right h1, ite_eq_right hc]
        show φ p = Max.max 0 (Max.max (shift φ sp p + 0) 0)
        omega

/-! ## The branch `φ` picks is one the procedure checks -/

theorem filter_mem_subsets (f : Name → Bool) : ∀ sp : List Name, sp.filter f ∈ subsets sp
  | [] => by simp [subsets]
  | x :: xs => by
    have ih := filter_mem_subsets f xs
    simp only [subsets, List.filter_cons]
    split <;> simp [ih]

theorem contains_filter_iff (φ : Name → Nat) (sp : List Name) :
    ∀ p ∈ sp, (sp.filter fun q => decide (φ q = 0)).contains p = true ↔ φ p = 0 := by
  intro p hp
  rw [List.contains_iff_mem, List.mem_filter]
  simp [hp]

theorem mem_of_contains_filter (φ : Name → Nat) (sp : List Name) :
    ∀ p, (sp.filter fun q => decide (φ q = 0)).contains p = true → p ∈ sp := by
  intro p h
  rw [List.contains_iff_mem, List.mem_filter] at h
  exact h.1

theorem le_sound_split (sp : List Name) (a b : Level)
    (ha : ImaxParams (· ∈ sp) a) (hb : ImaxParams (· ∈ sp) b)
    (h : ((subsets sp).all fun zs => (nf sp zs a).le (nf sp zs b)) = true) (φ : Name → Nat) :
    Level.eval φ a ≤ Level.eval φ b := by
  have hle := List.all_eq_true.mp h _ (filter_mem_subsets (fun q => decide (φ q = 0)) sp)
  rw [eval_eq_val_nf φ (contains_filter_iff φ sp) (mem_of_contains_filter φ sp) a ha,
    eval_eq_val_nf φ (contains_filter_iff φ sp) (mem_of_contains_filter φ sp) b hb]
  exact val_le_of_le _ hle

/-! ## The procedure's verdicts -/

theorem le_sound {a b : Level} (h : le a b = true) (φ : Name → Nat) :
    Level.eval φ a ≤ Level.eval φ b :=
  le_sound_split (splitParams a b) a b (imaxParams_split_left a b) (imaxParams_split_right a b) h φ

theorem eq_sound {a b : Level} (h : eq a b = true) (φ : Name → Nat) :
    Level.eval φ a = Level.eval φ b := by
  simp only [eq, Bool.and_eq_true] at h
  exact Nat.le_antisymm (le_sound h.1 φ) (le_sound h.2 φ)

theorem oracle_le [LevelOracle] {a b : Level} (h : le a b = true) : LevelOracle.le a b = true :=
  (LevelOracle.le_iff a b).mpr fun φ => le_sound h φ

theorem oracle_eq [LevelOracle] {a b : Level} (h : eq a b = true) : LevelOracle.eq a b = true :=
  (LevelOracle.eq_iff a b).mpr fun φ => eq_sound h φ

theorem eqList_oracle [LevelOracle] {as bs : List Level} (h : eqList as bs = true) :
    Fragment.Level.eqList as bs = true := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons b bs => simp [eqList] at h
  | cons a as ih =>
    cases bs with
    | nil => simp [eqList] at h
    | cons b bs =>
      simp only [eqList, Bool.and_eq_true] at h
      simp only [Fragment.Level.eqList, Bool.and_eq_true]
      exact ⟨oracle_eq h.1, ih h.2⟩

end ProvedCore.Level
