/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.8.2 (2026-12-23): what a file's declarations use, the larger stored parts remembered, for the search of the level values and for the check of what it finds
(`EveryFile.lean`).
-/
import BoundedFragment.Census
import ProvedCore.LevelShare
import ProvedCore.Tm

/-!
# The uses of a declaration, in tables

`BoundedFragment.levelCensus` (`Census.lean`), which the theorems speak of, evaluates every sort and every constant of a
declaration's terms at each choice of level values, walking terms and levels as trees. Lean's kernel can run it; on a term
stored once for each part it repeats it does not end. Here is the same question for the compiled program:

* **once for each declaration** (`collect`) its terms are walked, and what they use is written down: a table of the
  different levels in it, part by part (`Tab`: a part refers to its own parts by number), and a list of the different sorts and
  of the different constants with their levels (`Uses`). Written as a tree walk; run (`collectM`) with a memory, by address, of larger parts that it has met, which is proved to
  give the same tables;
* **once for each choice of level values** the table is worked out from the first number to the last (`vals`), and each use is
  looked at once (`Use.ok`).

So a choice of values costs the size of the declaration's tables, which depends on the terms alone, not on how they are stored: the search (`search`) charges
it to its budget, and the check of the list it found works each table out again for each bound. `below_eq` says that the check answers as the census
and the check of coverage at the values 0 do.
-/

namespace ProvedCore.LevelSearch

open Fragment
open BoundedFragment (checkExpr entryScoped entryClosed entriesFor censusTrie trieMem nodupB nameHash)

/-! ## Levels, part by part -/

/-- One part of a level; its own parts by number. -/
inductive Node where
  | zero
  | succ (a : Nat)
  | max (a b : Nat)
  | imax (a b : Nat)
  | param (p : Name)
  deriving DecidableEq, Hashable

/-- The parts, and the number of each. -/
structure Tab where
  nodes : Array Node := #[]
  num : Std.HashMap Node Nat := {}

/-- The number of a part, put into the table if it is new. -/
def Tab.add (t : Tab) (n : Node) : Nat × Tab :=
  match t.num[n]? with
  | some i => (i, t)
  | none => (t.nodes.size, ⟨t.nodes.push n, t.num.insert n t.nodes.size⟩)

/-- The number of a level, its parts put into the table. As a tree; `numM` is the same with a memory. -/
def numL : Level → Tab → Nat × Tab
  | .zero, t => t.add .zero
  | .succ a, t => (numL a t).2.add (.succ (numL a t).1)
  | .max a b, t => (numL b (numL a t).2).2.add (.max (numL a t).1 (numL b (numL a t).2).1)
  | .imax a b, t => (numL b (numL a t).2).2.add (.imax (numL a t).1 (numL b (numL a t).2).1)
  | .param p, t => t.add (.param p)

/-- The parts of a node are numbered below `k`. -/
def Node.below (k : Nat) : Node → Prop
  | .zero => True
  | .succ a => a < k
  | .max a b => a < k ∧ b < k
  | .imax a b => a < k ∧ b < k
  | .param _ => True

theorem Node.below_mono {k m : Nat} (h : k ≤ m) : ∀ {n : Node}, n.below k → n.below m
  | .zero, _ => trivial
  | .succ _, h' => Nat.lt_of_lt_of_le h' h
  | .max _ _, h' => ⟨Nat.lt_of_lt_of_le h'.1 h, Nat.lt_of_lt_of_le h'.2 h⟩
  | .imax _ _, h' => ⟨Nat.lt_of_lt_of_le h'.1 h, Nat.lt_of_lt_of_le h'.2 h⟩
  | .param _, _ => trivial

/-- The two halves of a table agree, and a part's parts come before it. -/
structure Tab.WF (t : Tab) : Prop where
  get : ∀ (n : Node) (i : Nat), t.num[n]? = some i → t.nodes[i]? = some n
  num : ∀ (i : Nat) (n : Node), t.nodes[i]? = some n → t.num[n]? = some i
  below : ∀ (i : Nat) (n : Node), t.nodes[i]? = some n → n.below i

/-- What `t` holds, `t'` holds at the same numbers. -/
structure Tab.Le (t t' : Tab) : Prop where
  num : ∀ (n : Node) (i : Nat), t.num[n]? = some i → t'.num[n]? = some i
  nodes : ∀ (i : Nat) (n : Node), t.nodes[i]? = some n → t'.nodes[i]? = some n

theorem Tab.Le.refl (t : Tab) : t.Le t := ⟨fun _ _ h => h, fun _ _ h => h⟩
theorem Tab.Le.trans {a b c : Tab} (h : a.Le b) (h' : b.Le c) : a.Le c :=
  ⟨fun n i x => h'.num n i (h.num n i x), fun i n x => h'.nodes i n (h.nodes i n x)⟩

theorem Tab.wf_empty : Tab.WF {} := ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h, fun _ _ h => by simp at h⟩

theorem Tab.lt_of_get {t : Tab} {i : Nat} {n : Node} (h : t.nodes[i]? = some n) : i < t.nodes.size :=
  (Array.getElem?_eq_some_iff.mp h).1

theorem Tab.Le.size {t t' : Tab} (h : t.Le t') {i : Nat} (hi : i < t.nodes.size) : i < t'.nodes.size :=
  Tab.lt_of_get (h.nodes i _ (Array.getElem?_eq_getElem hi))

theorem Tab.add_of {t : Tab} {n : Node} {i : Nat} (h : t.num[n]? = some i) : t.add n = (i, t) := by
  unfold Tab.add; rw [h]

theorem Tab.add_num (t : Tab) (n : Node) : (t.add n).2.num[n]? = some (t.add n).1 := by
  unfold Tab.add
  cases h : t.num[n]? with
  | some i => exact h
  | none => simp

theorem Tab.add_le (t : Tab) (n : Node) : t.Le (t.add n).2 := by
  unfold Tab.add
  cases h : t.num[n]? with
  | some i => exact .refl t
  | none =>
    refine ⟨fun m i hm => ?_, fun i m hm => ?_⟩
    · by_cases e : n = m
      · subst e; rw [h] at hm; cases hm
      · simp only [Std.HashMap.getElem?_insert, beq_iff_eq, e, ite_false]; exact hm
    · have hi := Tab.lt_of_get hm
      show (t.nodes.push n)[i]? = some m
      rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt hi)]; exact hm

theorem Tab.add_wf {t : Tab} (w : t.WF) {n : Node} (hn : n.below t.nodes.size) : (t.add n).2.WF := by
  unfold Tab.add
  cases h : t.num[n]? with
  | some i => exact w
  | none =>
    refine ⟨fun m i hm => ?_, fun i m hm => ?_, fun i m hm => ?_⟩
    · show (t.nodes.push n)[i]? = some m
      by_cases e : n = m
      · subst e
        simp at hm; subst hm; simp
      · simp only [Std.HashMap.getElem?_insert, beq_iff_eq, e, ite_false] at hm
        have h2 := w.get m i hm
        rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt (Tab.lt_of_get h2))]; exact h2
    · have hm : (t.nodes.push n)[i]? = some m := hm
      show (t.num.insert n t.nodes.size)[m]? = some i
      rw [Array.getElem?_push] at hm
      split at hm
      · rename_i e; cases hm; simp [e]
      · have h2 := w.num i m hm
        have e : n ≠ m := fun e => by subst e; rw [h] at h2; cases h2
        simp only [Std.HashMap.getElem?_insert, beq_iff_eq, e, ite_false]; exact h2
    · have hm : (t.nodes.push n)[i]? = some m := hm
      rw [Array.getElem?_push] at hm
      split at hm
      · rename_i e; cases hm; rw [e]; exact hn
      · exact w.below i m hm

/-- The level `l` has the number `i`. -/
def At (t : Tab) : Level → Nat → Prop
  | .zero, i => t.num[Node.zero]? = some i
  | .succ a, i => ∃ j, At t a j ∧ t.num[Node.succ j]? = some i
  | .max a b, i => ∃ j k, At t a j ∧ At t b k ∧ t.num[Node.max j k]? = some i
  | .imax a b, i => ∃ j k, At t a j ∧ At t b k ∧ t.num[Node.imax j k]? = some i
  | .param p, i => t.num[Node.param p]? = some i

theorem At.mono {t t' : Tab} (h : t.Le t') : ∀ {l : Level} {i : Nat}, At t l i → At t' l i
  | .zero, _, x => h.num _ _ x
  | .succ _, _, ⟨j, x, y⟩ => ⟨j, x.mono h, h.num _ _ y⟩
  | .max _ _, _, ⟨j, k, x, x', y⟩ => ⟨j, k, x.mono h, x'.mono h, h.num _ _ y⟩
  | .imax _ _, _, ⟨j, k, x, x', y⟩ => ⟨j, k, x.mono h, x'.mono h, h.num _ _ y⟩
  | .param _, _, x => h.num _ _ x

/-- A level that has a number adds nothing. -/
theorem At.numL {t : Tab} : ∀ {l : Level} {i : Nat}, At t l i → numL l t = (i, t)
  | .zero, _, x => Tab.add_of x
  | .succ _, _, ⟨j, x, y⟩ => by rw [LevelSearch.numL, x.numL]; exact Tab.add_of y
  | .max _ _, _, ⟨j, k, x, x', y⟩ => by rw [LevelSearch.numL, x.numL, x'.numL]; exact Tab.add_of y
  | .imax _ _, _, ⟨j, k, x, x', y⟩ => by rw [LevelSearch.numL, x.numL, x'.numL]; exact Tab.add_of y
  | .param _, _, x => Tab.add_of x

theorem numL_le : ∀ (l : Level) (t : Tab), t.Le (numL l t).2
  | .zero, t => t.add_le _
  | .succ a, t => (numL_le a t).trans (Tab.add_le _ _)
  | .max a b, t => ((numL_le a t).trans (numL_le b _)).trans (Tab.add_le _ _)
  | .imax a b, t => ((numL_le a t).trans (numL_le b _)).trans (Tab.add_le _ _)
  | .param _, t => t.add_le _

theorem numL_at : ∀ (l : Level) (t : Tab), At (numL l t).2 l (numL l t).1
  | .zero, t => t.add_num _
  | .succ a, t => ⟨_, (numL_at a t).mono (Tab.add_le _ _), Tab.add_num _ _⟩
  | .max a b, t => ⟨_, _, (numL_at a t).mono ((numL_le b _).trans (Tab.add_le _ _)), (numL_at b _).mono (Tab.add_le _ _), Tab.add_num _ _⟩
  | .imax a b, t => ⟨_, _, (numL_at a t).mono ((numL_le b _).trans (Tab.add_le _ _)), (numL_at b _).mono (Tab.add_le _ _), Tab.add_num _ _⟩
  | .param _, t => t.add_num _

theorem At.lt {t : Tab} (w : t.WF) {l : Level} {i : Nat} (h : At t l i) : i < t.nodes.size := by
  cases l with
  | zero => exact Tab.lt_of_get (w.get _ _ h)
  | succ a => obtain ⟨_, _, y⟩ := h; exact Tab.lt_of_get (w.get _ _ y)
  | max a b => obtain ⟨_, _, _, _, y⟩ := h; exact Tab.lt_of_get (w.get _ _ y)
  | imax a b => obtain ⟨_, _, _, _, y⟩ := h; exact Tab.lt_of_get (w.get _ _ y)
  | param p => exact Tab.lt_of_get (w.get _ _ h)

theorem numL_wf : ∀ (l : Level) {t : Tab}, t.WF → (numL l t).2.WF
  | .zero, _, w => Tab.add_wf w trivial
  | .succ a, t, w => Tab.add_wf (numL_wf a w) ((numL_at a t).lt (numL_wf a w))
  | .max a b, t, w =>
    have wa := numL_wf a w
    have wb := numL_wf b wa
    Tab.add_wf wb ⟨((numL_at a t).mono (numL_le b _)).lt wb, (numL_at b _).lt wb⟩
  | .imax a b, t, w =>
    have wa := numL_wf a w
    have wb := numL_wf b wa
    Tab.add_wf wb ⟨((numL_at a t).mono (numL_le b _)).lt wb, (numL_at b _).lt wb⟩
  | .param _, _, w => Tab.add_wf w trivial

/-! ### The same with a memory -/

/-- The parts of levels met, by address, each with its number in `t`. -/
structure LMemT (t : Tab) where
  m : Std.HashMap USize (Level × Nat)
  h : ∀ (u : USize) (p : Level × Nat), m[u]? = some p → At t p.1 p.2

def LMemT.grow {t t' : Tab} (h : t.Le t') (m : Squash (LMemT t)) : Squash (LMemT t') :=
  m.lift fun m => Squash.mk ⟨m.m, fun u p x => (m.h u p x).mono h⟩

structure NumRes (l : Level) (t : Tab) where
  r : Nat × Tab
  h : r = numL l t
  m : Squash (LMemT r.2)

instance (l : Level) (t : Tab) : Subsingleton (NumRes l t) :=
  ⟨fun ⟨r, h, m⟩ ⟨r', h', m'⟩ => by
    subst h; subst h'
    rw [Subsingleton.elim m m']⟩

@[inline] def numMemo (l : Level) (t : Tab) (m : Squash (LMemT t)) (k : Squash (LMemT t) → NumRes l t) : NumRes l t :=
  if Level.room l 8 > 0 then k m else
  withPtrAddr l (fun u => m.lift (fun m =>
    match hu : m.m[u]? with
    | some (l', i) =>
      if h : withPtrEq l' l (fun _ => decide (l' = l)) (fun h => by simp [h]) = true then
        ⟨(i, t), by
          have h1 : l' = l := of_decide_eq_true (by simpa [withPtrEq] using h)
          have h2 := m.h u _ hu
          rw [h1] at h2
          exact h2.numL.symm, Squash.mk m⟩
      else k (Squash.mk m)
    | none =>
      let r := k (Squash.mk m)
      ⟨r.r, r.h, r.m.lift fun m' => Squash.mk ⟨m'.m.insert u (l, r.r.1), fun v p x => by
        rw [Std.HashMap.getElem?_insert] at x
        split at x
        · cases x; rw [r.h]; exact numL_at l t
        · exact m'.h v p x⟩⟩))
    (fun _ _ => Subsingleton.elim _ _)

def numM : (l : Level) → (t : Tab) → Squash (LMemT t) → NumRes l t
  | .zero, t, m => ⟨t.add .zero, rfl, LMemT.grow (t.add_le _) m⟩
  | .param p, t, m => ⟨t.add (.param p), rfl, LMemT.grow (t.add_le _) m⟩
  | .succ a, t, m => numMemo (.succ a) t m fun m =>
    let r := numM a t m
    ⟨r.r.2.add (.succ r.r.1), by rw [r.h]; rfl, LMemT.grow (Tab.add_le _ _) r.m⟩
  | .max a b, t, m => numMemo (.max a b) t m fun m =>
    let r := numM a t m
    let q := numM b r.r.2 r.m
    ⟨q.r.2.add (.max r.r.1 q.r.1), by rw [q.h, r.h]; rfl, LMemT.grow (Tab.add_le _ _) q.m⟩
  | .imax a b, t, m => numMemo (.imax a b) t m fun m =>
    let r := numM a t m
    let q := numM b r.r.2 r.m
    ⟨q.r.2.add (.imax r.r.1 q.r.1), by rw [q.h, r.h]; rfl, LMemT.grow (Tab.add_le _ _) q.m⟩

/-! ## What terms use -/

/-- A sort, or a constant at levels; the levels by number. -/
inductive Use where
  | sort (i : Nat)
  | const (c : Name) (is : List Nat)
  deriving DecidableEq, Hashable

def Use.nums : Use → List Nat
  | .sort i => [i]
  | .const _ is => is

/-- The different uses, in a list and in a set, and the table of their levels. -/
structure Uses where
  tab : Tab := {}
  uses : Array Use := #[]
  seen : Std.HashSet Use := {}

def Uses.put (s : Uses) (x : Use) : Uses :=
  if s.seen.contains x then s else { s with uses := s.uses.push x, seen := s.seen.insert x }

def numLs : List Level → Tab → List Nat × Tab
  | [], t => ([], t)
  | l :: ls, t => ((numL l t).1 :: (numLs ls (numL l t).2).1, (numLs ls (numL l t).2).2)

/-- A term's uses added. As a tree; `collectM` is the same with a memory. -/
def collect : Expr → Uses → Uses
  | .bvar _, s => s
  | .sort u, s => Uses.put { s with tab := (numL u s.tab).2 } (.sort (numL u s.tab).1)
  | .const c ls, s => Uses.put { s with tab := (numLs ls s.tab).2 } (.const c (numLs ls s.tab).1)
  | .app f a, s => collect a (collect f s)
  | .lam A b, s => collect b (collect A s)
  | .pi A B, s => collect B (collect A s)
  | .letE T v b, s => collect b (collect v (collect T s))

/-- The levels `ls` have the numbers `is`. -/
def AtAll (t : Tab) : List Level → List Nat → Prop
  | [], [] => True
  | l :: ls, i :: is => At t l i ∧ AtAll t ls is
  | _, _ => False

theorem AtAll.mono {t t' : Tab} (h : t.Le t') : ∀ {ls : List Level} {is : List Nat}, AtAll t ls is → AtAll t' ls is
  | [], [], _ => trivial
  | _ :: _, _ :: _, x => ⟨x.1.mono h, x.2.mono h⟩

theorem AtAll.numLs {t : Tab} : ∀ {ls : List Level} {is : List Nat}, AtAll t ls is → numLs ls t = (is, t)
  | [], [], _ => rfl
  | _ :: _, _ :: _, x => by simp only [LevelSearch.numLs, x.1.numL, x.2.numLs]

theorem numLs_le : ∀ (ls : List Level) (t : Tab), t.Le (numLs ls t).2
  | [], t => .refl t
  | l :: ls, t => (numL_le l t).trans (numLs_le ls _)

theorem numLs_at : ∀ (ls : List Level) (t : Tab), AtAll (numLs ls t).2 ls (numLs ls t).1
  | [], _ => trivial
  | l :: ls, t => ⟨(numL_at l t).mono (numLs_le ls _), numLs_at ls _⟩

theorem numLs_wf : ∀ (ls : List Level) {t : Tab}, t.WF → (numLs ls t).2.WF
  | [], _, w => w
  | l :: ls, _, w => numLs_wf ls (numL_wf l w)

theorem AtAll.lt {t : Tab} (w : t.WF) : ∀ {ls : List Level} {is : List Nat}, AtAll t ls is → ∀ i ∈ is, i < t.nodes.size
  | [], [], _, _, h => by simp at h
  | _ :: _, _ :: _, x, i, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact x.1.lt w
    · exact x.2.lt w i h

structure Uses.WF (s : Uses) : Prop where
  tab : s.tab.WF
  seen : ∀ x, s.seen.contains x = true ↔ x ∈ s.uses
  nums : ∀ x ∈ s.uses, ∀ i ∈ x.nums, i < s.tab.nodes.size

structure Uses.Le (s s' : Uses) : Prop where
  tab : s.tab.Le s'.tab
  seen : ∀ x, s.seen.contains x = true → s'.seen.contains x = true

theorem Uses.Le.refl (s : Uses) : s.Le s := ⟨.refl _, fun _ h => h⟩
theorem Uses.Le.trans {a b c : Uses} (h : a.Le b) (h' : b.Le c) : a.Le c := ⟨h.tab.trans h'.tab, fun x y => h'.seen x (h.seen x y)⟩

theorem Uses.wf_empty : Uses.WF {} := ⟨Tab.wf_empty, fun x => by simp, fun x h => by simp at h⟩

@[simp] theorem Uses.put_tab (s : Uses) (x : Use) : (s.put x).tab = s.tab := by unfold Uses.put; split <;> rfl

theorem Uses.put_le (s : Uses) (x : Use) : s.Le (s.put x) := by
  refine ⟨by rw [Uses.put_tab]; exact .refl _, fun y h => ?_⟩
  unfold Uses.put
  split
  · exact h
  · show (s.seen.insert x).contains y = true
    rw [Std.HashSet.contains_insert, h, Bool.or_true]

theorem Uses.put_has (s : Uses) (x : Use) : (s.put x).seen.contains x = true := by
  unfold Uses.put
  split
  · assumption
  · simp

theorem Uses.put_of {s : Uses} {x : Use} (h : s.seen.contains x = true) : s.put x = s := by
  unfold Uses.put; rw [ite_eq_left h]

theorem Uses.mem_put {s : Uses} (w : ∀ x, s.seen.contains x = true ↔ x ∈ s.uses) (x y : Use) :
    y ∈ (s.put x).uses ↔ y = x ∨ y ∈ s.uses := by
  unfold Uses.put
  split
  · rename_i h
    exact ⟨.inr, fun h' => h'.elim (fun e => e ▸ (w x).mp h) id⟩
  · show y ∈ s.uses.push x ↔ _
    rw [Array.mem_push, or_comm]

theorem Uses.put_wf {s : Uses} (w : s.WF) {x : Use} (hx : ∀ i ∈ x.nums, i < s.tab.nodes.size) : (s.put x).WF := by
  refine ⟨by rw [Uses.put_tab]; exact w.tab, fun y => ?_, fun y hy i hi => ?_⟩
  · rw [Uses.mem_put w.seen]
    unfold Uses.put
    split
    · rename_i h
      rw [w.seen y]
      exact ⟨.inr, fun h' => h'.elim (fun e => e ▸ (w.seen x).mp h) id⟩
    · show (s.seen.insert x).contains y = true ↔ _
      rw [Std.HashSet.contains_insert, Bool.or_eq_true, w.seen y, beq_iff_eq, eq_comm]
  · rw [Uses.put_tab]
    rcases (Uses.mem_put w.seen x y).mp hy with rfl | hy
    · exact hx i hi
    · exact w.nums y hy i hi

/-- Every use of `e` is there. -/
def Has (s : Uses) : Expr → Prop
  | .bvar _ => True
  | .sort u => ∃ i, At s.tab u i ∧ s.seen.contains (.sort i) = true
  | .const c ls => ∃ is, AtAll s.tab ls is ∧ s.seen.contains (.const c is) = true
  | .app f a => Has s f ∧ Has s a
  | .lam A b => Has s A ∧ Has s b
  | .pi A B => Has s A ∧ Has s B
  | .letE T v b => (Has s T ∧ Has s v) ∧ Has s b

theorem Has.mono {s s' : Uses} (h : s.Le s') : ∀ {e : Expr}, Has s e → Has s' e
  | .bvar _, _ => trivial
  | .sort _, ⟨i, x, y⟩ => ⟨i, x.mono h.tab, h.seen _ y⟩
  | .const _ _, ⟨is, x, y⟩ => ⟨is, x.mono h.tab, h.seen _ y⟩
  | .app _ _, x => ⟨Has.mono h x.1, Has.mono h x.2⟩
  | .lam _ _, x => ⟨Has.mono h x.1, Has.mono h x.2⟩
  | .pi _ _, x => ⟨Has.mono h x.1, Has.mono h x.2⟩
  | .letE _ _ _, x => ⟨⟨Has.mono h x.1.1, Has.mono h x.1.2⟩, Has.mono h x.2⟩

/-- A term whose uses are there adds nothing. -/
theorem Has.collect {s : Uses} : ∀ {e : Expr}, Has s e → collect e s = s
  | .bvar _, _ => rfl
  | .sort _, ⟨i, x, y⟩ => by rw [LevelSearch.collect, x.numL]; exact Uses.put_of y
  | .const _ _, ⟨is, x, y⟩ => by rw [LevelSearch.collect, x.numLs]; exact Uses.put_of y
  | .app _ _, x => by rw [LevelSearch.collect, x.1.collect, x.2.collect]
  | .lam _ _, x => by rw [LevelSearch.collect, x.1.collect, x.2.collect]
  | .pi _ _, x => by rw [LevelSearch.collect, x.1.collect, x.2.collect]
  | .letE _ _ _, x => by rw [LevelSearch.collect, x.1.1.collect, x.1.2.collect, x.2.collect]

theorem collect_le : ∀ (e : Expr) (s : Uses), s.Le (collect e s)
  | .bvar _, s => .refl s
  | .sort u, s => Uses.Le.trans (b := { s with tab := (numL u s.tab).2 }) ⟨numL_le u _, fun _ h => h⟩ (Uses.put_le _ _)
  | .const _ ls, s => Uses.Le.trans (b := { s with tab := (numLs ls s.tab).2 }) ⟨numLs_le ls _, fun _ h => h⟩ (Uses.put_le _ _)
  | .app f a, s => (collect_le f s).trans (collect_le a _)
  | .lam A b, s => (collect_le A s).trans (collect_le b _)
  | .pi A B, s => (collect_le A s).trans (collect_le B _)
  | .letE T v b, s => ((collect_le T s).trans (collect_le v _)).trans (collect_le b _)

theorem collect_has : ∀ (e : Expr) (s : Uses), Has (collect e s) e
  | .bvar _, _ => trivial
  | .sort u, s => ⟨_, by rw [LevelSearch.collect, Uses.put_tab]; exact numL_at u _, Uses.put_has _ _⟩
  | .const _ ls, s => ⟨_, by rw [LevelSearch.collect, Uses.put_tab]; exact numLs_at ls _, Uses.put_has _ _⟩
  | .app f a, s => ⟨(collect_has f s).mono (collect_le a _), collect_has a _⟩
  | .lam A b, s => ⟨(collect_has A s).mono (collect_le b _), collect_has b _⟩
  | .pi A B, s => ⟨(collect_has A s).mono (collect_le B _), collect_has B _⟩
  | .letE T v b, s => ⟨⟨(collect_has T s).mono ((collect_le v _).trans (collect_le b _)), (collect_has v _).mono (collect_le b _)⟩,
      collect_has b _⟩

theorem collect_wf : ∀ (e : Expr) {s : Uses}, s.WF → (collect e s).WF
  | .bvar _, _, w => w
  | .sort u, s, w => by
    have wt := numL_wf u w.tab
    refine Uses.put_wf (s := { s with tab := (numL u s.tab).2 }) ⟨wt, w.seen, fun x hx i hi => ?_⟩ fun i hi => ?_
    · exact (numL_le u s.tab).size (w.nums x hx i hi)
    · simp only [Use.nums, List.mem_singleton] at hi
      subst hi
      exact (numL_at u _).lt wt
  | .const _ ls, s, w => by
    have wt := numLs_wf ls w.tab
    refine Uses.put_wf (s := { s with tab := (numLs ls s.tab).2 }) ⟨wt, w.seen, fun x hx i hi => ?_⟩ fun i hi => ?_
    · exact (numLs_le ls s.tab).size (w.nums x hx i hi)
    · exact (numLs_at ls _).lt wt i hi
  | .app f a, _, w => collect_wf a (collect_wf f w)
  | .lam A b, _, w => collect_wf b (collect_wf A w)
  | .pi A B, _, w => collect_wf B (collect_wf A w)
  | .letE T v b, _, w => collect_wf b (collect_wf v (collect_wf T w))

/-! ### The same with a memory -/

/-- The parts met, of terms and of levels, by address: their uses are in `s`. -/
structure EMem (s : Uses) where
  m : Std.HashMap USize Expr
  h : ∀ (u : USize) (e : Expr), m[u]? = some e → Has s e
  levels : Squash (LMemT s.tab)

def EMem.grow {s s' : Uses} (h : s.Le s') (m : Squash (EMem s)) : Squash (EMem s') :=
  m.lift fun m => Squash.mk ⟨m.m, fun u e x => (m.h u e x).mono h, LMemT.grow h.tab m.levels⟩

structure CollectRes (e : Expr) (s : Uses) where
  r : Uses
  h : r = collect e s
  m : Squash (EMem r)

instance (e : Expr) (s : Uses) : Subsingleton (CollectRes e s) :=
  ⟨fun ⟨r, h, m⟩ ⟨r', h', m'⟩ => by
    subst h; subst h'
    rw [Subsingleton.elim m m']⟩

@[inline] def collectMemo (e : Expr) (s : Uses) (m : Squash (EMem s)) (k : Squash (EMem s) → CollectRes e s) : CollectRes e s :=
  if exprRoom e 8 > 0 then k m else
  withPtrAddr e (fun u => m.lift (fun m =>
    match hu : m.m[u]? with
    | some e' =>
      if h : withPtrEq e' e (fun _ => decide (e' = e)) (fun h => by simp [h]) = true then
        ⟨s, by
          have h1 : e' = e := of_decide_eq_true (by simpa [withPtrEq] using h)
          have h2 := m.h u _ hu
          rw [h1] at h2
          exact h2.collect.symm, Squash.mk m⟩
      else k (Squash.mk m)
    | none =>
      let r := k (Squash.mk m)
      ⟨r.r, r.h, r.m.lift fun m' => Squash.mk ⟨m'.m.insert u e, fun v p x => by
        rw [Std.HashMap.getElem?_insert] at x
        split at x
        · cases x; rw [r.h]; exact collect_has e s
        · exact m'.h v p x, m'.levels⟩⟩))
    (fun _ _ => Subsingleton.elim _ _)

structure NumsRes (ls : List Level) (t : Tab) where
  r : List Nat × Tab
  h : r = numLs ls t
  m : Squash (LMemT r.2)

def numsM : (ls : List Level) → (t : Tab) → Squash (LMemT t) → NumsRes ls t
  | [], t, m => ⟨([], t), rfl, m⟩
  | l :: ls, t, m =>
    let r := numM l t m
    let q := numsM ls r.r.2 r.m
    ⟨(r.r.1 :: q.r.1, q.r.2), by rw [q.h, r.h]; rfl, q.m⟩

/-- A node with levels: their numbers, and the memory with them. -/
def leafM (e : Expr) (s : Uses) (m : Squash (EMem s)) (t : Tab) (h : s.tab.Le t)
    (r : Uses) (hr : r = collect e s) (hl : Uses.Le { s with tab := t } r) (lm : Squash (LMemT t)) : CollectRes e s :=
  ⟨r, hr, m.lift fun m => Squash.mk ⟨m.m, fun u e x => ((m.h u e x).mono (s' := { s with tab := t }) ⟨h, fun _ y => y⟩).mono hl,
    LMemT.grow hl.tab lm⟩⟩

def levelsOf {s : Uses} (m : Squash (EMem s)) : Squash (LMemT s.tab) := m.lift EMem.levels

/-- `collect`, with a memory of larger stored parts that it hands on; the others can be visited again. -/
def collectM : (e : Expr) → (s : Uses) → Squash (EMem s) → CollectRes e s
  | .bvar _, s, m => ⟨s, rfl, m⟩
  | .sort u, s, m =>
    let r := numM u s.tab (levelsOf m)
    leafM (.sort u) s m r.r.2 (by rw [r.h]; exact numL_le u _) (Uses.put { s with tab := r.r.2 } (.sort r.r.1))
      (by rw [r.h]; rfl) (Uses.put_le _ _) r.m
  | .const c ls, s, m => collectMemo (.const c ls) s m fun m =>
    let r := numsM ls s.tab (levelsOf m)
    leafM (.const c ls) s m r.r.2 (by rw [r.h]; exact numLs_le ls _) (Uses.put { s with tab := r.r.2 } (.const c r.r.1))
      (by rw [r.h]; rfl) (Uses.put_le _ _) r.m
  | .app f a, s, m => collectMemo (.app f a) s m fun m =>
    let r := collectM f s m
    let q := collectM a r.r r.m
    ⟨q.r, by rw [q.h, r.h]; rfl, q.m⟩
  | .lam A b, s, m => collectMemo (.lam A b) s m fun m =>
    let r := collectM A s m
    let q := collectM b r.r r.m
    ⟨q.r, by rw [q.h, r.h]; rfl, q.m⟩
  | .pi A B, s, m => collectMemo (.pi A B) s m fun m =>
    let r := collectM A s m
    let q := collectM B r.r r.m
    ⟨q.r, by rw [q.h, r.h]; rfl, q.m⟩
  | .letE T v b, s, m => collectMemo (.letE T v b) s m fun m =>
    let r := collectM T s m
    let q := collectM v r.r r.m
    let p := collectM b q.r q.m
    ⟨p.r, by rw [p.h, q.h, r.h]; rfl, p.m⟩

/-- The uses of several terms, one after another. -/
def collectAll (es : List Expr) (s : Uses) : Uses := es.foldl (fun s e => collect e s) s

def collectAllM : (es : List Expr) → (s : Uses) → Squash (EMem s) → {r : Uses // r = collectAll es s}
  | [], s, _ => ⟨s, rfl⟩
  | e :: es, s, m =>
    let r := collectM e s m
    let q := collectAllM es r.r r.m
    ⟨q.1, by rw [q.2, r.h]; rfl⟩

/-- The uses of a declaration's terms. -/
def usesOf (es : List Expr) : {r : Uses // r = collectAll es {}} :=
  collectAllM es {} (Squash.mk ⟨{}, fun _ _ h => by simp at h, Squash.mk ⟨{}, fun _ _ h => by simp at h⟩⟩)

/-! ## The uses at one choice of level values -/

/-- A part's value, from those before it. -/
def Node.val (φ : Name → Nat) (a : Array Nat) : Node → Nat
  | .zero => 0
  | .succ i => a.getD i 0 + 1
  | .max i j => Max.max (a.getD i 0) (a.getD j 0)
  | .imax i j => Level.imaxNat (a.getD i 0) (a.getD j 0)
  | .param p => φ p

def valsGo (φ : Name → Nat) : List Node → Array Nat → Array Nat
  | [], a => a
  | n :: ns, a => valsGo φ ns (a.push (n.val φ a))

/-- The value of every part, by number. -/
def vals (φ : Name → Nat) (t : Tab) : Array Nat := valsGo φ t.nodes.toList (Array.emptyWithCapacity t.nodes.size)

theorem Node.val_congr {φ : Name → Nat} {a b : Array Nat} {k : Nat} (h : ∀ i, i < k → a.getD i 0 = b.getD i 0) :
    ∀ {n : Node}, n.below k → n.val φ a = n.val φ b
  | .zero, _ => rfl
  | .succ _, x => by simp only [Node.val, h _ x]
  | .max _ _, x => by simp only [Node.val, h _ x.1, h _ x.2]
  | .imax _ _, x => by simp only [Node.val, h _ x.1, h _ x.2]
  | .param _, _ => rfl

theorem getD_push_lt {a : Array Nat} {x i : Nat} (h : i < a.size) : (a.push x).getD i 0 = a.getD i 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push, Nat.ne_of_lt h, ite_false]

theorem getD_push_eq {a : Array Nat} {x : Nat} : (a.push x).getD a.size 0 = x := by
  simp [Array.getD_eq_getD_getElem?]

theorem valsGo_lt (φ : Name → Nat) : ∀ (ns : List Node) (a : Array Nat) (i : Nat), i < a.size →
    (valsGo φ ns a).getD i 0 = a.getD i 0
  | [], _, _, _ => rfl
  | n :: ns, a, i, h => by
    rw [valsGo, valsGo_lt φ ns _ i (by rw [Array.size_push]; omega), getD_push_lt h]

theorem valsGo_get (φ : Name → Nat) : ∀ (ns : List Node) (a : Array Nat) (i : Nat) (n : Node), ns[i]? = some n →
    n.below (a.size + i) → (valsGo φ ns a).getD (a.size + i) 0 = n.val φ (valsGo φ ns a)
  | [], _, _, _, h, _ => by simp at h
  | m :: ns, a, 0, n, h, hb => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rw [Nat.add_zero] at hb ⊢
    rw [valsGo, valsGo_lt φ ns _ _ (by rw [Array.size_push]; omega), getD_push_eq]
    exact Node.val_congr (fun i hi => by rw [valsGo_lt φ ns _ i (by rw [Array.size_push]; omega), getD_push_lt hi]) hb
  | m :: ns, a, i + 1, n, h, hb => by
    have h1 := valsGo_get φ ns (a.push (m.val φ a)) i n (by simpa using h) (by rw [Array.size_push]; rwa [show a.size + 1 + i = a.size + (i + 1) by omega])
    rw [Array.size_push, show a.size + 1 + i = a.size + (i + 1) by omega] at h1
    exact h1

theorem vals_get {φ : Name → Nat} {t : Tab} (w : t.WF) {i : Nat} {n : Node} (h : t.nodes[i]? = some n) :
    (vals φ t).getD i 0 = n.val φ (vals φ t) := by
  have h1 := valsGo_get φ t.nodes.toList (Array.emptyWithCapacity t.nodes.size) i n (by simpa using h)
  have h0 : (Array.emptyWithCapacity t.nodes.size : Array Nat).size = 0 := rfl
  rw [h0, Nat.zero_add] at h1
  exact h1 (w.below i n h)

/-- The table's value of a level is its value. -/
theorem At.eval {φ : Name → Nat} {t : Tab} (w : t.WF) : ∀ {l : Level} {i : Nat}, At t l i → (vals φ t).getD i 0 = Level.eval φ l
  | .zero, _, x => vals_get w (w.get _ _ x)
  | .succ _, _, ⟨j, x, y⟩ => by rw [vals_get w (w.get _ _ y), Node.val, x.eval w]; rfl
  | .max _ _, _, ⟨j, k, x, x', y⟩ => by rw [vals_get w (w.get _ _ y), Node.val, x.eval w, x'.eval w]; rfl
  | .imax _ _, _, ⟨j, k, x, x', y⟩ => by rw [vals_get w (w.get _ _ y), Node.val, x.eval w, x'.eval w]; rfl
  | .param _, _, x => vals_get w (w.get _ _ x)

theorem AtAll.eval {φ : Name → Nat} {t : Tab} (w : t.WF) : ∀ {ls : List Level} {is : List Nat}, AtAll t ls is →
    is.map (fun i => (vals φ t).getD i 0) = ls.map (Level.eval φ)
  | [], [], _ => rfl
  | _ :: _, _ :: _, x => by rw [List.map_cons, List.map_cons, x.1.eval w, x.2.eval w]

/-- What stands in a table keeps its value when the table grows. -/
theorem vals_mono {φ : Name → Nat} {t t' : Tab} (w : t.WF) (w' : t'.WF) (h : t.Le t') :
    ∀ i, i < t.nodes.size → (vals φ t').getD i 0 = (vals φ t).getD i 0 := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    have h1 : t.nodes[i]? = some t.nodes[i] := Array.getElem?_eq_getElem hi
    rw [vals_get w h1, vals_get w' (h.nodes i _ h1)]
    exact Node.val_congr (fun j hj => ih j hj (Nat.lt_trans hj hi)) (w.below i _ h1)

/-- A use within the bound `N`, at the values `v`: the sort below `N`, the constant one that `mem` admits. -/
def Use.ok (N : Nat) (mem : Name → List Nat → Bool) (v : Array Nat) : Use → Bool
  | .sort i => decide (v.getD i 0 < N)
  | .const c is => mem c (is.map fun i => v.getD i 0)

theorem Use.ok_congr {N : Nat} {mem : Name → List Nat → Bool} {v v' : Array Nat} : ∀ {x : Use},
    (∀ i ∈ x.nums, v.getD i 0 = v'.getD i 0) → x.ok N mem v = x.ok N mem v'
  | .sort i, h => by simp only [Use.ok, h i (by simp [Use.nums])]
  | .const c is, h => by
    simp only [Use.ok]
    exact congrArg (mem c) (List.map_congr_left h)

/-- The level parameters met are among `ps`. -/
def Node.declared {ps : List Name} (P : ParamSet ps) : Node → Bool
  | .param p => P.has p
  | _ => true

section Good

variable {N : Nat} {mem : Name → List Nat → Bool} {φ : Name → Nat}

/-- The uses all within the bound. -/
def Good (N : Nat) (mem : Name → List Nat → Bool) (φ : Name → Nat) (s : Uses) : Prop :=
  ∀ x ∈ s.uses, x.ok N mem (vals φ s.tab) = true

/-- `checkExpr` with the pairs admitted given as a function. -/
def checkE (N : Nat) (mem : Name → List Nat → Bool) (φ : Name → Nat) : Expr → Bool
  | .bvar _ => true
  | .sort u => decide (Level.eval φ u < N)
  | .const c ls => mem c (ls.map (Level.eval φ))
  | .app f a => checkE N mem φ f && checkE N mem φ a
  | .lam d b => checkE N mem φ d && checkE N mem φ b
  | .pi d b => checkE N mem φ d && checkE N mem φ b
  | .letE U v b => checkE N mem φ U && checkE N mem φ v && checkE N mem φ b

theorem checkE_eq {T : BoundedFragment.HashTrie (Name × List Nat)} (h : ∀ c vs, mem c vs = trieMem T c vs) :
    ∀ e : Expr, checkE N mem φ e = checkExpr N T φ e
  | .bvar _ => rfl
  | .sort _ => rfl
  | .const _ _ => h _ _
  | .app f a => by rw [checkE, checkExpr, checkE_eq h f, checkE_eq h a]
  | .lam f a => by rw [checkE, checkExpr, checkE_eq h f, checkE_eq h a]
  | .pi f a => by rw [checkE, checkExpr, checkE_eq h f, checkE_eq h a]
  | .letE T v b => by rw [checkE, checkExpr, checkE_eq h T, checkE_eq h v, checkE_eq h b]

/-- One use more, in a table that has grown. -/
theorem good_leaf {s : Uses} (w : s.WF) {t : Tab} (wt : t.WF) (h : s.tab.Le t) {x : Use} :
    Good N mem φ (Uses.put { s with tab := t } x) ↔ Good N mem φ s ∧ x.ok N mem (vals φ t) = true := by
  have key : ∀ y ∈ s.uses, y.ok N mem (vals φ t) = y.ok N mem (vals φ s.tab) := fun y hy =>
    Use.ok_congr fun i hi => vals_mono w.tab wt h i (w.nums y hy i hi)
  unfold Good
  rw [Uses.put_tab]
  constructor
  · intro hg
    refine ⟨fun y hy => ?_, hg x ((Uses.mem_put (s := { s with tab := t }) w.seen x x).mpr (.inl rfl))⟩
    rw [← key y hy]
    exact hg y ((Uses.mem_put (s := { s with tab := t }) w.seen x y).mpr (.inr hy))
  · rintro ⟨hg, hx⟩ y hy
    rcases (Uses.mem_put (s := { s with tab := t }) w.seen x y).mp hy with rfl | hy
    · exact hx
    · show y.ok N mem (vals φ t) = true
      rw [key y hy]; exact hg y hy

theorem good_collect : ∀ (e : Expr) {s : Uses}, s.WF →
    (Good N mem φ (collect e s) ↔ Good N mem φ s ∧ checkE N mem φ e = true)
  | .bvar _, s, _ => by simp [collect, checkE]
  | .sort u, s, w => by
    rw [collect, good_leaf w (numL_wf u w.tab) (numL_le u _)]
    simp only [Use.ok, checkE, (numL_at u s.tab).eval (numL_wf u w.tab)]
  | .const c ls, s, w => by
    rw [collect, good_leaf w (numLs_wf ls w.tab) (numLs_le ls _)]
    simp only [Use.ok, checkE, (numLs_at ls s.tab).eval (numLs_wf ls w.tab)]
  | .app f a, s, w => by
    rw [collect, good_collect a (collect_wf f w), good_collect f w, checkE, Bool.and_eq_true, and_assoc]
  | .lam f a, s, w => by
    rw [collect, good_collect a (collect_wf f w), good_collect f w, checkE, Bool.and_eq_true, and_assoc]
  | .pi f a, s, w => by
    rw [collect, good_collect a (collect_wf f w), good_collect f w, checkE, Bool.and_eq_true, and_assoc]
  | .letE T v b, s, w => by
    rw [collect, good_collect b (collect_wf v (collect_wf T w)), good_collect v (collect_wf T w), good_collect T w, checkE,
      Bool.and_eq_true, Bool.and_eq_true, and_assoc, and_assoc, and_assoc]

theorem good_collectAll : ∀ (es : List Expr) {s : Uses}, s.WF →
    (Good N mem φ (collectAll es s) ↔ Good N mem φ s ∧ ∀ e ∈ es, checkE N mem φ e = true)
  | [], s, _ => by simp [collectAll]
  | e :: es, s, w => by
    show Good N mem φ (collectAll es (collect e s)) ↔ _
    rw [good_collectAll es (collect_wf e w), good_collect e w, List.forall_mem_cons, and_assoc]

end Good

section Declared

variable {ps : List Name} (P : ParamSet ps)

/-- The table's parameters all among `ps`. -/
def AllDeclared (t : Tab) : Prop := ∀ n ∈ t.nodes, n.declared P = true

theorem declared_add {t : Tab} (w : t.WF) (n : Node) : AllDeclared P (t.add n).2 ↔ AllDeclared P t ∧ n.declared P = true := by
  unfold AllDeclared Tab.add
  cases h : t.num[n]? with
  | some i =>
    have hm : n ∈ t.nodes := Array.mem_of_getElem? (w.get n i h)
    exact ⟨fun h' => ⟨h', h' n hm⟩, fun h' => h'.1⟩
  | none =>
    show (∀ m ∈ t.nodes.push n, _) ↔ _
    constructor
    · intro h'
      exact ⟨fun m hm => h' m (Array.mem_push.mpr (.inl hm)), h' n (Array.mem_push.mpr (.inr rfl))⟩
    · rintro ⟨h1, h2⟩ m hm
      rcases Array.mem_push.mp hm with hm | rfl
      · exact h1 m hm
      · exact h2

theorem declared_numL : ∀ (l : Level) {t : Tab}, t.WF → (AllDeclared P (numL l t).2 ↔ AllDeclared P t ∧ l.paramsIn ps = true)
  | .zero, t, w => by rw [numL, declared_add P w]; rfl
  | .succ a, t, w => by
    rw [numL, declared_add P (numL_wf a w), declared_numL a w]; simp [Node.declared, Fragment.Level.paramsIn]
  | .max a b, t, w => by
    rw [numL, declared_add P (numL_wf b (numL_wf a w)), declared_numL b (numL_wf a w), declared_numL a w]
    simp [Node.declared, Fragment.Level.paramsIn, and_assoc]
  | .imax a b, t, w => by
    rw [numL, declared_add P (numL_wf b (numL_wf a w)), declared_numL b (numL_wf a w), declared_numL a w]
    simp [Node.declared, Fragment.Level.paramsIn, and_assoc]
  | .param p, t, w => by rw [numL, declared_add P w, Node.declared, P.h]; rfl

theorem declared_numLs : ∀ (ls : List Level) {t : Tab}, t.WF →
    (AllDeclared P (numLs ls t).2 ↔ AllDeclared P t ∧ ls.all (·.paramsIn ps) = true)
  | [], t, _ => by simp [numLs]
  | l :: ls, t, w => by
    rw [numLs, declared_numLs ls (numL_wf l w), declared_numL P l w, List.all_cons, Bool.and_eq_true, and_assoc]

theorem declared_collect : ∀ (e : Expr) {s : Uses}, s.WF →
    (AllDeclared P (collect e s).tab ↔ AllDeclared P s.tab ∧ e.lparamsIn ps = true)
  | .bvar _, s, _ => by simp [collect, Expr.lparamsIn]
  | .sort u, s, w => by rw [collect, Uses.put_tab]; exact declared_numL P u w.tab
  | .const c ls, s, w => by rw [collect, Uses.put_tab]; exact declared_numLs P ls w.tab
  | .app f a, s, w => by
    rw [collect, declared_collect a (collect_wf f w), declared_collect f w, Expr.lparamsIn, Bool.and_eq_true, and_assoc]
  | .lam f a, s, w => by
    rw [collect, declared_collect a (collect_wf f w), declared_collect f w, Expr.lparamsIn, Bool.and_eq_true, and_assoc]
  | .pi f a, s, w => by
    rw [collect, declared_collect a (collect_wf f w), declared_collect f w, Expr.lparamsIn, Bool.and_eq_true, and_assoc]
  | .letE T v b, s, w => by
    rw [collect, declared_collect b (collect_wf v (collect_wf T w)), declared_collect v (collect_wf T w), declared_collect T w,
      Expr.lparamsIn, Bool.and_eq_true, Bool.and_eq_true, and_assoc, and_assoc, and_assoc]

theorem collectAll_wf : ∀ (es : List Expr) {s : Uses}, s.WF → (collectAll es s).WF
  | [], _, w => w
  | e :: es, _, w => collectAll_wf es (collect_wf e w)

theorem declared_collectAll : ∀ (es : List Expr) {s : Uses}, s.WF →
    (AllDeclared P (collectAll es s).tab ↔ AllDeclared P s.tab ∧ ∀ e ∈ es, e.lparamsIn ps = true)
  | [], s, _ => by simp [collectAll]
  | e :: es, s, w => by
    show AllDeclared P (collectAll es (collect e s)).tab ↔ _
    rw [declared_collectAll es (collect_wf e w), declared_collect P e w, List.forall_mem_cons, and_assoc]

end Declared

/-! ## The admitted pairs, indexed -/

/-- The pairs of a list, as a set and by constant. -/
structure Index (A : List (Name × List Nat)) where
  mem : Name → List Nat → Bool
  of : Name → List (List Nat)
  hmem : ∀ c vs, mem c vs = true ↔ (c, vs) ∈ A
  hof : ∀ c vs, vs ∈ of c ↔ (c, vs) ∈ A

def group (g : Std.HashMap Name (List (List Nat))) (p : Name × List Nat) : Std.HashMap Name (List (List Nat)) :=
  g.alter p.1 fun o => some (p.2 :: o.getD [])

theorem group_mem (g : Std.HashMap Name (List (List Nat))) (p : Name × List Nat) (c : Name) (vs : List Nat) :
    vs ∈ (group g p).getD c [] ↔ (c, vs) = p ∨ vs ∈ g.getD c [] := by
  unfold group
  rw [Std.HashMap.getD_alter]
  by_cases h : p.1 = c
  · subst h
    simp only [beq_self_eq_true, ite_true, Option.getD_some, List.mem_cons, Std.HashMap.getD_eq_getD_getElem?]
    exact or_congr ⟨fun e => by rw [e], fun e => by rw [← e]⟩ Iff.rfl
  · simp only [beq_iff_eq, h, ite_false]
    exact ⟨.inr, fun h' => h'.elim (fun e => absurd (by rw [← e]) h) id⟩

theorem foldl_group : ∀ (A : List (Name × List Nat)) (g : Std.HashMap Name (List (List Nat))) (c : Name) (vs : List Nat),
    vs ∈ (A.foldl group g).getD c [] ↔ (c, vs) ∈ A ∨ vs ∈ g.getD c []
  | [], g, c, vs => by simp
  | p :: A, g, c, vs => by
    rw [List.foldl_cons, foldl_group A, group_mem, List.mem_cons]
    constructor
    · rintro (h | h | h)
      · exact .inl (.inr h)
      · exact .inl (.inl h)
      · exact .inr h
    · rintro ((h | h) | h)
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)

def Index.make (A : List (Name × List Nat)) : Index A :=
  let s := Std.HashSet.ofList A
  let g := A.foldl group {}
  { mem := fun c vs => s.contains (c, vs)
    of := fun c => g.getD c []
    hmem := fun c vs => by rw [Std.HashSet.contains_ofList, List.contains_iff_mem]
    hof := fun c vs => by rw [foldl_group A {} c vs]; simp }

theorem trieMem_iff {A : List (Name × List Nat)} {c : Name} {vs : List Nat} :
    trieMem (censusTrie A) c vs = true ↔ (c, vs) ∈ A := by
  refine ⟨BoundedFragment.mem_of_trieMem (BoundedFragment.all_censusTrie A), fun h => ?_⟩
  exact List.any_eq_true.mpr ⟨(c, vs), BoundedFragment.mem_find_censusTrie h, by simp⟩

theorem Index.mem_eq {A : List (Name × List Nat)} (ix : Index A) (c : Name) (vs : List Nat) :
    ix.mem c vs = trieMem (censusTrie A) c vs := Bool.eq_iff_iff.mpr ((ix.hmem c vs).trans trieMem_iff.symm)

/-! ## One declaration's entry -/

def valList : List Name → List Nat → Name → Nat
  | p :: ps, v :: vs, n => if n = p then v else valList ps vs n
  | _, _, _ => 0

theorem valList_eq : ∀ (ps : List Name) (vs : List Nat) (n : Name), valList ps vs n = valOf ps vs n
  | [], vs, n => by cases vs <;> rfl
  | _ :: _, [], n => rfl
  | p :: ps, v :: vs, n => by
    unfold valList valOf
    rw [List.zip_cons_cons, List.lookup_cons]
    by_cases h : n = p
    · subst h; simp
    · have h' : (n == p) = false := beq_eq_false_iff_ne.mpr h
      rw [ite_eq_right h, h', valList_eq ps vs n]; rfl

def valTable : List Name → List Nat → Std.HashMap Name Nat
  | p :: ps, v :: vs => (valTable ps vs).insert p v
  | _, _ => {}

theorem valTable_get : ∀ (ps : List Name) (vs : List Nat) (n : Name), (valTable ps vs).getD n 0 = valList ps vs n
  | [], vs, n => by cases vs <;> simp [valTable, valList]
  | _ :: _, [], n => by simp [valTable, valList]
  | p :: ps, v :: vs, n => by
    unfold valTable valList
    rw [Std.HashMap.getD_insert]
    by_cases h : n = p
    · subst h; simp
    · have h' : (p == n) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      rw [h', ite_eq_right h]
      exact valTable_get ps vs n

/-- The values of the parameters `ps`, by position (`valOf`); from a table when there are more than eight. -/
def valOfFast (ps : List Name) (vs : List Nat) : {f : Name → Nat // f = valOf ps vs} :=
  if ps.length ≤ 8 then ⟨valList ps vs, funext (valList_eq ps vs)⟩ else
    let M := valTable ps vs
    ⟨fun n => M.getD n 0, funext fun n => (valTable_get ps vs n).trans (valList_eq ps vs n)⟩

/-- An entry (`BoundedFragment.declEntries`: a name, its level parameters, its terms) with its terms' uses. -/
structure Sum where
  c : Name
  ps : List Name
  u : Uses

def Sum.of (e : Name × List Name × List Expr) : Sum := ⟨e.1, e.2.1, (usesOf e.2.2).1⟩

/-- `entryScoped`: no parameter twice, and only the entry's own in its terms. -/
def Sum.scoped (x : Sum) : Bool :=
  distinctGo x.ps {} && let P := ParamSet.make x.ps; x.u.tab.nodes.all (Node.declared P)

/-- `entryClosed`: at each choice of level values listed for it, its uses are within the bound. -/
def Sum.closed (N : Nat) {A : List (Name × List Nat)} (ix : Index A) (x : Sum) : Bool :=
  (ix.of x.c).all fun vs => !decide (vs.length = x.ps.length) ||
    let v := vals (valOfFast x.ps vs).1 x.u.tab
    x.u.uses.all (Use.ok N ix.mem v)

theorem nodupB_iff : ∀ {ps : List Name}, nodupB ps = true ↔ ps.Nodup
  | [] => by simp [nodupB]
  | p :: ps => by simp [nodupB, nodupB_iff (ps := ps)]

theorem Sum.scoped_eq (e : Name × List Name × List Expr) : (Sum.of e).scoped = entryScoped e.2.1 e.2.2 := by
  apply Bool.eq_iff_iff.mpr
  have h := declared_collectAll (ParamSet.make e.2.1) e.2.2 Uses.wf_empty
  unfold AllDeclared at h
  have h0 : ∀ n ∈ (Uses.tab {}).nodes, n.declared (ParamSet.make e.2.1) = true := fun n hn => by simp at hn
  simp only [Sum.scoped, Sum.of, entryScoped, (usesOf e.2.2).2, Bool.and_eq_true, distinctGo_iff, nodupB_iff, Array.all_eq_true',
    List.all_eq_true, h]
  constructor
  · rintro ⟨h1, _, h2⟩; exact ⟨h1.1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, fun _ _ => by simp⟩, h0, h2⟩

theorem Sum.closed_eq (N : Nat) {A : List (Name × List Nat)} (ix : Index A) (e : Name × List Name × List Expr) :
    (Sum.of e).closed N ix = entryClosed N (censusTrie A) e.1 e.2.1 e.2.2 := by
  apply Bool.eq_iff_iff.mpr
  have key : ∀ vs, (collectAll e.2.2 {}).uses.all (Use.ok N ix.mem (vals (valOf e.2.1 vs) (collectAll e.2.2 {}).tab)) = true ↔
      e.2.2.all (checkExpr N (censusTrie A) (valOf e.2.1 vs)) = true := fun vs => by
    have h := good_collectAll (N := N) (mem := ix.mem) (φ := valOf e.2.1 vs) e.2.2 Uses.wf_empty
    unfold Good at h
    rw [Array.all_eq_true', h, List.all_eq_true]
    constructor
    · rintro ⟨_, h2⟩ x hx; rw [← checkE_eq ix.mem_eq]; exact h2 x hx
    · intro h2; exact ⟨fun x hx => by simp at hx, fun x hx => by rw [checkE_eq ix.mem_eq]; exact h2 x hx⟩
  simp only [Sum.closed, Sum.of, entryClosed, (usesOf e.2.2).2, (valOfFast _ _).2, List.all_eq_true (p := fun vs => _ || _),
    List.all_eq_true (p := fun p => List.all _ _), Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, key]
  constructor
  · rintro h ⟨c, vs⟩ hp
    simp only [entriesFor, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hm, hl, hc⟩ := hp
    have hA : (c, vs) ∈ A := BoundedFragment.HashTrie.all_find _ _ (BoundedFragment.all_censusTrie A) _ hm
    exact (h vs ((ix.hof _ _).mpr (hc ▸ hA))).resolve_left (fun h' => h' hl)
  · intro h vs hvs
    by_cases hl : vs.length = e.2.1.length
    · refine .inr (h (e.1, vs) ?_)
      simp only [entriesFor, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨BoundedFragment.mem_find_censusTrie ((ix.hof _ _).mp hvs), hl, trivial⟩
    · exact .inl hl

/-! ## All declarations -/

/-- The entries of a file's declarations, each with its uses. -/
def sums (ds : List Decl) : List Sum := (ds.flatMap BoundedFragment.declEntries).map Sum.of

def noHole : Decl → Bool
  | .hole _ _ _ => false
  | _ => true

/-- `BoundedFragment.declUniform`: a block's constructors are listed wherever its family is. -/
def uniform {A : List (Name × List Nat)} (ix : Index A) : Decl → Bool
  | .ind S => (ix.of S.name).all fun vs => S.ctors.all fun k => ix.mem k.name vs
  | _ => true

/-- The census of `BoundedFragment.levelCensus`, and that every entry is listed at level values 0. -/
def below (N : Nat) {A : List (Name × List Nat)} (ix : Index A) (ds : List Decl) (xs : List Sum) : Bool :=
  ds.all noHole && xs.all (fun x => ix.mem x.c (x.ps.map fun _ => 0)) && xs.all Sum.scoped && xs.all (Sum.closed N ix) &&
    ds.all (uniform ix)

theorem scoped_iff (d : Decl) : BoundedFragment.declScoped d = true ↔
    noHole d = true ∧ ∀ e ∈ BoundedFragment.declEntries d, entryScoped e.2.1 e.2.2 = true := by
  cases d with
  | ind S => simp only [BoundedFragment.declScoped, noHole, BoundedFragment.declEntries, List.forall_mem_map, List.all_eq_true, true_and]
  | _ => simp [BoundedFragment.declScoped, noHole, BoundedFragment.declEntries]

theorem closed_iff (N : Nat) (A : List (Name × List Nat)) (d : Decl) : BoundedFragment.declClosed N (censusTrie A) d = true ↔
    noHole d = true ∧ ∀ e ∈ BoundedFragment.declEntries d, entryClosed N (censusTrie A) e.1 e.2.1 e.2.2 = true := by
  cases d with
  | ind S => simp only [BoundedFragment.declClosed, noHole, BoundedFragment.declEntries, List.forall_mem_map, List.all_eq_true, true_and]
  | _ => simp [BoundedFragment.declClosed, noHole, BoundedFragment.declEntries]

theorem covers_iff (T : BoundedFragment.HashTrie (Name × List Nat)) (d : Decl) :
    (∀ p ∈ d.stores, trieMem T p.1 (p.2.lparams.map fun _ => 0) = true) ↔
      ∀ e ∈ BoundedFragment.declEntries d, trieMem T e.1 (e.2.1.map fun _ => 0) = true := by
  cases d with
  | ind S => simp only [BoundedFragment.declEntries, List.forall_mem_map]
  | _ => simp [Decl.stores, Decl.apply, Env.add, Env.empty, BoundedFragment.declEntries]

theorem uniform_eq {A : List (Name × List Nat)} (ix : Index A) (d : Decl) :
    uniform ix d = BoundedFragment.declUniform (censusTrie A) d := by
  cases d with
  | ind S =>
    apply Bool.eq_iff_iff.mpr
    simp only [uniform, BoundedFragment.declUniform, List.all_eq_true, List.mem_filter, decide_eq_true_eq, ix.mem_eq]
    constructor
    · rintro h ⟨c, vs⟩ ⟨hm, hc⟩ k hk
      have hA : (c, vs) ∈ A := BoundedFragment.HashTrie.all_find _ _ (BoundedFragment.all_censusTrie A) _ hm
      exact h vs ((ix.hof _ _).mpr (hc ▸ hA)) k hk
    · intro h vs hvs k hk
      exact h (S.name, vs) ⟨BoundedFragment.mem_find_censusTrie ((ix.hof _ _).mp hvs), rfl⟩ k hk
  | defn _ _ => rfl
  | thm _ _ _ => rfl
  | hole _ _ _ => rfl

theorem sums_forall (ds : List Decl) (P : Sum → Prop) :
    (∀ x ∈ sums ds, P x) ↔ ∀ d ∈ ds, ∀ e ∈ BoundedFragment.declEntries d, P (Sum.of e) := by
  simp only [sums, List.mem_map, List.mem_flatMap]
  constructor
  · intro h d hd e he; exact h _ ⟨e, ⟨d, hd, he⟩, rfl⟩
  · rintro h _ ⟨e, ⟨d, hd, he⟩, rfl⟩; exact h d hd e he

/-- **`below` answers as the census does.** -/
theorem below_eq (N : Nat) {A : List (Name × List Nat)} (ix : Index A) (ds : List Decl) :
    below N ix ds (sums ds) = (BoundedFragment.levelCensus N A ds &&
      ds.all fun d => d.stores.all fun p => trieMem (censusTrie A) p.1 (p.2.lparams.map fun _ => 0)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [below, BoundedFragment.levelCensus, BoundedFragment.censusScoped, BoundedFragment.censusClosed,
    BoundedFragment.censusUniform, Bool.and_eq_true, List.all_eq_true (l := ds), List.all_eq_true (l := sums ds), sums_forall,
    List.all_eq_true (l := Decl.stores _), scoped_iff, closed_iff, covers_iff, uniform_eq, Sum.scoped_eq, Sum.closed_eq, ix.mem_eq]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact ⟨⟨⟨fun d hd => ⟨h1 d hd, h3 d hd⟩, fun d hd => ⟨h1 d hd, h4 d hd⟩⟩, h5⟩, h2⟩
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨⟨⟨⟨fun d hd => (h1 d hd).1, h4⟩, fun d hd => (h1 d hd).2⟩, fun d hd => (h2 d hd).2⟩, h3⟩

/-! ## The search for the pairs

Nothing here is proved: what is found is checked by `below`. -/

/-- What working out an entry at one choice of values costs: its table, its uses, its parameters. -/
def Sum.cost (x : Sum) : Nat := x.u.uses.foldl (fun n y => n + y.nums.length + 1) (x.u.tab.nodes.size + x.ps.length)

/-- The pairs an entry uses at the values `vs`, put before `work`. -/
def Sum.next (x : Sum) (vs : List Nat) (work : List (Name × List Nat)) : List (Name × List Nat) :=
  let v := vals (valOfFast x.ps vs).1 x.u.tab
  x.u.uses.foldl (fun w y => match y with
    | .sort _ => w
    | .const c is => (c, is.map fun i => v.getD i 0) :: w) work

/-- Entries by name, with their cost, and blocks by their family's name. -/
structure Maps where
  sums : Std.HashMap Name (List (Nat × Sum))
  blocks : Std.HashMap Name (List IndSpec)

def Maps.make (ds : List Decl) (xs : List Sum) : Maps where
  sums := xs.foldl (fun m x => m.alter x.c fun o => some ((x.cost, x) :: o.getD [])) {}
  blocks := (ds.flatMap BoundedFragment.declBlocks).foldl (fun m S => m.alter S.name fun o => some (S :: o.getD [])) {}

def Maps.cost (m : Maps) (c : Name) (n : Nat) : Nat :=
  (m.blocks.getD c []).foldl (fun k S => k + S.ctors.length * (n + 1)) ((m.sums.getD c []).foldl (fun k x => k + x.1) 0)

/-- From the pairs `work`, all that they reach: `none` when that costs more than `left` steps. A pair taken off the list costs
one; a new one what `Maps.cost` says besides. -/
def search (m : Maps) (left : Nat) (work acc : List (Name × List Nat)) (seen : Std.HashSet (Name × List Nat)) :
    Option (List (Name × List Nat)) :=
  match left, work with
  | _, [] => some acc
  | 0, _ :: _ => none
  | left + 1, (c, vs) :: work =>
    if seen.contains (c, vs) then search m left work acc seen else
    let k := m.cost c vs.length
    if left < k then none else
    let work := (m.blocks.getD c []).foldl (fun w S => S.ctors.foldl (fun w k => (k.name, vs) :: w) w) work
    let work := (m.sums.getD c []).foldl (fun w x => if vs.length = x.2.ps.length then x.2.next vs w else w) work
    search m (left - k) work ((c, vs) :: acc) (seen.insert (c, vs))
termination_by left

/-! ### For a very small file

Lean's kernel cannot run a table by hashes, and runs the check of a file of a few lines all the same (the controls of
`bounded-fragment/link/`). So a file of fewer nodes than `smallFile` has the plain search of `Census.lean`, on at most
`smallSteps` steps. -/

def smallFile : Nat := 4000
def smallSteps : Nat := 1000

/-- What is left of an allowance of nodes after a term, with its levels'. -/
def room : Expr → Nat → Nat
  | _, 0 => 0
  | .bvar _, n + 1 => n
  | .sort u, n + 1 => Level.room u n
  | .const _ ls, n + 1 => ls.foldl (fun n l => Level.room l n) n
  | .app f a, n + 1 => room a (room f n)
  | .lam A b, n + 1 => room b (room A n)
  | .pi A B, n + 1 => room B (room A n)
  | .letE T v b, n + 1 => room b (room v (room T n))

open BoundedFragment (HashTrie closureSucc) in
/-- `BoundedFragment.closureGo`, saying whether it ended. -/
def plainGo (ents : HashTrie (Name × List Name × List Expr)) (blocks : HashTrie IndSpec) :
    Nat → List (Name × List Nat) → List (Name × List Nat) → HashTrie (Name × List Nat) → Option (List (Name × List Nat))
  | _, [], acc, _ => some acc
  | 0, _ :: _, _, _ => none
  | fuel + 1, (c, vs) :: work, acc, seen =>
    bif trieMem seen c vs then plainGo ents blocks fuel work acc seen
    else plainGo ents blocks fuel (closureSucc ents blocks c vs ++ work) ((c, vs) :: acc) (seen.insert (c, vs) (nameHash c))

/-- The pairs reached from every stored constant at level values 0, or none at all when the search is not done within
`budget` steps. -/
def pairs (budget : Nat) (ds : List Decl) (xs : List Sum) : List (Name × List Nat) :=
  let ents := ds.flatMap BoundedFragment.declEntries
  let start := ents.map fun e => (e.1, e.2.1.map fun _ => 0)
  let small := if ents.foldl (fun n e => e.2.2.foldl (fun n r => room r n) n) smallFile > 0 then
      let entsT := ents.foldl (fun t e => t.insert e (nameHash e.1)) (BoundedFragment.HashTrie.empty 10)
      let blocksT := (ds.flatMap BoundedFragment.declBlocks).foldl (fun t S => t.insert S (nameHash S.name)) (BoundedFragment.HashTrie.empty 10)
      plainGo entsT blocksT (min budget smallSteps) start [] (BoundedFragment.HashTrie.empty 10)
    else none
  match small with
  | some A => A.reverse
  | none => if budget ≤ smallSteps then [] else (search (Maps.make ds xs) budget start [] {}).getD []

end ProvedCore.LevelSearch
