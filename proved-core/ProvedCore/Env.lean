/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.1.0 (2026-11-29). Adapted from the small checker's
`checker/Checker/Core.lean` at commit a87db5ac1 (`Role`, `Entry`, `CEnv`).
-/
import Std.Data.HashMap
import Fragment.Decl
import ProvedCore.Basics

/-!
# The environment

The judgements are about the fragment's environment (`Env.lean`): a list
of named `ConstInfo`s, read by `Env.find?`. Looking a name up in a list
is slow, so `PEnv` keeps the same constants in a hash map too, with the
invariant `inv` that the map and the list agree on every name. A lookup
reads the map and returns, with the entry, the fact about the list the
rules need. Each entry also carries two pieces of bookkeeping no rule
reads: what it is for (`Role`, used only to decide whether a failure is
a reject or a decline, and to decline without a check a declaration that
mentions a declined block's recursor) and its position (`order`, the
height lazy δ compares).
-/

namespace ProvedCore

open Fragment

inductive Role where
  /-- An accepted definition, stored as `ConstKind.defn v`: δ unfolds it. -/
  | defn
  /-- A theorem, stored as its statement, `ConstKind.assumed`. -/
  | thm
  /-- A type former of a block whose check was declined, taken as an
  assumption (`ConstKind.assumed`, a hole of `Modular.lean`). The
  record's own claims (`oneCtor`, the counts, the constructor list) are
  read only to decline more often. (0.3.2's `Role.assumedType`.) -/
  | assumedType (oneCtor : Bool) (numParams numIndices : Nat) (ctors : List Name)
  /-- A constructor of such a block, assumed (a hole). -/
  | assumedCtor (induct : Name) (numParams : Nat)
  /-- A recursor of such a block, assumed (a hole): it never fires, and
  a comparison that meets it applied to `arity` arguments declines. -/
  | assumedRec (arity : Nat)
  /-- A definition whose check was declined: its type a hole, its value
  never unfolded. -/
  | declined
  /-- A constant of an accepted inductive block, stored as the fragment
  generates it (`IndSpec.install`): the former (`ConstKind.induct`), a
  constructor (`ConstKind.ctor`) or the recursor (`ConstKind.recursor`). -/
  | block
  deriving Inhabited

structure Entry where
  info : ConstInfo
  role : Role
  order : Nat

/-- The fragment's environment, indexed. -/
structure PEnv where
  env : Env
  map : Std.HashMap Name Entry
  size : Nat
  inv : ∀ c, (map[c]?).map Entry.info = env.find? c

def PEnv.empty : PEnv where
  env := Env.empty
  map := {}
  size := 0
  inv := by intro c; simp

/-- `Env.add`, in both. -/
def PEnv.add (E : PEnv) (c : Name) (ci : ConstInfo) (role : Role) : PEnv where
  env := E.env.add c ci
  map := E.map.insert c ⟨ci, role, E.size⟩
  size := E.size + 1
  inv := by
    intro x
    rw [Env.find?_add]
    by_cases h : x = c
    · subst h
      simp
    · have h' : c ≠ x := Ne.symm h
      simp [Std.HashMap.getElem?_insert, h, h', E.inv x]

/-- The entry at a name, with what it says about the list. -/
def PEnv.lookup (E : PEnv) (c : Name) : {o : Option Entry // o.map Entry.info = E.env.find? c} :=
  ⟨E.map[c]?, E.inv c⟩

/-- `Env.find?`, through the index. -/
def PEnv.find? (E : PEnv) (c : Name) : Option {e : Entry // E.env.find? c = some e.info} :=
  match E.lookup c with
  | ⟨some e, h⟩ => some ⟨e, h.symm⟩
  | ⟨none, _⟩ => none

/-- A fresh name, with the fact. -/
def PEnv.isFresh (E : PEnv) (c : Name) : Option (PLift (E.env.find? c = none)) :=
  match E.lookup c with
  | ⟨none, h⟩ => some ⟨h.symm⟩
  | ⟨some _, _⟩ => none

theorem isSome_of_map {o : Option Entry} {x : Option ConstInfo} (h : o.map Entry.info = x) :
    o.isSome = x.isSome := by
  rw [← h, Option.isSome_map]

theorem PEnv.isSome_lookup (E : PEnv) (c : Name) :
    (E.lookup c).1.isSome = (E.env.find? c).isSome :=
  isSome_of_map (E.lookup c).2

/-- The bookkeeping of a name, read by no rule. -/
def PEnv.role? (E : PEnv) (c : Name) : Option Entry := E.map[c]?

/-! ## Deciding `Expr.Scoped` on a shared term

`Expr.Scoped` is three tree walks (`closedAt`, `consts`, `lparamsIn`). A
term read from an export is a DAG: a subterm used twice is stored once
(a doubling tower `K e e`, con-leche's `tower_*` fixtures), and a tree
walk of it is exponential in its stored size. The proved core asks
`Expr.Scoped` of every type it stores as a hole (`Judged.hole`,
`addHoles`), so a theorem or block declined for running out of budget on
such a term never finished (measured on some rows of the
corpus). `PEnv.scoped?` decides the same facts by one walk (`okC`) that
remembers the compound subterms it has just found in scope, with their
binder depth, and skips them when met again. The memory is compared
pointer first: Lean core's `withPtrEq`, which the compiled code runs as
a pointer test (`implemented_by` a pointer-equality primitive) before
falling back to the structural comparison, while its meaning in the
logic is that structural comparison (its continuation). So the theorems
are about the structural comparison, and only speed depends on the
pointer test. The memory keeps the `memoCap` most
recent pairs, so a lookup costs at most `memoCap` comparisons. Only a
`true` is used, and it is proved to mean `Expr.Scoped` (`okC_sound`,
`okAt_scoped`); the answers are those of the three walks. -/

/-- The three facts of `Expr.Scoped` as one structural walk. -/
def okAt (E : PEnv) (ps : List Name) : Nat → Expr → Bool
  | k, .bvar i => decide (i < k)
  | _, .sort u => u.paramsIn ps
  | _, .const c ls => (E.lookup c).1.isSome && ls.all (·.paramsIn ps)
  | k, .app f a => okAt E ps k f && okAt E ps k a
  | k, .lam A b => okAt E ps k A && okAt E ps (k + 1) b
  | k, .pi A B => okAt E ps k A && okAt E ps (k + 1) B
  | k, .letE T v b => okAt E ps k T && okAt E ps k v && okAt E ps (k + 1) b

theorem okAt_closed (E : PEnv) (ps : List Name) :
    (k : Nat) → (e : Expr) → okAt E ps k e = true → e.closedAt k = true
  | k, .bvar i, h => by simpa [okAt, Expr.closedAt] using h
  | _, .sort _, _ => by simp [Expr.closedAt]
  | _, .const _ _, _ => by simp [Expr.closedAt]
  | k, .app f a, h => by
    simp only [okAt, Bool.and_eq_true] at h
    simp [Expr.closedAt, okAt_closed E ps k f h.1, okAt_closed E ps k a h.2]
  | k, .lam A b, h => by
    simp only [okAt, Bool.and_eq_true] at h
    simp [Expr.closedAt, okAt_closed E ps k A h.1, okAt_closed E ps (k + 1) b h.2]
  | k, .pi A B, h => by
    simp only [okAt, Bool.and_eq_true] at h
    simp [Expr.closedAt, okAt_closed E ps k A h.1, okAt_closed E ps (k + 1) B h.2]
  | k, .letE T v b, h => by
    simp only [okAt, Bool.and_eq_true] at h
    simp [Expr.closedAt, okAt_closed E ps k T h.1.1, okAt_closed E ps k v h.1.2,
      okAt_closed E ps (k + 1) b h.2]

theorem okAt_lparams (E : PEnv) (ps : List Name) :
    (k : Nat) → (e : Expr) → okAt E ps k e = true → e.lparamsIn ps = true
  | _, .bvar _, _ => by simp [Expr.lparamsIn]
  | _, .sort _, h => by simpa [okAt, Expr.lparamsIn] using h
  | _, .const _ _, h => by
    simp only [okAt, Bool.and_eq_true] at h
    simpa [Expr.lparamsIn] using h.2
  | k, .app f a, h => by
    simp only [okAt, Bool.and_eq_true] at h
    simp [Expr.lparamsIn, okAt_lparams E ps k f h.1, okAt_lparams E ps k a h.2]
  | k, .lam A b, h => by
    simp only [okAt, Bool.and_eq_true] at h
    simp [Expr.lparamsIn, okAt_lparams E ps k A h.1, okAt_lparams E ps (k + 1) b h.2]
  | k, .pi A B, h => by
    simp only [okAt, Bool.and_eq_true] at h
    simp [Expr.lparamsIn, okAt_lparams E ps k A h.1, okAt_lparams E ps (k + 1) B h.2]
  | k, .letE T v b, h => by
    simp only [okAt, Bool.and_eq_true] at h
    simp [Expr.lparamsIn, okAt_lparams E ps k T h.1.1, okAt_lparams E ps k v h.1.2,
      okAt_lparams E ps (k + 1) b h.2]

theorem okAt_consts (E : PEnv) (ps : List Name) :
    (k : Nat) → (e : Expr) → okAt E ps k e = true → ∀ c ∈ e.consts, (E.env.find? c).isSome = true
  | _, .bvar _, _ => by simp [Expr.consts]
  | _, .sort _, _ => by simp [Expr.consts]
  | _, .const n _, h => by
    simp only [okAt, Bool.and_eq_true] at h
    intro c hc
    simp only [Expr.consts, List.mem_singleton] at hc
    subst hc
    simpa [PEnv.isSome_lookup] using h.1
  | k, .app f a, h => by
    simp only [okAt, Bool.and_eq_true] at h
    intro c hc
    simp only [Expr.consts, List.mem_append] at hc
    rcases hc with hc | hc
    · exact okAt_consts E ps k f h.1 c hc
    · exact okAt_consts E ps k a h.2 c hc
  | k, .lam A b, h => by
    simp only [okAt, Bool.and_eq_true] at h
    intro c hc
    simp only [Expr.consts, List.mem_append] at hc
    rcases hc with hc | hc
    · exact okAt_consts E ps k A h.1 c hc
    · exact okAt_consts E ps (k + 1) b h.2 c hc
  | k, .pi A B, h => by
    simp only [okAt, Bool.and_eq_true] at h
    intro c hc
    simp only [Expr.consts, List.mem_append] at hc
    rcases hc with hc | hc
    · exact okAt_consts E ps k A h.1 c hc
    · exact okAt_consts E ps (k + 1) B h.2 c hc
  | k, .letE T v b, h => by
    simp only [okAt, Bool.and_eq_true] at h
    intro c hc
    simp only [Expr.consts, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact okAt_consts E ps k T h.1.1 c hc
    · exact okAt_consts E ps k v h.1.2 c hc
    · exact okAt_consts E ps (k + 1) b h.2 c hc

/-- A `true` of `okAt` gives `Expr.Scoped`. -/
theorem okAt_scoped {E : PEnv} {ps : List Name} {k : Nat} {e : Expr} (h : okAt E ps k e = true) :
    Expr.Scoped E.env ps k e :=
  ⟨okAt_closed E ps k e h, okAt_consts E ps k e h, okAt_lparams E ps k e h⟩

/-- The memory of `okC`: pairs (subterm, binder depth) found in scope. -/
abbrev Memo := List (Expr × Nat)

/-- Every remembered pair is in scope. -/
abbrev MemoOk (E : PEnv) (ps : List Name) (c : Memo) : Prop := ∀ p ∈ c, okAt E ps p.2 p.1 = true

/-- How many pairs the memory keeps (the most recent). -/
def memoCap : Nat := 64

/-- The first `n` pairs. -/
def memoKeep : Nat → Memo → Memo
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, p :: ps => p :: memoKeep n ps

theorem mem_memoKeep : (n : Nat) → (l : Memo) → (p : Expr × Nat) → p ∈ memoKeep n l → p ∈ l
  | 0, _, _, h => by simp [memoKeep] at h
  | _ + 1, [], _, h => by simp [memoKeep] at h
  | n + 1, q :: qs, p, h => by
    simp only [memoKeep, List.mem_cons] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (mem_memoKeep n qs p h)

/-- Is `(e, k)` remembered? Pointer first: Lean core's `withPtrEq` is
`implemented_by` a pointer test in the compiled code, but its value in
the logic is its continuation, the structural comparison `e = e'`; so
only speed depends on the pointer test. -/
def memoSeen (e : Expr) (k : Nat) : Memo → Bool
  | [] => false
  | (e', k') :: rest =>
    (decide (k = k') && withPtrEq e e' (fun _ => decide (e = e')) (fun h => by subst h; simp)) ||
      memoSeen e k rest

theorem memoSeen_ok {E : PEnv} {ps : List Name} {e : Expr} {k : Nat} :
    (c : Memo) → MemoOk E ps c → memoSeen e k c = true → okAt E ps k e = true
  | [], _, h => by simp [memoSeen] at h
  | (e', k') :: rest, hc, h => by
    simp only [memoSeen, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hk, he⟩ | h
    · have he' : decide (e = e') = true := he
      have hee : e = e' := of_decide_eq_true he'
      subst hk
      subst hee
      exact hc (e, k) (by simp)
    · exact memoSeen_ok rest (fun p hp => hc p (by simp [hp])) h

/-- Remember `(e, k)` when the check found it in scope. -/
def memoPush (e : Expr) (k : Nat) : Bool × Memo → Bool × Memo
  | (true, c) => (true, memoKeep memoCap ((e, k) :: c))
  | (false, c) => (false, c)

/-- Two checks in order, the memory threaded; the first `false` stops. -/
def memoSeq (r : Bool × Memo) (k2 : Memo → Bool × Memo) : Bool × Memo :=
  match r with
  | (true, c) => k2 c
  | (false, c) => (false, c)

/-- `okAt` with the memory. -/
def okC (E : PEnv) (ps : List Name) : Nat → Expr → Memo → Bool × Memo
  | k, .bvar i, c => (decide (i < k), c)
  | _, .sort u, c => (u.paramsIn ps, c)
  | _, .const n ls, c => ((E.lookup n).1.isSome && ls.all (·.paramsIn ps), c)
  | k, e@(.app f a), c =>
    if memoSeen e k c then (true, c)
    else memoPush e k (memoSeq (okC E ps k f c) fun c1 => okC E ps k a c1)
  | k, e@(.lam A b), c =>
    if memoSeen e k c then (true, c)
    else memoPush e k (memoSeq (okC E ps k A c) fun c1 => okC E ps (k + 1) b c1)
  | k, e@(.pi A B), c =>
    if memoSeen e k c then (true, c)
    else memoPush e k (memoSeq (okC E ps k A c) fun c1 => okC E ps (k + 1) B c1)
  | k, e@(.letE T v b), c =>
    if memoSeen e k c then (true, c)
    else memoPush e k
      (memoSeq (okC E ps k T c) fun c1 => memoSeq (okC E ps k v c1) fun c2 => okC E ps (k + 1) b c2)

theorem memoPush_ok {E : PEnv} {ps : List Name} {e : Expr} {k : Nat} {r : Bool × Memo}
    (h : (r.1 = true → okAt E ps k e = true) ∧ MemoOk E ps r.2) :
    ((memoPush e k r).1 = true → okAt E ps k e = true) ∧ MemoOk E ps (memoPush e k r).2 := by
  obtain ⟨b, c⟩ := r
  cases b with
  | false => exact ⟨fun h' => by simp [memoPush] at h', by simpa [memoPush] using h.2⟩
  | true =>
    have hok : okAt E ps k e = true := h.1 rfl
    refine ⟨fun _ => hok, ?_⟩
    intro p hp
    simp only [memoPush] at hp
    have hp' := mem_memoKeep memoCap _ p hp
    simp only [List.mem_cons] at hp'
    rcases hp' with rfl | hp'
    · exact hok
    · exact h.2 p hp'

theorem memoSeq_ok {E : PEnv} {ps : List Name} {P Q : Prop} {r : Bool × Memo} {k2 : Memo → Bool × Memo}
    (h1 : (r.1 = true → P) ∧ MemoOk E ps r.2)
    (h2 : ∀ c1, MemoOk E ps c1 → ((k2 c1).1 = true → Q) ∧ MemoOk E ps (k2 c1).2) :
    ((memoSeq r k2).1 = true → P ∧ Q) ∧ MemoOk E ps (memoSeq r k2).2 := by
  obtain ⟨b, c⟩ := r
  cases b with
  | false => exact ⟨fun h => by simp [memoSeq] at h, by simpa [memoSeq] using h1.2⟩
  | true =>
    have hP : P := h1.1 rfl
    have hk := h2 c h1.2
    exact ⟨fun h => ⟨hP, hk.1 (by simpa [memoSeq] using h)⟩, by simpa [memoSeq] using hk.2⟩

/-- **`okC` is sound**: a `true` is `okAt`, and the memory stays in scope. -/
theorem okC_sound (E : PEnv) (ps : List Name) :
    (k : Nat) → (e : Expr) → (c : Memo) → MemoOk E ps c →
      ((okC E ps k e c).1 = true → okAt E ps k e = true) ∧ MemoOk E ps (okC E ps k e c).2
  | k, .bvar i, c, hc => ⟨fun h => by simpa [okC, okAt] using h, by simpa [okC] using hc⟩
  | _, .sort _, c, hc => ⟨fun h => by simpa [okC, okAt] using h, by simpa [okC] using hc⟩
  | _, .const _ _, c, hc => ⟨fun h => by simpa [okC, okAt] using h, by simpa [okC] using hc⟩
  | k, .app f a, c, hc => by
    simp only [okC]
    by_cases hs : memoSeen (.app f a) k c = true
    · rw [ite_eq_left hs]
      exact ⟨fun _ => memoSeen_ok c hc hs, hc⟩
    · rw [ite_eq_right hs]
      apply memoPush_ok
      have h := memoSeq_ok (k2 := fun c1 => okC E ps k a c1) (okC_sound E ps k f c hc)
        (fun c1 h1 => okC_sound E ps k a c1 h1)
      exact ⟨fun hr => by
        obtain ⟨h1, h2⟩ := h.1 hr
        simp only [okAt, h1, h2, Bool.and_self], h.2⟩
  | k, .lam A b, c, hc => by
    simp only [okC]
    by_cases hs : memoSeen (.lam A b) k c = true
    · rw [ite_eq_left hs]
      exact ⟨fun _ => memoSeen_ok c hc hs, hc⟩
    · rw [ite_eq_right hs]
      apply memoPush_ok
      have h := memoSeq_ok (k2 := fun c1 => okC E ps (k + 1) b c1) (okC_sound E ps k A c hc)
        (fun c1 h1 => okC_sound E ps (k + 1) b c1 h1)
      exact ⟨fun hr => by
        obtain ⟨h1, h2⟩ := h.1 hr
        simp only [okAt, h1, h2, Bool.and_self], h.2⟩
  | k, .pi A B, c, hc => by
    simp only [okC]
    by_cases hs : memoSeen (.pi A B) k c = true
    · rw [ite_eq_left hs]
      exact ⟨fun _ => memoSeen_ok c hc hs, hc⟩
    · rw [ite_eq_right hs]
      apply memoPush_ok
      have h := memoSeq_ok (k2 := fun c1 => okC E ps (k + 1) B c1) (okC_sound E ps k A c hc)
        (fun c1 h1 => okC_sound E ps (k + 1) B c1 h1)
      exact ⟨fun hr => by
        obtain ⟨h1, h2⟩ := h.1 hr
        simp only [okAt, h1, h2, Bool.and_self], h.2⟩
  | k, .letE T v b, c, hc => by
    simp only [okC]
    by_cases hs : memoSeen (.letE T v b) k c = true
    · rw [ite_eq_left hs]
      exact ⟨fun _ => memoSeen_ok c hc hs, hc⟩
    · rw [ite_eq_right hs]
      apply memoPush_ok
      have h := memoSeq_ok
        (k2 := fun c1 => memoSeq (okC E ps k v c1) fun c2 => okC E ps (k + 1) b c2)
        (okC_sound E ps k T c hc)
        (fun c1 h1 => memoSeq_ok (k2 := fun c2 => okC E ps (k + 1) b c2)
          (okC_sound E ps k v c1 h1) (fun c2 h2 => okC_sound E ps (k + 1) b c2 h2))
      exact ⟨fun hr => by
        obtain ⟨h1, h2, h3⟩ := h.1 hr
        simp only [okAt, h1, h2, h3, Bool.and_self], h.2⟩

/-- A term in scope (`Expr.Scoped`, `Decl.lean`): closed, its constants
stored, its level parameters declared. What a hole needs. Decided by
`okC` (one walk, shared subterms remembered), proved by `okC_sound`. -/
def PEnv.scoped? (E : PEnv) (ps : List Name) (k : Nat) (T : Expr) :
    Option (PLift (Expr.Scoped E.env ps k T)) :=
  if h : (okC E ps k T []).1 = true then
    some ⟨okAt_scoped ((okC_sound E ps k T [] (fun _ hp => by simp at hp)).1 h)⟩
  else none

def distinct : List Name → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinct xs

theorem distinct_nodup : ∀ {xs : List Name}, distinct xs = true → xs.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [distinct, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    refine List.nodup_cons.mpr ⟨?_, distinct_nodup h2⟩
    simpa using h1

/-! ## Installing an accepted inductive block

The fragment stores a block (`IndSpec.install`, `Decl.lean`) as the
former, then each constructor in order, then the recursor; for a block
with no nesting that is `(S.envCtors env).add S.recName S.recInfo`, with
`envCtors` the constructor fold over `envInd`. The same steps through
`PEnv.add` keep the index, and the environment they build is the
fragment's, by the three equations below. `Env.add` asks no freshness:
the facts that the names are new are `IndOk`'s conjunct O2, which the
block check proves; nothing here needs them. -/

/-- The former, `IndSpec.envInd`. -/
def PEnv.addInd (E : PEnv) (S : IndSpec) : PEnv := E.add S.name S.indInfo .block

theorem PEnv.addInd_env (E : PEnv) (S : IndSpec) : (E.addInd S).env = S.envInd E.env := rfl

/-- The constructor fold of `IndSpec.envCtors`, from any start. -/
def PEnv.addCtorList (S : IndSpec) (cs : List CtorSpec) (E : PEnv) : PEnv :=
  cs.foldl (fun E c => E.add c.name (S.ctorInfo c) .block) E

theorem PEnv.addCtorList_env (S : IndSpec) : ∀ (cs : List CtorSpec) (E : PEnv),
    (PEnv.addCtorList S cs E).env = cs.foldl (fun e c => e.add c.name (S.ctorInfo c)) E.env
  | [], _ => rfl
  | c :: cs, E => by
    simp only [PEnv.addCtorList, List.foldl_cons]
    exact PEnv.addCtorList_env S cs (E.add c.name (S.ctorInfo c) .block)

/-- The former and the constructors, `IndSpec.envCtors`. -/
def PEnv.addCtors (E : PEnv) (S : IndSpec) : PEnv := PEnv.addCtorList S S.ctors (E.addInd S)

theorem PEnv.addCtors_env (E : PEnv) (S : IndSpec) : (E.addCtors S).env = S.envCtors E.env :=
  PEnv.addCtorList_env S S.ctors (E.addInd S)

/-- The whole block: former, constructors, recursor (`IndSpec.install`
for a block with no nesting). -/
def PEnv.installInd (E : PEnv) (S : IndSpec) : PEnv := (E.addCtors S).add S.recName S.recInfo .block

theorem PEnv.installInd_env (E : PEnv) (S : IndSpec) (h : S.nest = none) :
    (E.installInd S).env = S.install E.env := by
  have hi : S.install E.env = (S.envCtors E.env).add S.recName S.recInfo := by
    simp only [IndSpec.install, h]
  rw [hi, ← PEnv.addCtors_env]
  rfl

end ProvedCore
