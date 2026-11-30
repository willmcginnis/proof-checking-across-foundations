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
a reject or a decline) and its position (`order`, the height lazy δ
compares).
-/

namespace ProvedCore

open Fragment

inductive Role where
  /-- An accepted definition, stored as `ConstKind.defn v`: δ unfolds it. -/
  | defn
  /-- A theorem, stored as its statement, `ConstKind.assumed`. -/
  | thm
  /-- A type former of an inductive block, a hole (`ConstKind.assumed`).
  `oneCtor` says whether the block's record lists one constructor. -/
  | blockType (oneCtor : Bool) (numParams numIndices : Nat) (ctors : List Name)
  /-- A constructor, a hole. -/
  | blockCtor (induct : Name) (numParams : Nat)
  /-- A recursor, a hole; it would fire by ι once applied to `arity`
  arguments. -/
  | blockRec (arity : Nat)
  /-- A definition whose check was declined: its type a hole, its value
  never unfolded. -/
  | declined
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

/-- A term in scope (`Expr.Scoped`, `Decl.lean`): closed, its constants
stored, its level parameters declared. What a hole needs. -/
def PEnv.scoped? (E : PEnv) (ps : List Name) (k : Nat) (T : Expr) :
    Option (PLift (Expr.Scoped E.env ps k T)) :=
  if h1 : T.closedAt k = true then
    if h2 : (T.consts.all fun c => (E.lookup c).1.isSome) = true then
      if h3 : T.lparamsIn ps = true then
        some ⟨⟨h1, fun c hc => by
          have := List.all_eq_true.mp h2 c hc
          simpa [PEnv.isSome_lookup] using this, h3⟩⟩
      else none
    else none
  else none

def distinct : List Name → Bool
  | [] => true
  | x :: xs => !xs.contains x && distinct xs

end ProvedCore
