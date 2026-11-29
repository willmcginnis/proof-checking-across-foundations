/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the small checker.
-/
import Fragment.Level

/-!
# Deciding `≤` and `=` between universe levels

The fragment (`whitepaper/Fragment/Level.lean` in con-leche) leaves level
comparison as an interface, `LevelOracle`: two Boolean functions that
must be sound and complete for `Level.eval` at every valuation of the
parameters. These are our functions for it. The proof that they meet
the interface is not written yet; nothing here assumes it.

**The method.** A level's value is a maximum of terms `p + k` and a
constant, except where `imax a b` makes the value depend on whether `b`
is zero. So the comparison splits on the parameters that occur in the
second argument of some `imax`: each is either `0`, or `p' + 1` for a
fresh `p'` ranging over all numbers (named `p` again). In every branch
the zero-ness of each `imax`'s second argument is then fixed by its
shape, the `imax` becomes `0` or a `max`, and the level is a normal
form `max c (p₁ + k₁) … (pₙ + kₙ)`. Two normal forms compare by their
values at all parameters zero (for the constant) and by offsets
parameter by parameter (each term must be matched by a term of the same
parameter with an offset at least as large). `u ≤ v` holds when it holds
in every branch; `u = v` is `≤` both ways.

The split is exponential in the number of parameters under `imax`
second arguments (none in most declarations, at most three in the first
subject). `splitParams` lets a caller see that number first.
-/

namespace Checker.Level

open Fragment

def dedup : List Name → List Name
  | [] => []
  | x :: xs => if xs.contains x then dedup xs else x :: dedup xs

def addName (acc : List Name) (n : Name) : List Name :=
  if acc.contains n then acc else acc ++ [n]

/-- `acc` followed by the parameters of a level not already in it, each once. -/
def paramsInto : List Name → Level → List Name
  | acc, .zero => acc
  | acc, .succ l => paramsInto acc l
  | acc, .max a b => paramsInto (paramsInto acc a) b
  | acc, .imax a b => paramsInto (paramsInto acc a) b
  | acc, .param n => addName acc n

/-- Every parameter of a level, each once. -/
def params (l : Level) : List Name := paramsInto [] l

/-- `acc` followed by the parameters that occur in the second argument
of some `imax` and are not already in it. -/
def imaxParamsInto : List Name → Level → List Name
  | acc, .zero => acc
  | acc, .succ l => imaxParamsInto acc l
  | acc, .max a b => imaxParamsInto (imaxParamsInto acc a) b
  | acc, .imax a b => paramsInto (imaxParamsInto acc a) b
  | acc, .param _ => acc

/-- The parameters the comparison of `a` and `b` splits on, each once. -/
def splitParams (a b : Level) : List Name := imaxParamsInto (imaxParamsInto [] a) b

/-- Every subset of a list (as the list of its members). -/
def subsets : List Name → List (List Name)
  | [] => [[]]
  | x :: xs => let r := subsets xs; r ++ r.map (x :: ·)

/-- A level in normal form: `max const (p + k) …`, one term per
parameter. -/
structure NF where
  const : Nat
  terms : List (Name × Nat)
  deriving Repr, Inhabited

def NF.insertTerm : List (Name × Nat) → Name × Nat → List (Name × Nat)
  | [], t => [t]
  | (q, j) :: rest, (p, k) =>
    if q == p then (q, Nat.max j k) :: rest else (q, j) :: NF.insertTerm rest (p, k)

def NF.max (a b : NF) : NF :=
  ⟨Nat.max a.const b.const, b.terms.foldl NF.insertTerm a.terms⟩

def NF.succ (a : NF) : NF :=
  ⟨a.const + 1, a.terms.map fun (p, k) => (p, k + 1)⟩

def NF.zero : NF := ⟨0, []⟩

/-- The value at every parameter zero. -/
def NF.atZero (a : NF) : Nat :=
  a.terms.foldl (fun m t => Nat.max m t.2) a.const

/-- Is the level zero in the branch where exactly the parameters `zs`
are zero? Called only on levels all of whose parameters were split on. -/
def isZeroIn (zs : List Name) : Level → Bool
  | .zero => true
  | .succ _ => false
  | .max a b => isZeroIn zs a && isZeroIn zs b
  | .imax _ b => isZeroIn zs b
  | .param p => zs.contains p

/-- The normal form in the branch where the split parameters `sp`
not in `zs` are read as `p + 1`, those in `zs` as `0`, and the others
as themselves. -/
def nf (sp zs : List Name) : Level → NF
  | .zero => NF.zero
  | .succ l => (nf sp zs l).succ
  | .max a b => (nf sp zs a).max (nf sp zs b)
  | .imax a b => if isZeroIn zs b then NF.zero else (nf sp zs a).max (nf sp zs b)
  | .param p =>
    if zs.contains p then NF.zero
    else if sp.contains p then ⟨1, [(p, 1)]⟩
    else ⟨0, [(p, 0)]⟩

/-- `a ≤ b` between normal forms, for all values of their parameters. -/
def NF.le (a b : NF) : Bool :=
  decide (a.const ≤ b.atZero) &&
    a.terms.all fun (p, k) =>
      match b.terms.lookup p with
      | some k' => decide (k ≤ k')
      | none => false

/-- The branches of a comparison and the normal forms of one level in
each. -/
def normalForms (sp : List Name) (l : Level) : List (List Name × NF) :=
  (subsets sp).map fun zs => (zs, nf sp zs l)

/-- `le a b = true` exactly when `eval φ a ≤ eval φ b` for every `φ`. -/
def le (a b : Level) : Bool :=
  let sp := splitParams a b
  (subsets sp).all fun zs => (nf sp zs a).le (nf sp zs b)

/-- `eq a b = true` exactly when `eval φ a = eval φ b` for every `φ`. -/
def eq (a b : Level) : Bool := le a b && le b a

/-- Pairwise `eq` of two level lists. -/
def eqList : List Level → List Level → Bool
  | [], [] => true
  | a :: as, b :: bs => eq a b && eqList as bs
  | _, _ => false

end Checker.Level
