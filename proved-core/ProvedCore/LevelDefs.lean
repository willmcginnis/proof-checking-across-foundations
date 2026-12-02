/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.1.0 (2026-11-29). The procedure is the small checker's
(`checker/Checker/Level.lean` at commit a87db5ac1), copied with its names; its
soundness is proved in `LevelSound.lean`.
-/
import Fragment.Level

/-!
# Deciding `≤` and `=` between universe levels: the procedure

A level's value is a maximum of terms `p + k` and a constant, except
where `imax a b` makes the value depend on whether `b` is zero. So the
comparison splits on the parameters that occur in the second argument of
some `imax`: each is either `0`, or `p' + 1` for a fresh `p'` (named `p`
again). In every branch the zero-ness of each `imax`'s second argument is
fixed by its shape, the `imax` becomes `0` or a `max`, and the level is a
normal form `max c (p₁ + k₁) … (pₙ + kₙ)`. Two normal forms compare by
their values at all parameters zero (for the constant) and by offsets
parameter by parameter. `u ≤ v` holds when it holds in every branch;
`u = v` is `≤` both ways.

Only soundness is proved (`LevelSound.lean`): the fragment's rules use a
level verdict only positively (a premise `… = true`), so a `true` that is
always right is all the core needs.
-/

namespace ProvedCore.Level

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

/-- `le a b = true` only when `eval φ a ≤ eval φ b` for every `φ`
(`LevelSound.le_sound`). -/
def le (a b : Level) : Bool :=
  let sp := splitParams a b
  (subsets sp).all fun zs => (nf sp zs a).le (nf sp zs b)

/-- `eq a b = true` only when `eval φ a = eval φ b` for every `φ`. -/
def eq (a b : Level) : Bool := le a b && le b a

/-- Pairwise `eq` of two level lists. -/
def eqList : List Level → List Level → Bool
  | [], [] => true
  | a :: as, b :: bs => eq a b && eqList as bs
  | _, _ => false

/-! ## The comparisons with checker 0.3.2's cap (`checker/Checker/Level.lean` at 65a990d, 128-194)

0.3.2 declines a comparison that splits on more than `splitCap`
parameters: `leD`/`eqD`/`eqListD` answer `none` there, with its
condition and precedence copied here; inside the cap the answer is our
`le`/`eq` (the same Boolean: both read every branch, and a branch is
read only through `contains`). The capped Booleans `leC`/`eqC`/`eqListC`
are 0.3.2's `le`/`eq`/`eqList` (`== some true`): false above the cap.
The test of the cap comes first, so above it no branch is built. -/

/-- The most split parameters a comparison walks; above it, a decline. -/
def splitCap : Nat := 16

/-- `le a b`, or `none` when the comparison splits on more than
`splitCap` parameters. -/
def leD (a b : Level) : Option Bool :=
  if (splitParams a b).length > splitCap then none else some (le a b)

/-- `eq a b`, or `none` above the cap (0.3.2's order: `a ≤ b` first). -/
def eqD (a b : Level) : Option Bool :=
  match leD a b with
  | some true => leD b a
  | r => r

/-- Pairwise `eqD` of two level lists: `some false` when the lengths
differ or some decided pair differs, `none` when no pair is known to
differ and some pair was declined. -/
def eqListD : List Level → List Level → Option Bool
  | [], [] => some true
  | a :: as, b :: bs =>
    match eqD a b with
    | some true => eqListD as bs
    | some false => some false
    | none =>
      match eqListD as bs with
      | some false => some false
      | _ => none
  | _, _ => some false

/-- 0.3.2's Boolean `le`: false also above the cap. -/
def leC (a b : Level) : Bool :=
  match leD a b with
  | some true => true
  | _ => false

/-- 0.3.2's Boolean `eq`. -/
def eqC (a b : Level) : Bool :=
  match eqD a b with
  | some true => true
  | _ => false

/-- 0.3.2's Boolean `eqList`. -/
def eqListC (as bs : List Level) : Bool :=
  match eqListD as bs with
  | some true => true
  | _ => false

end ProvedCore.Level
