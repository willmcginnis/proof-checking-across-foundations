/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the small checker.
-/
import Checker

/-!
# Tests for the level comparison

Every answer of `Checker.Level.le` and `eq` is compared with a reference
that evaluates both levels at every valuation of their parameters with
values from `0` to `B`, where `B` is the number of `succ` nodes in both
levels plus 4. (A failing comparison always has a witness that small:
one parameter at most one more than the other level's value at zero,
the rest at 0 or 1.) Three sources of pairs: hand-written cases with
their expected answers stated, pseudo-random levels, and the levels of
lean4export files given on the command line (con-leche's level
fixtures). Exit 0 when every comparison agrees, 1 otherwise.
-/

open Fragment
open Checker

namespace LevelTests

def succCount : Level → Nat
  | .zero => 0
  | .succ l => succCount l + 1
  | .max a b => succCount a + succCount b
  | .imax a b => succCount a + succCount b
  | .param _ => 0

def assignments : List Name → Nat → List (List (Name × Nat))
  | [], _ => [[]]
  | p :: ps, b =>
    let rest := assignments ps b
    (List.range (b + 1)).foldr (fun v acc => rest.map (fun r => (p, v) :: r) ++ acc) []

def evalAt (asg : List (Name × Nat)) (l : Level) : Nat :=
  Fragment.Level.eval (fun n => (asg.lookup n).getD 0) l

/-- The reference answer for `≤`, or `none` when there are too many
valuations to try. -/
def refLe (a b : Level) : Option Bool :=
  let ps := Checker.Level.dedup (Checker.Level.params a ++ Checker.Level.params b)
  let bound := succCount a + succCount b + 4
  if (bound + 1) ^ ps.length > 200000 then none
  else some ((assignments ps bound).all fun asg => decide (evalAt asg a ≤ evalAt asg b))

def refEq (a b : Level) : Option Bool := do
  pure ((← refLe a b) && (← refLe b a))

def u : Level := .param "u"
def v : Level := .param "v"
def w : Level := .param "w"
def one : Level := .succ .zero

def deepMax : Nat → Level → Level
  | 0, l => l
  | n + 1, l => deepMax n (.max l u)

/-- Hand cases: (description, is it `le` (else `eq`), left, right, expected). -/
def handCases : List (String × Bool × Level × Level × Bool) :=
  [ ("0 ≤ u", true, .zero, u, true),
    ("1 ≤ u", true, one, u, false),
    ("u ≤ max u v", true, u, .max u v, true),
    ("imax u v ≤ max u v", true, .imax u v, .max u v, true),
    ("max u v ≤ imax u v", true, .max u v, .imax u v, false),
    ("imax u 0 = 0", false, .imax u .zero, .zero, true),
    ("imax u (v+1) = max u (v+1)", false, .imax u (.succ v), .max u (.succ v), true),
    ("imax 0 u = u", false, .imax .zero u, u, true),
    ("imax u u = u", false, .imax u u, u, true),
    ("u+1 ≤ u", true, .succ u, u, false),
    ("max u u = u", false, .max u u, u, true),
    ("imax (u+1) v = max (u+1) v", false, .imax (.succ u) v, .max (.succ u) v, false),
    ("imax (u+1) v ≤ max (u+1) v", true, .imax (.succ u) v, .max (.succ u) v, true),
    ("max 1 (imax u v) = max 1 (max u v)", false, .max one (.imax u v), .max one (.max u v), false),
    ("imax u (imax v w) = imax (max u v) w", false, .imax u (.imax v w), .imax (.max u v) w, true),
    ("max (u+1) (v+1) = (max u v)+1", false, .max (.succ u) (.succ v), .succ (.max u v), true),
    ("imax u v ≤ u", true, .imax u v, u, false),
    ("imax 1 1 = 1", false, .imax one one, one, true),
    ("max 1 (imax u 1) = max 1 u", false, .max one (.imax u one), .max one u, true),
    ("imax u v ≤ imax v u", true, .imax u v, .imax v u, false),
    ("a max chain of u, 5000 deep, = u", false, deepMax 5000 u, u, true),
    ("a max chain of u, 5000 deep, ≤ v", true, deepMax 5000 u, v, false) ]

def ask (isLe : Bool) (a b : Level) : Bool := if isLe then Checker.Level.le a b else Checker.Level.eq a b

def refAsk (isLe : Bool) (a b : Level) : Option Bool := if isLe then refLe a b else refEq a b

/-- A small pseudo-random generator (a linear congruential one). -/
def nextSeed (s : Nat) : Nat := (s * 1103515245 + 12345) % 2147483648

def genLeaf (s : Nat) : Level × Nat :=
  let s1 := nextSeed s
  match (s1 / 65536) % 5 with
  | 0 => (.zero, s1)
  | 1 => (one, s1)
  | 2 => (u, s1)
  | 3 => (v, s1)
  | _ => (w, s1)

def genLevel : Nat → Nat → Level × Nat
  | 0, s => genLeaf s
  | d + 1, s =>
    let s1 := nextSeed s
    match (s1 / 65536) % 7 with
    | 0 => genLeaf s1
    | 1 => let (a, s2) := genLevel d s1; (.succ a, s2)
    | 2 | 3 => let (a, s2) := genLevel d s1; let (b, s3) := genLevel d s2; (.max a b, s3)
    | 4 | 5 => let (a, s2) := genLevel d s1; let (b, s3) := genLevel d s2; (.imax a b, s3)
    | _ => genLeaf s1

structure Tally where
  checked : Nat := 0
  failed : Nat := 0
  skipped : Nat := 0
  firstFailures : List String := []

def Tally.record (t : Tally) (desc : String) (got : Bool) (want : Option Bool) : Tally :=
  match want with
  | none => { t with skipped := t.skipped + 1 }
  | some x =>
    if got == x then { t with checked := t.checked + 1 }
    else { t with checked := t.checked + 1, failed := t.failed + 1,
                  firstFailures := if t.firstFailures.length < 10
                    then t.firstFailures ++ [s!"{desc}: got {got}, want {x}"]
                    else t.firstFailures }

def handTally : Tally := Id.run do
  let mut t : Tally := {}
  for (desc, isLe, a, b, want) in handCases do
    t := t.record (desc ++ " (stated)") (ask isLe a b) (some want)
    t := t.record (desc ++ " (reference)") (ask isLe a b) (refAsk isLe a b)
  return t

def randomTally (pairs : Nat) : Tally := Id.run do
  let mut t : Tally := {}
  let mut s := 20261129
  for i in [0:pairs] do
    let (a, s1) := genLevel 3 s
    let (b, s2) := genLevel 3 s1
    s := s2
    t := t.record s!"random pair {i} le" (Checker.Level.le a b) (refLe a b)
    t := t.record s!"random pair {i} eq" (Checker.Level.eq a b) (refEq a b)
    t := t.record s!"random pair {i} le self" (Checker.Level.le a a) (some true)
  return t

/-- The parameters `s1` to `sn`. -/
def splitNames (n : Nat) : List Level := (List.range n).map fun i => .param s!"s{i + 1}"

/-- `imax 0 (max s1 … sn)`: a level whose comparisons split on `n` parameters. -/
def capLevel (n : Nat) : Level :=
  .imax .zero ((splitNames n).foldl (fun acc l => .max acc l) .zero)

/-- `max (imax 0 s1) … (imax 0 sn)`: positive in the first branch walked
(every split parameter non-zero). -/
def firstBranchPositive (n : Nat) : Level :=
  (splitNames n).foldl (fun acc l => .max acc (.imax .zero l)) .zero

/-- The cap and the early exit: (description, the answer, the expected answer). -/
def capCases : List (String × Bool) :=
  let c16 := capLevel 16
  let c17 := capLevel 17
  [ ("16 split parameters: leD is decided", Checker.Level.leD c16 c16 == some true),
    ("16 split parameters: all 65536 branches walked when every one holds",
      Checker.Level.leVisits c16 c16 == some 65536),
    ("17 split parameters: leD declines", Checker.Level.leD c17 c17 == none),
    ("17 split parameters: eqD declines", Checker.Level.eqD c17 c17 == none),
    ("17 split parameters: le is false (sound, not complete)", Checker.Level.le c17 c17 == false),
    ("17 split parameters: eq is false", Checker.Level.eq c17 c17 == false),
    ("17 split parameters: leVisits declines", Checker.Level.leVisits c17 c17 == none),
    ("eqListD: a declined pair before an unequal one is some false",
      Checker.Level.eqListD [c17, one] [c17, .zero] == some false),
    ("eqListD: a declined pair and equal ones is none",
      Checker.Level.eqListD [one, c17] [one, c17] == none),
    ("eqListD: lengths differ", Checker.Level.eqListD [one] [one, one] == some false),
    ("early exit: the first branch fails, one branch walked of 65536",
      Checker.Level.leVisits (firstBranchPositive 16) .zero == some 1),
    ("early exit: and the answer is false",
      Checker.Level.leD (firstBranchPositive 16) .zero == some false),
    ("splitCap is 16", Checker.Level.splitCap == 16) ]

def capTally : Tally :=
  capCases.foldl (fun t (desc, ok) => t.record desc ok (some true)) {}

def sample (n : Nat) : List Nat :=
  let firsts := List.range (Nat.min n 41)
  let lasts := if n > 51 then (List.range 10).map (n - 10 + ·) else []
  firsts ++ lasts.filter (fun i => !firsts.contains i)

def fileTally (path : String) : IO (Tally × String) := do
  let bytes ← IO.FS.readBinFile path
  match Export.parseBytes bytes with
  | .error msg => pure ({}, s!"{path}: not read ({msg}); no levels tested")
  | .ok f =>
    let (names, _) := Read.nameStrings f.names
    let ls := Read.levelTerms names f.levels
    let ids := sample ls.size
    let mut t : Tally := {}
    for i in ids do
      let a := ls.getD i .zero
      t := t.record s!"{path} level {i}: 0 ≤ l" (Checker.Level.le .zero a) (some true)
      t := t.record s!"{path} level {i}: l = l" (Checker.Level.eq a a) (some true)
      t := t.record s!"{path} level {i}: l+1 ≤ l" (Checker.Level.le (.succ a) a) (some false)
      for j in ids do
        let b := ls.getD j .zero
        t := t.record s!"{path} levels {i} ≤ {j}" (Checker.Level.le a b) (refLe a b)
    pure (t, s!"{path}: {ls.size - 1} levels in the file, {ids.length} sampled")

def report (name : String) (t : Tally) : String :=
  s!"LEVEL-TESTS {name}: {t.checked - t.failed} of {t.checked} agree, {t.failed} disagree, \
    {t.skipped} skipped (too many valuations)"

end LevelTests

open LevelTests in
def main (args : List String) : IO UInt32 := do
  IO.println "level-tests 1.1.0 (released 2026-11-29)"
  let h := handTally
  IO.println (report "hand cases" h)
  let r := randomTally 3000
  IO.println (report "random pairs" r)
  let c := capTally
  IO.println (report "split cap and early exit" c)
  let mut all : Tally := {}
  for p in args do
    let (t, note) ← fileTally p
    IO.println s!"  {note}: {t.checked - t.failed} of {t.checked} agree, {t.skipped} skipped"
    all := { checked := all.checked + t.checked, failed := all.failed + t.failed,
             skipped := all.skipped + t.skipped,
             firstFailures := all.firstFailures ++ t.firstFailures }
  IO.println (report "fixture levels" all)
  for msg in h.firstFailures ++ r.firstFailures ++ c.firstFailures ++ all.firstFailures do
    IO.println s!"  FAIL {msg}"
  let failed := h.failed + r.failed + c.failed + all.failed
  IO.println s!"LEVEL-TESTS {if failed == 0 then "PASS" else "FAIL"}"
  pure (if failed == 0 then 0 else 1)
