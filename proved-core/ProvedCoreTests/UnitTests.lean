/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.2.0 (2026-11-29). Test tooling, not part of the core.
-/
import Checker.Level
import ProvedCore

/-!
# Unit tests

1. The level procedure is the small checker's: on hand-written and
   pseudo-random pairs our `le`/`eq` give the vendored `Checker.Level`'s
   answers, and every `true` is confirmed by evaluating both levels at
   every small valuation.
2. The budgeted term operations compute the fragment's functions.
3. Declaration lists through `run`, the proof slice's cases: three that
   must be accepted, six that must be rejected, a block stored as holes.
4. An inductive block with no members (the reader allows one): it is
   stored as assumed but gives no report line, and the exit code must
   still be 2, never 0.

Exit code: the number of failures.
-/

open Fragment

namespace UnitTests

def u : Level := .param "u"
def v : Level := .param "v"
def w : Level := .param "w"
def one : Level := .succ .zero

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

/-- `eval φ a ≤ eval φ b` at every valuation of u, v, w in `0..5`. -/
def bruteLe (a b : Level) : Bool := Id.run do
  for x in List.range 6 do
    for y in List.range 6 do
      for z in List.range 6 do
        let φ : Name → Nat := fun n => if n == "u" then x else if n == "v" then y else if n == "w" then z else 0
        if Level.eval φ a > Level.eval φ b then return false
  return true

def handPairs : List (Level × Level) :=
  [(.zero, u), (one, u), (u, .max u v), (.imax u v, .max u v), (.max u v, .imax u v),
   (.imax u .zero, .zero), (.imax u (.succ v), .max u (.succ v)), (.imax .zero u, u),
   (.imax u u, u), (.succ u, u), (.max u u, u), (.imax (.succ u) v, .max (.succ u) v),
   (.max one (.imax u v), .max one (.max u v)), (.imax u (.imax v w), .imax (.max u v) w),
   (.max (.succ u) (.succ v), .succ (.max u v)), (.imax u v, u), (.imax one one, one),
   (.max one (.imax u one), .max one u), (.imax u v, .imax v u)]

def levelFailures : List String := Id.run do
  let mut fails : List String := []
  let mut s := 20261129
  let mut pairs := handPairs
  for _ in [0:2000] do
    let (a, s1) := genLevel 3 s
    let (b, s2) := genLevel 3 s1
    s := s2
    pairs := pairs ++ [(a, b)]
  for (a, b) in pairs do
    let mine := ProvedCore.Level.le a b
    if mine != Checker.Level.le a b then fails := fails ++ [s!"le differs from the small checker's on {repr a} {repr b}"]
    if ProvedCore.Level.eq a b != Checker.Level.eq a b then fails := fails ++ [s!"eq differs on {repr a} {repr b}"]
    if mine && !bruteLe a b then fails := fails ++ [s!"le says true, a valuation says no: {repr a} {repr b}"]
  return fails

def ok {α : Type} (x : ProvedCore.CM α) : Option α :=
  match ProvedCore.runCM 1000000 x with
  | .ok a => some a
  | .error _ => none

def termSamples : List Expr :=
  [.bvar 0, .bvar 3, .app (.bvar 1) (.lam (.sort .zero) (.bvar 0)),
   .pi (.bvar 0) (.letE (.bvar 1) (.bvar 0) (.app (.bvar 2) (.const "c" [u]))),
   .lam (.sort (.max u v)) (.pi (.bvar 0) (.bvar 2))]

def termFailures : List String := Id.run do
  let mut fails : List String := []
  let a : Expr := .app (.const "f" [u]) (.bvar 0)
  for e in termSamples do
    for k in [0, 1, 2] do
      if (ok (ProvedCore.liftN 2 e k)).map (·.1) != some (e.liftN 2 k) then fails := fails ++ ["liftN"]
      if (ok (ProvedCore.instGo a ProvedCore.termDepth e k)).map (·.1) != some (e.inst a k) then fails := fails ++ ["inst"]
    if (ok (ProvedCore.instL ["u", "v"] [one, .zero] e)).map (·.1) != some (e.instL ["u", "v"] [one, .zero]) then
      fails := fails ++ ["instL"]
  return fails

/-! ## Declarations -/

def fc (n : Name) (lps : List Name) (T : Expr) : Checker.Translate.FConst := ⟨n, lps, T⟩

def T0 : Checker.Translate.FDecl := .defn (fc "T0" [] (.sort (.succ .zero))) (.sort .zero)
def pidTy : Expr := .pi (.sort .zero) (.pi (.bvar 0) (.bvar 1))
def pid : Checker.Translate.FDecl := .thm (fc "pid" [] pidTy) (.lam (.sort .zero) (.lam (.bvar 0) (.bvar 0)))
def k : Checker.Translate.FDecl := .defn (fc "k" [] (.const "T0" [])) (.pi (.sort .zero) (.bvar 0))
/-- `B : Prop` with one constructor `B.mk : B` and a recursor, stored as holes. -/
def blk : Checker.Translate.FDecl :=
  .induct [⟨fc "B" [] (.sort .zero), 0, 0, ["B.mk"]⟩] [⟨fc "B.mk" [] (.const "B" []), "B", 0, 0⟩]
    [⟨fc "B.rec" [] (.pi (.pi (.const "B" []) (.sort .zero)) (.pi (.app (.bvar 0) (.const "B.mk" []))
      (.pi (.const "B" []) (.app (.bvar 2) (.bvar 0))))), 0, 1, 1, 0, false, []⟩]
def useB : Checker.Translate.FDecl := .thm (fc "useB" [] (.const "B" [])) (.const "B.mk" [])

/-- (name, declarations, expected exit code of the summary) -/
def declCases : List (String × List Checker.Translate.FDecl × UInt32) := [
  ("accept-three", [T0, pid, k], 0),
  ("reject-duplicate-name", [T0, T0], 1),
  ("reject-theorem-not-a-proposition", [.thm (fc "np" [] (.sort .zero)) (.pi (.sort .zero) (.bvar 0))], 1),
  ("reject-value-of-wrong-type", [T0, .defn (fc "w" [] (.const "T0" [])) (.sort .zero)], 1),
  ("reject-undeclared-level-parameter", [.defn (fc "lp" [] (.sort (.succ (.param "u")))) (.sort (.param "u"))], 1),
  ("reject-use-before-declaration", [k, T0], 1),
  ("reject-unbound-variable", [.defn (fc "ub" [] (.sort (.succ .zero))) (.bvar 0)], 1),
  ("block-as-holes-then-theorem", [blk, useB], 2)
]

def declFailures : List String := Id.run do
  let mut fails : List String := []
  for (name, ds, want) in declCases do
    let got := (ProvedCore.summarize (ProvedCore.run ds 1000000) false).code
    if got != want then fails := fails ++ [s!"{name}: exit {got}, want {want}"]
  let st := ProvedCore.run [blk, useB] 1000000
  if st.fragDecls.length != 4 then fails := fails ++ [s!"block-as-holes: {st.fragDecls.length} fragment declarations, want 4"]
  return fails

/-- An empty inductive block between two accepted declarations: exit 2. -/
def emptyBlockFailures : List String :=
  let got := (ProvedCore.summarize (ProvedCore.run [T0, .induct [] [] [], pid] 1000000) false).code
  if got != 2 then [s!"empty-block: exit {got}, want 2"] else []

end UnitTests

open UnitTests in
def main : IO UInt32 := do
  IO.println "proved-core-tests 0.2.0 (released 2026-11-29)"
  let groups := [("levels", levelFailures), ("terms", termFailures), ("declarations", declFailures),
    ("empty-block", emptyBlockFailures)]
  let mut n : UInt32 := 0
  for (g, fs) in groups do
    IO.println s!"{g}: {fs.length} failures"
    for f in fs.take 10 do IO.println s!"  FAIL {f}"
    n := n + fs.length.toUInt32
  IO.println s!"unit tests: {if n == 0 then "PASS" else "FAIL"} ({n} failures)"
  return n
