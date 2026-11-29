/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the proof slice, proof-slice 0.1.0 (2026-11-29).
-/
import ProofSlice.After
import ProofSlice.Carry
import ProofSlice.Monad
import ProofSlice.Mutual

/-!
# The inference functions, run

Each case is run through the four functions with the first equality
test (`inferA`, `inferB`, `inferMA`, `inferMB`), which must all give the
first expected answer, and through the two with congruence (`inferC`,
`inferD`), which must give the second. Prints one line per case; the
exit code is the number of failures.
-/

open Fragment ProofSlice

namespace SliceTests

def A : Expr := .const "A" []
def ty1 : Expr := .sort (.succ .zero)
def a : Expr := .const "a" []
def Bc : Expr := .const "B" []

/-- `A : Type`, `a : A`, `idA := fun x : A => x`, `B := A` (a
definition, so `b : B` needs δ to meet `A`), `g` whose type is a
β-redex that reduces to `A → A`; `F : Type → Type` with `fb : F B` and
`useF : F A → A` (needs congruence under application); `H : (A → A) → Type`
with `hb : H (fun x : B => x)` and `useH : H (fun x : A => x) → A` (needs
λ-congruence, whose rule also compares the bodies' types). -/
def env0 : Env := ⟨[
  ("A", ⟨[], ty1, .assumed⟩),
  ("a", ⟨[], A, .assumed⟩),
  ("idA", ⟨[], .pi A A, .defn (.lam A (.bvar 0))⟩),
  ("B", ⟨[], ty1, .defn A⟩),
  ("b", ⟨[], Bc, .assumed⟩),
  ("g", ⟨[], .app (.lam ty1 (.bvar 0)) (.pi A A), .assumed⟩),
  ("F", ⟨[], .pi ty1 ty1, .assumed⟩),
  ("fb", ⟨[], .app (.const "F" []) Bc, .assumed⟩),
  ("useF", ⟨[], .pi (.app (.const "F" []) A) A, .assumed⟩),
  ("H", ⟨[], .pi (.pi A A) ty1, .assumed⟩),
  ("hb", ⟨[], .app (.const "H" []) (.lam Bc (.bvar 0)), .assumed⟩),
  ("useH", ⟨[], .pi (.app (.const "H" []) (.lam A (.bvar 0))) A, .assumed⟩)
]⟩

/-- Name, term, the answer with the first equality test, the answer with congruence. -/
def sliceCases : List (String × Expr × Option Expr × Option Expr) := [
  ("sort", .sort .zero, some ty1, some ty1),
  ("const", a, some A, some A),
  ("app", .app (.const "idA" []) a, some A, some A),
  ("app-of-lambda", .app (.lam A (.bvar 0)) a, some A, some A),
  ("app-delta-in-defeq", .app (.const "idA" []) (.const "b" []), some A, some A),
  ("app-beta-in-head-type", .app (.const "g" []) a, some A, some A),
  ("pi", .pi A A, some (.sort (.imax (.succ .zero) (.succ .zero))),
    some (.sort (.imax (.succ .zero) (.succ .zero)))),
  ("lam", .lam A (.bvar 0), some (.pi A A), some (.pi A A)),
  ("let", .letE A a (.bvar 0), some A, some A),
  ("prop-identity", .lam (.sort .zero) (.lam (.bvar 0) (.bvar 0)),
    some (.pi (.sort .zero) (.pi (.bvar 0) (.bvar 1))),
    some (.pi (.sort .zero) (.pi (.bvar 0) (.bvar 1)))),
  ("app-congruence", .app (.const "useF" []) (.const "fb" []), none, some A),
  ("lam-congruence", .app (.const "useH" []) (.const "hb" []), none, some A),
  ("reject-not-a-function", .app a a, none, none),
  ("reject-argument-type", .app (.const "idA" []) (.sort .zero), none, none),
  ("reject-unbound-variable", .bvar 0, none, none),
  ("reject-unknown-constant", .const "nope" [], none, none),
  ("reject-level-count", .const "a" [.zero], none, none),
  ("reject-domain-not-a-type", .lam a (.bvar 0), none, none)
]

def main : IO UInt32 := do
  let mut fails : UInt32 := 0
  for (name, e, want, wantC) in sliceCases do
    let ra := inferA env0 50 [] e
    let rb := (inferB env0 50 [] e).map (·.1)
    let rma := SM.result (inferMA env0 50 [] e) 10000
    let rmb := (SM.result (inferMB env0 50 [] e) 10000).map (·.1)
    let rc := (inferC env0 50 [] e).map (·.1)
    let rd := inferD env0 50 [] e
    if ra == want && rb == want && rma == want && rmb == want && rc == wantC && rd == wantC then
      IO.println s!"PASS {name}"
    else
      IO.println s!"FAIL {name}: answered A {ra.isSome} B {rb.isSome} MA {rma.isSome} MB {rmb.isSome} C {rc.isSome} D {rd.isSome}; want {want.isSome}, with congruence {wantC.isSome}"
      fails := fails + 1
  -- with no budget, the monadic functions fail at the first tick
  if (SM.result (inferMA env0 50 [] (.pi A A)) 0).isNone &&
      (SM.result (inferMB env0 50 [] (.pi A A)) 0).isNone then
    IO.println "PASS budget-zero"
  else
    IO.println "FAIL budget-zero"
    fails := fails + 1
  -- with no fuel, every function answers none
  if (inferA env0 0 [] a).isNone && (inferB env0 0 [] a).isNone &&
      (inferC env0 0 [] a).isNone && (inferD env0 0 [] a).isNone then
    IO.println "PASS fuel-zero"
  else
    IO.println "FAIL fuel-zero"
    fails := fails + 1
  IO.println s!"slice tests: {sliceCases.length + 2} run, {fails} failed"
  return fails

end SliceTests

def main : IO UInt32 := SliceTests.main
