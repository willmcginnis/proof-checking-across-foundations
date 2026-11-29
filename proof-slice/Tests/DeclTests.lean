/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the proof slice, proof-slice 0.1.0 (2026-11-29).
-/
import ProofSlice.Decls

/-!
# The declaration check, run

`good` is three declarations `checkAll` must accept: `T0 : Type := Prop`,
the theorem `∀ p : Prop, p → p` with its proof, and `k : T0 := ∀ p : Prop, p`
(which needs δ on `T0` and a level comparison, `imax 1 0` against `0`).
The others must be refused. Exit code: the number of failures.
-/

open Fragment ProofSlice

namespace DeclTests

def T0 : Decl := .defn "T0" ⟨[], .sort (.succ .zero), .defn (.sort .zero)⟩
def pidTy : Expr := .pi (.sort .zero) (.pi (.bvar 0) (.bvar 1))
def pid : Decl := .thm "pid" ⟨[], pidTy, .assumed⟩ (.lam (.sort .zero) (.lam (.bvar 0) (.bvar 0)))
def k : Decl := .defn "k" ⟨[], .const "T0" [], .defn (.pi (.sort .zero) (.bvar 0))⟩

def declCases : List (String × List Decl × Bool) := [
  ("accept-three", [T0, pid, k], true),
  ("reject-duplicate-name", [T0, T0], false),
  ("reject-theorem-not-a-proposition",
    [.thm "np" ⟨[], .sort .zero, .assumed⟩ (.pi (.sort .zero) (.bvar 0))], false),
  ("reject-value-of-wrong-type", [T0, .defn "w" ⟨[], .const "T0" [], .defn (.sort .zero)⟩], false),
  ("reject-undeclared-level-parameter",
    [.defn "lp" ⟨[], .sort (.succ (.param "u")), .defn (.sort (.param "u"))⟩], false),
  ("reject-theorem-not-stored-as-assumption", [.thm "t" ⟨[], pidTy, .defn (.sort .zero)⟩
    (.lam (.sort .zero) (.lam (.bvar 0) (.bvar 0)))], false),
  ("reject-use-before-declaration", [k, T0], false)
]

def main : IO UInt32 := do
  let mut fails : UInt32 := 0
  for (name, ds, want) in declCases do
    if checkAll 50 Env.empty ds == want then
      IO.println s!"PASS {name}"
    else
      IO.println s!"FAIL {name}: checkAll gave {!want}, want {want}"
      fails := fails + 1
  IO.println s!"decl tests: {declCases.length} run, {fails} failed"
  return fails

end DeclTests

def main : IO UInt32 := DeclTests.main
