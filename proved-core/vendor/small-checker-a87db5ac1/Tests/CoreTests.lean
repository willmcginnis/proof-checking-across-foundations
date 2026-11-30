/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the small checker.
-/
import Checker

/-!
# Tests for the trusted core

Small hand-built declarations, each with the verdict the core must give
its last declaration: accepted, rejected or declined. They cover every
`Infer` rule, β, ζ and δ in comparisons, the theorem's `Prop` check,
the scope checks, `imax`, proof irrelevance, the declines (a stuck
recursor, η, structure η, the budget, the depth bound), and a term deep
enough to show the depth bound comes before the stack runs out. Exit 0
when every case gives its verdict, 1 otherwise.
-/

open Fragment
open Checker Checker.Core Checker.Check Checker.Translate

namespace CoreTests

def c (n : String) (ls : List Level := []) : Expr := .const n ls
def prop : Expr := .sort .zero
def type0 : Expr := .sort (.succ .zero)
def u : Level := .param "u"
def fc (n : String) (ty : Expr) (lps : List Name := []) : FConst := ⟨n, lps, ty⟩

def defn (n : String) (ty v : Expr) (lps : List Name := []) : FDecl := .defn (fc n ty lps) v
def thm (n : String) (ty v : Expr) (lps : List Name := []) : FDecl := .thm (fc n ty lps) v

/-- An inductive block taken as assumptions: a type former with its
parameter and index counts, its constructors with their types. -/
def block (n : String) (ty : Expr) (np ni : Nat) (ctors : List (String × Expr × Nat))
    (recs : List FRec := []) : FDecl :=
  .induct [⟨fc n ty, np, ni, ctors.map (·.1)⟩]
    (ctors.map fun (cn, cty, nf) => ⟨fc cn cty, n, np, nf⟩) recs

def piChain : Nat → Expr → Expr
  | 0, e => e
  | k + 1, e => .pi prop (piChain k e)

structure Case where
  name : String
  decls : Array FDecl
  want : String
  budget : Nat := 1000000

def verdictOf (rep : Report) : String × String :=
  match rep.lines.back? with
  | some l => match l.verdict with
    | .accepted => ("accepted", "")
    | .declined w => ("declined", w)
    | .rejected w => ("rejected", w)
    | .assumed => ("assumed", "")
  | none => ("none", "")

-- N.rec.{u} : (motive : N → Sort u) → motive N.z → (t : N) → motive t
def nRec : FRec :=
  ⟨fc "N.rec" (.pi (.pi (c "N") (.sort u)) (.pi (.app (.bvar 0) (c "N.z")) (.pi (c "N") (.app (.bvar 2) (.bvar 0))))) ["u"],
    0, 1, 1, 0, false, []⟩

def blockN : FDecl := block "N" type0 0 0 [("N.z", c "N", 0)] [nRec]
-- W : (Prop → Prop) → Prop, W.mk : (f : Prop → Prop) → W f; G : Prop → Prop with no constructors
def blockG : FDecl := block "G" (.pi prop prop) 1 0 []
def blockW : FDecl :=
  block "W" (.pi (.pi prop prop) prop) 0 1 [("W.mk", .pi (.pi prop prop) (.app (c "W") (.bvar 0)), 1)]
-- P0 : Prop with two constructors; Q0 : P0 → Prop, Q0.mk : (h : P0) → Q0 h
def blockP0 : FDecl := block "P0" prop 0 0 [("P0.a", c "P0", 0), ("P0.b", c "P0", 0)]
def blockQ0 : FDecl := block "Q0" (.pi (c "P0") prop) 0 1 [("Q0.mk", .pi (c "P0") (.app (c "Q0") (.bvar 0)), 1)]
-- D0 : Type with two constructors; E0 : D0 → Prop
def blockD0 : FDecl := block "D0" type0 0 0 [("D0.a", c "D0", 0), ("D0.b", c "D0", 0)]
def blockE0 : FDecl := block "E0" (.pi (c "D0") prop) 0 1 [("E0.mk", .pi (c "D0") (.app (c "E0") (.bvar 0)), 1)]
-- S0 : Type with one constructor and no fields; E1 : S0 → Prop
def blockS0 : FDecl := block "S0" type0 0 0 [("S0.mk", c "S0", 0)]
def blockE1 : FDecl := block "E1" (.pi (c "S0") prop) 0 1 [("E1.mk", .pi (c "S0") (.app (c "E1") (.bvar 0)), 1)]

-- E3 : (Prop → S0) → Prop and E4 : (Prop → D0) → Prop, with no constructors
def blockE3 : FDecl := block "E3" (.pi (.pi prop (c "S0")) prop) 0 1 []
def blockE4 : FDecl := block "E4" (.pi (.pi prop (c "D0")) prop) 0 1 []
-- (f g : Prop → T) → E f → E g := fun f g h => h, which needs f ≡ g
def funsEqual (T E : String) : FDecl :=
  let A := Expr.pi prop (c T)
  defn s!"d{E}" (.pi A (.pi A (.pi (.app (c E) (.bvar 1)) (.app (c E) (.bvar 1)))))
    (.lam A (.lam A (.lam (.app (c E) (.bvar 1)) (.bvar 0))))

def idType : Expr := .pi (.sort u) (.pi (.bvar 0) (.bvar 1))

def cases : List Case := [
  ⟨"id: an Infer.lam, Infer.bvar and DefEq.pi derivation",
    #[defn "id" idType (.lam (.sort u) (.lam (.bvar 0) (.bvar 0))) ["u"]], "accepted", 1000000⟩,
  ⟨"id with the wrong body",
    #[defn "id" idType (.lam (.sort u) (.lam (.bvar 0) (.bvar 1))) ["u"]], "rejected", 1000000⟩,
  ⟨"β in the declared type",
    #[defn "d" (.app (.lam type0 (.bvar 0)) prop) (.pi prop (.bvar 0))], "accepted", 1000000⟩,
  ⟨"δ in the declared type",
    #[defn "T" type0 prop, defn "v" (c "T") (.pi prop (.bvar 0))], "accepted", 1000000⟩,
  ⟨"let (Infer.letE, ζ)",
    #[defn "w" prop (.letE prop (.pi prop (.bvar 0)) (.bvar 0))], "accepted", 1000000⟩,
  ⟨"let with a wrong annotation",
    #[defn "w" prop (.letE type0 (.pi prop (.bvar 0)) (.bvar 0))], "rejected", 1000000⟩,
  ⟨"a theorem whose statement is not a proposition", #[thm "t" type0 prop], "rejected", 1000000⟩,
  ⟨"a theorem", #[thm "t" (.pi prop (.pi (.bvar 0) (.bvar 1))) (.lam prop (.lam (.bvar 0) (.bvar 0)))],
    "accepted", 1000000⟩,
  ⟨"imax in a theorem's statement",
    #[thm "t" (.pi (.sort u) (.pi prop (.pi (.bvar 0) (.bvar 1))))
      (.lam (.sort u) (.lam prop (.lam (.bvar 0) (.bvar 0)))) ["u"]], "accepted", 1000000⟩,
  ⟨"an unbound variable", #[defn "d" prop (.bvar 0)], "rejected", 1000000⟩,
  ⟨"an unknown constant", #[defn "d" prop (c "nope")], "rejected", 1000000⟩,
  ⟨"a constant at the wrong number of levels", #[defn "T" type0 prop ["u"], defn "d" type0 (c "T")],
    "rejected", 1000000⟩,
  ⟨"a name declared twice", #[defn "T" type0 prop, defn "T" type0 prop], "rejected", 1000000⟩,
  ⟨"an undeclared universe parameter", #[defn "d" (.sort (.succ u)) (.sort u)], "rejected", 1000000⟩,
  ⟨"a comparison that needs ι declines",
    #[blockN, defn "d" (Expr.mkAppN (c "N.rec" [.succ (.succ .zero)]) [.lam (c "N") type0, prop, c "N.z"])
      (.pi prop (.bvar 0))], "declined", 1000000⟩,
  ⟨"η declines",
    #[blockG, blockW, defn "d" (.app (c "W") (.lam prop (.app (c "G") (.bvar 0)))) (.app (c "W.mk") (c "G"))],
    "declined", 1000000⟩,
  ⟨"λ congruence with β in a body (DefEqLams.inner)",
    #[blockW, defn "d" (.app (c "W") (.lam prop (.bvar 0)))
      (.app (c "W.mk") (.lam prop (.app (.lam prop (.bvar 0)) (.bvar 0))))], "accepted", 1000000⟩,
  ⟨"proof irrelevance (DefEq.proofIrrel)",
    #[blockP0, blockQ0, defn "d" (.app (c "Q0") (c "P0.a")) (.app (c "Q0.mk") (c "P0.b"))],
    "accepted", 1000000⟩,
  ⟨"two different values of a data type",
    #[blockD0, blockE0, defn "d" (.app (c "E0") (c "D0.a")) (.app (c "E0.mk") (c "D0.b"))],
    "rejected", 1000000⟩,
  ⟨"structure η declines",
    #[blockS0, blockE1, defn "d" (.pi (c "S0") (.app (c "E1") (c "S0.mk")))
      (.lam (c "S0") (.app (c "E1.mk") (.bvar 0)))], "declined", 1000000⟩,
  ⟨"two functions into a one-constructor type decline (η with unit η)",
    #[blockS0, blockE3, funsEqual "S0" "E3"], "declined", 1000000⟩,
  ⟨"two functions into a two-constructor type are different",
    #[blockD0, blockE4, funsEqual "D0" "E4"], "rejected", 1000000⟩,
  ⟨"the budget runs out", #[defn "id" idType (.lam (.sort u) (.lam (.bvar 0) (.bvar 0))) ["u"]],
    "declined", 5⟩,
  ⟨"a term 1500 binders deep is checked", #[defn "d" prop (piChain 1500 (.bvar 0))], "accepted", 100000000⟩,
  ⟨"a term 5000 binders deep declines at the depth bound", #[defn "d" prop (piChain 5000 (.bvar 0))],
    "declined", 100000000⟩
]

end CoreTests

open CoreTests in
def main : IO UInt32 := do
  let mut bad := 0
  for t in cases do
    let rep := runDecls t.decls t.budget
    let (got, why) := verdictOf rep
    let ok := got == t.want
    unless ok do bad := bad + 1
    IO.println s!"CASE {if ok then "pass" else "FAIL"} {t.name}: want {t.want}, got {got}{if why.isEmpty then "" else ": " ++ why}"
  IO.println s!"core tests: {cases.length - bad} of {cases.length} pass"
  pure (if bad == 0 then 0 else 1)
