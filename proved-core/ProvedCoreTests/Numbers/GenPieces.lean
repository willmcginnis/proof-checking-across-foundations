/-
SPDX-License-Identifier: MIT OR Apache-2.0
gen-pieces 0.1.0 (2026-12-24). Test tooling, not part of the core: writes ProvedCore/Numbers/Pieces/Stored.lean.

  cd proved-core && lake env lean --run ProvedCoreTests/Numbers/GenPieces.lean > ProvedCore/Numbers/Pieces/Stored.lean

Reads our two library texts (LeansLibrary_4_34_1.lean, LeansLibrary_4_36_0.lean) with the core's own reader, makes the
environment con-leche's rules read (`envOf`), and writes the values, types and rules of the constants below as terms.
Where Lean 4.36.0's differ from 4.34.1's, both are written, 4.36.0's with 36 at the end of the name.
-/
import ProvedCore
import ProvedCore.VerifyBytes

open Fragment ProvedCore

/-- The two marks of a comment, put together here so that no string of this file holds one. -/
def co : String := "/" ++ "-"
def cc : String := "-" ++ "/"

def lv : Level → String
  | .zero => ".zero"
  | .succ l => s!"(.succ {lv l})"
  | .max a b => s!"(.max {lv a} {lv b})"
  | .imax a b => s!"(.imax {lv a} {lv b})"
  | .param n => s!"(.param {repr n})"

/-- A term; the constants of `m` by what `m` calls them. -/
def ex (e : Expr) (m : List (Name × String) := []) : String := match e with
  | .bvar i => s!"(.bvar {i})"
  | .sort l => s!"(.sort {lv l})"
  | .const c ls => s!"(.const {(m.lookup c).getD s!"{repr c}"} [{", ".intercalate (ls.map lv)}])"
  | .app f a => s!"(.app {ex f m} {ex a m})"
  | .lam A b => s!"(.lam {ex A m} {ex b m})"
  | .pi A b => s!"(.pi {ex A m} {ex b m})"
  | .letE T v b => s!"(.letE {ex T m} {ex v m} {ex b m})"

def names (ns : List Name) : String := s!"[{", ".intercalate (ns.map fun n => s!"{repr n}")}]"

def defs : List (Name × String) := [
  ("ite", "ite"), ("dite", "dite"), ("Decidable.decide", "decide"), ("Bool.decEq", "boolDecEq"), ("Bool.beq", "boolBeq"),
  ("Bool.Internal.and.match_1", "boolAndMatch"), ("Bool.not", "boolNot"), ("Bool.and", "boolAnd"), ("Bool.or", "boolOr"),
  ("Nat.decLe", "decLe"), ("Nat.decEq.match_1", "natDecEqMatch"), ("Nat.decEq", "natDecEq"), ("instDecidableEqNat", "instDecEqNat"),
  ("Nat.div.go.match_1", "divGoMatch"), ("Nat.div.go._f", "divGoF"), ("Nat.div.go", "divGo"), ("Nat.div", "div"),
  ("Nat.mod.match_1", "modMatch"), ("Nat.modCore.go._f", "modGoF"), ("Nat.modCore.go", "modGo"), ("Nat.modCore", "modCore"), ("Nat.mod", "mod"),
  ("PSigma.casesOn", "psigmaCases"), ("WellFounded.Nat.fix.go", "fixGo"), ("WellFounded.Nat.eager", "eager"), ("WellFounded.Nat.fix", "fix"),
  ("Nat.gcd._unary", "gcdUnary"), ("Nat.gcd", "gcd"),
  ("Nat.shiftLeft.match_1", "shiftMatch"), ("Nat.shiftLeft._f", "shiftLeftF"), ("Nat.shiftLeft", "shiftLeft"),
  ("Nat.shiftRight._f", "shiftRightF"), ("Nat.shiftRight", "shiftRight"),
  ("Nat.bitwise._unary", "bitwiseUnary"), ("Nat.bitwise", "bitwise"), ("Nat.land", "land"), ("Nat.lor", "lor"), ("Nat.xor", "xor"),
  ("BEq.beq", "beqBeq"), ("bne", "bne"), ("instBEqOfDecidableEq", "instBEqDec")]

/-- What `Numbers/Stored.lean` holds already, of 4.34.1: only what 4.36.0 has otherwise is written. -/
def already : List Name := ["dite", "Bool.decEq", "Nat.decLe", "Decidable"]

def inds : List (Name × String) := [("Decidable", "dec"), ("PSigma", "psigma"), ("BEq", "beqC")]

/-- The lines of a constant in an environment: (what it is called without its version, text). -/
def defText (env : Env) (c : Name) (s : String) : Option (String → String) := do
  let ci ← env.find? c
  let v ← ci.value?
  pure fun suf => s!"{co}- `{c}`: its level parameters and its value. {cc}\ndef {s}{suf}Ps : List Name := {names ci.lparams}\ndef {s}{suf}V : Expr :=\n  {ex v}\n"

def indText (env : Env) (c : Name) (s : String) : Option (String → String) := do
  let ci ← env.find? c
  let .induct _ _ cs S := ci.kind | none
  let cts ← cs.mapM fun k => do pure (k, (← env.find? k).type)
  let r ← env.find? (c ++ ".rec")
  let .recursor _ _ _ _ rules := r.kind | none
  pure fun suf => "\n".intercalate ([
    s!"{co}- The family `{c}`. {cc}\ndef {s}{suf}IPs : List Name := {names ci.lparams}\ndef {s}{suf}Sort : Level := {lv S.sort}"] ++
    (cts.zipIdx.map fun ((k, t), i) => s!"{co}- The type of `{k}`. {cc}\ndef {s}{suf}C{i}T : Expr := {ex t}") ++
    [s!"{co}- The recursor of `{c}`: level parameters, type, right-hand sides. {cc}\ndef {s}{suf}RPs : List Name := {names r.lparams}\ndef {s}{suf}RT : Expr := {ex r.type}"] ++
    (rules.zipIdx.map fun (rl, i) => s!"def {s}{suf}R{i} : Expr := {ex rl.rhs}") ++ [""])

def emit (c : Name) (a b : Option (String → String)) : IO Unit := do
  match a, b with
  | some a, some b =>
    if !already.contains c then IO.println (a "")
    if a "" != b "" then IO.println (co ++ " Lean 4.36.0's, which differs. " ++ cc ++ "\n" ++ b "36")
  | some a, none => if !already.contains c then IO.println (a ""); IO.println s!"-- (`{c}` is not made use of by Lean 4.36.0's library.)\n"
  | none, some b => IO.println (co ++ " In Lean 4.36.0's library alone. " ++ cc ++ "\n" ++ b "36")
  | none, none => throw (.userError s!"no {c}")

/-! ## `+ - * / %` on `Nat`: five pairs of classes, alike but for their names -/

/-- The fields of `OpNames` (Stored.lean), and the names of each pair. -/
def fields : List String := ["N.hC", "N.hMk", "N.hRec", "N.hOp", "N.oC", "N.oMk", "N.oRec", "N.oOp", "N.hInst", "N.oInst", "N.nat"]
def ops : List (List Name) := [
  ["HAdd", "HAdd.mk", "HAdd.rec", "HAdd.hAdd", "Add", "Add.mk", "Add.rec", "Add.add", "instHAdd", "instAddNat", "Nat.add"],
  ["HSub", "HSub.mk", "HSub.rec", "HSub.hSub", "Sub", "Sub.mk", "Sub.rec", "Sub.sub", "instHSub", "instSubNat", "Nat.sub"],
  ["HMul", "HMul.mk", "HMul.rec", "HMul.hMul", "Mul", "Mul.mk", "Mul.rec", "Mul.mul", "instHMul", "instMulNat", "Nat.mul"],
  ["HDiv", "HDiv.mk", "HDiv.rec", "HDiv.hDiv", "Div", "Div.mk", "Div.rec", "Div.div", "instHDiv", "Nat.instDiv", "Nat.div"],
  ["HMod", "HMod.mk", "HMod.rec", "HMod.hMod", "Mod", "Mod.mk", "Mod.rec", "Mod.mod", "instHMod", "Nat.instMod", "Nat.mod"]]

/-- The constants of one pair, its own names replaced by the fields. -/
def opText (env : Env) (ns : List Name) : Option String := do
  let m := ns.zip fields
  let [hC, hMk, hRec, hOp, oC, oMk, oRec, oOp, hInst, oInst, _] := ns | none
  let ind (c mk rc : Name) (s : String) : Option String := do
    let i ← env.find? c
    let .induct _ _ _ S := i.kind | none
    let k ← env.find? mk
    let r ← env.find? rc
    let .recursor _ _ _ _ [rl] := r.kind | none
    pure s!"def {s}IPs : List Name := {names i.lparams}
def {s}Sort : Level := {lv S.sort}
def {s}C0T (N : OpNames) : Expr := {ex k.type m}
def {s}RPs : List Name := {names r.lparams}
def {s}RT (N : OpNames) : Expr := {ex r.type m}
def {s}R0 (N : OpNames) : Expr := {ex rl.rhs m}
"
  let d (c : Name) (s : String) : Option String := do
    let i ← env.find? c
    let v ← i.value?
    pure s!"def {s}Ps : List Name := {names i.lparams}
def {s}V (N : OpNames) : Expr :=
  {ex v m}
"
  pure (String.join [← ind hC hMk hRec "hOpC", ← ind oC oMk oRec "oOpC", ← d hOp "hOp", ← d oOp "oOp", ← d hInst "hInst", ← d oInst "oInst"])

def envOfText (t : String) : IO Env := do
  match readLibrary (fun b p => ExportFile.fileOf b p) t with
  | some ⟨own, _⟩ => pure (envOf own)
  | none => throw (.userError "a library text could not be read")

def main : IO Unit := do
  let e34 ← envOfText leansLibrary_4_34_1
  let e36 ← envOfText leansLibrary_4_36_0
  IO.println (co ++ "
SPDX-License-Identifier: Apache-2.0
(Apache-2.0 only: definitions of the libraries of Lean 4.34.1 and Lean 4.36.0, Apache-2.0, as LeansLibrary_4_34_1.lean and
LeansLibrary_4_36_0.lean hold them; the authors are named there.)
GENERATED by ProvedCoreTests/Numbers/GenPieces.lean; do not edit by hand.
" ++ cc ++ "
import Fragment.Rules

" ++ co ++ "! # The stored constants that the theorems on div, mod, gcd, the shifts and the bitwise operations read, beside Numbers/Stored.lean

A constant with no 36 at the end of its name is Lean 4.34.1's. Where Lean 4.36.0 has another term under that name, it is
written too, with 36 at the end; where it has none, that is said. For the rest the two versions have the same term. " ++ cc ++ "

namespace ProvedCore.Numbers

open Fragment
")
  let texts := ops.flatMap fun ns => [opText e34 ns, opText e36 ns]
  let some (some t) := texts.head? | throw (.userError "no HAdd")
  unless texts.all (· == some t) do throw (.userError "the five pairs of classes are not alike")
  IO.println s!"{co}! ## `+ - * / %` on `Nat`: five pairs of classes, alike but for their names, and in both versions {cc}

{co}- The names that belong to one operation: `HDiv`, `HDiv.mk`, `HDiv.rec`, `HDiv.hDiv`, `Div`, `Div.mk`, `Div.rec`, `Div.div`,
`instHDiv`, `Nat.instDiv`, `Nat.div`. {cc}
structure OpNames where
  hC : Name
  hMk : Name
  hRec : Name
  hOp : Name
  oC : Name
  oMk : Name
  oRec : Name
  oOp : Name
  hInst : Name
  oInst : Name
  nat : Name
"
  for (ns, s) in ops.zip ["addN", "subN", "mulN", "divN", "modN"] do
    IO.println s!"def {s} : OpNames := ⟨{", ".intercalate (ns.map fun n => s!"{repr n}")}⟩"
  IO.println s!"\n{t}"
  for (c, s) in defs do emit c (defText e34 c s) (defText e36 c s)
  for (c, s) in inds do emit c (indText e34 c s) (indText e36 c s)
  IO.println "end ProvedCore.Numbers"
