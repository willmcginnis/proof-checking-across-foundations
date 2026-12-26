/-
SPDX-License-Identifier: MIT OR Apache-2.0
official-lean.lean 0.4.0 (2026-12-25; 0.4.0: axioms, and Lean's four quotient constants; 0.3.0: opaque constants, unsafe ones too; 0.2.1: every exception of the kernel by its name; 0.2.0: a block's constructors go in the order of its type's own list, as Lean's program for export files takes them, and a definition keeps its hints; an error is exit code 1, and the last line says that
the run came to its end): what Lean's own kernel says of an export file. A test, in Lean, of the Lean that runs it. The declarations are added
one by one to an EMPTY environment (trust level 0) through `Environment.addDeclCore`; an inductive block goes in as `Declaration.inductDecl`, so the kernel builds its own recursor.
An axiom goes in as it is written: whether it is one of Lean's own is not asked here. The first of the four quotient records has the kernel make its own four constants, and the type of each record has to be that of the kernel's constant.
Run: lean --run official-lean.lean FILE...
-/
import Lean
open Lean

structure Tab where
  names : Array Name := #[.anonymous]
  levels : Array Level := #[.zero]
  exprs : Array Expr := #[]

abbrev M := StateT Tab IO

def obj (j : Json) (k : String) : IO Json := IO.ofExcept (j.getObjVal? k)
def nat (j : Json) (k : String) : IO Nat := do IO.ofExcept (← obj j k).getNat?
def str (j : Json) (k : String) : IO String := do IO.ofExcept (← obj j k).getStr?
def arr (j : Json) (k : String) : IO (Array Json) := do IO.ofExcept (← obj j k).getArr?
def natOf (j : Json) : IO Nat := IO.ofExcept j.getNat?
def has (j : Json) (k : String) : Bool := (j.getObjVal? k).toOption.isSome

def getN (i : Nat) : M Name := do
  let some x := (← get).names[i]? | throw (IO.userError s!"name {i}")
  return x
def getL (i : Nat) : M Level := do
  let some x := (← get).levels[i]? | throw (IO.userError s!"level {i}")
  return x
def getE (i : Nat) : M Expr := do
  let some x := (← get).exprs[i]? | throw (IO.userError s!"expr {i}")
  return x
def nm (j : Json) (k : String) : M Name := do getN (← nat j k)
def ex (j : Json) (k : String) : M Expr := do getE (← nat j k)
def nms (j : Json) (k : String) : M (List Name) := do
  (← arr j k).toList.mapM fun x => do getN (← natOf x)

def pp (e : Expr) : String := toString e

def why (e : Kernel.Exception) : String :=
  match e with
  | .appTypeMismatch _ _ e f a => s!"application type mismatch: {pp e} : the function has type {pp f} but the argument has type {pp a}"
  | .declTypeMismatch _ d t => s!"declaration type mismatch: the value has type {pp t} (declaration {d.getTopLevelNames})"
  | .unknownConstant _ n => s!"unknown constant {n}"
  | .other m => s!"other: {m}"
  | .funExpected _ _ e => s!"function expected: {pp e}"
  | .typeExpected _ _ e => s!"type expected: {pp e}"
  | .alreadyDeclared _ n => s!"already declared: {n}"
  | .declHasMVars _ n _ => s!"a metavariable in {n}"
  | .declHasFVars _ n _ => s!"a free variable in {n}"
  | .letTypeMismatch _ _ n _ _ => s!"let type mismatch at {n}"
  | .exprTypeMismatch .. => "expression type mismatch"
  | .invalidProj .. => "invalid projection"
  | .thmTypeIsNotProp _ n _ => s!"the type of the theorem {n} is no proposition"
  -- no answer about the declaration
  | .deterministicTimeout => "NO VERDICT: time"
  | .excessiveMemory => "NO VERDICT: memory"
  | .deepRecursion => "NO VERDICT: depth"
  | .interrupted => "NO VERDICT: interrupted"

def readTable (j : Json) : M Bool := do
  if has j "in" then
    let n ← if has j "str" then do
        let s ← obj j "str"; pure (Name.str (← nm s "pre") (← str s "str"))
      else do let s ← obj j "num"; pure (Name.num (← nm s "pre") (← nat s "i"))
    modify fun t => { t with names := t.names.push n }; return true
  if has j "il" then
    let two (k : String) : M (Level × Level) := do
      let a ← arr j k; pure (← getL (← natOf a[0]!), ← getL (← natOf a[1]!))
    let l ← if has j "succ" then do pure (Level.succ (← getL (← nat j "succ")))
      else if has j "param" then do pure (Level.param (← nm j "param"))
      else if has j "max" then do let (a, b) ← two "max"; pure (Level.max a b)
      else do let (a, b) ← two "imax"; pure (Level.imax a b)
    modify fun t => { t with levels := t.levels.push l }; return true
  if has j "ie" then
    let e ← if has j "bvar" then do pure (Expr.bvar (← nat j "bvar"))
      else if has j "sort" then do pure (Expr.sort (← getL (← nat j "sort")))
      else if has j "const" then do
        let c ← obj j "const"
        let us ← (← arr c "us").toList.mapM fun x => do getL (← natOf x)
        pure (Expr.const (← nm c "name") us)
      else if has j "app" then do let c ← obj j "app"; pure (Expr.app (← ex c "fn") (← ex c "arg"))
      else if has j "lam" then do
        let c ← obj j "lam"; pure (Expr.lam (← nm c "name") (← ex c "type") (← ex c "body") .default)
      else if has j "forallE" then do
        let c ← obj j "forallE"; pure (Expr.forallE (← nm c "name") (← ex c "type") (← ex c "body") .default)
      else if has j "natVal" then do pure (Expr.lit (.natVal (← str j "natVal").toNat!))
      else if has j "strVal" then do pure (Expr.lit (.strVal (← str j "strVal")))
      else if has j "proj" then do
        let c ← obj j "proj"; pure (Expr.proj (← nm c "typeName") (← nat c "idx") (← ex c "struct"))
      else if has j "letE" then do
        let c ← obj j "letE"; pure (Expr.letE (← nm c "name") (← ex c "type") (← ex c "value") (← ex c "body") false)
      else throw (IO.userError s!"expression record not supported: {j.compress}")
    modify fun t => { t with exprs := t.exprs.push e }; return true
  return false

/-- One declaration; the environment is unchanged when the kernel refuses it. -/
def step (env : Environment) (j : Json) : M (Environment × Bool) := do
  let add (what : String) (d : Declaration) : M (Environment × Bool) := do
    match env.addDeclCore 0 1000 d none with
    | .ok env' => IO.println s!"  LEAN ACCEPTED {what}"; pure (env', true)
    | .error e => IO.println s!"  LEAN REJECTED {what}: {why e}"; pure (env, false)
  if has j "def" then
    let d ← obj j "def"; let n ← nm d "name"
    unless (← str d "safety") == "safe" do throw (IO.userError s!"definition {n} is not safe")
    let h ← obj d "hints"
    let hints ← match h with
      | .str "abbrev" => pure .abbrev
      | .str "opaque" => pure .opaque
      | _ => do pure (.regular (← nat h "regular").toUInt32)
    add s!"definition {n}" (.defnDecl { name := n, levelParams := ← nms d "levelParams", type := ← ex d "type", value := ← ex d "value", hints, safety := .safe })
  else if has j "thm" then
    let d ← obj j "thm"; let n ← nm d "name"
    add s!"theorem {n}" (.thmDecl { name := n, levelParams := ← nms d "levelParams", type := ← ex d "type", value := ← ex d "value" })
  else if has j "opaque" then
    let d ← obj j "opaque"; let n ← nm d "name"
    add s!"opaque constant {n}" (.opaqueDecl { name := n, levelParams := ← nms d "levelParams", type := ← ex d "type", value := ← ex d "value", isUnsafe := ← IO.ofExcept (← obj d "isUnsafe").getBool?, all := ← nms d "all" })
  else if has j "inductive" then
    let d ← obj j "inductive"
    let records ← (← arr d "ctors").toList.mapM fun c => do pure ({ name := ← nm c "name", type := ← ex c "type" } : Constructor)
    let ts ← arr d "types"; let t := ts[0]!
    let n ← nm t "name"
    unless ts.size == 1 do throw (IO.userError s!"the block {n} has {ts.size} types")
    -- in the order of the type's own list of constructors
    let ctors ← (← nms t "ctors").mapM fun c => do
      let [r] := records.filter (·.name == c) | throw (IO.userError s!"{n}: the constructor {c} has not one record")
      return r
    unless ctors.length == records.length do throw (IO.userError s!"{n}: a constructor's record that its list does not name")
    add s!"inductive block {n}" (.inductDecl (← nms t "levelParams") (← nat t "numParams") [{ name := n, type := ← ex t "type", ctors }] false)
  else if has j "axiom" then
    let d ← obj j "axiom"; let n ← nm d "name"
    add s!"axiom {n}" (.axiomDecl { name := n, levelParams := ← nms d "levelParams", type := ← ex d "type", isUnsafe := ← IO.ofExcept (← obj d "isUnsafe").getBool? })
  else if has j "quot" then
    let d ← obj j "quot"; let n ← nm d "name"
    let (env, ok) ← if (← str d "kind") == "type" then add s!"quotient constants, at {n}" .quotDecl else pure (env, true)
    let (ps, type) := (← nms d "levelParams", ← ex d "type")
    match env.find? n with
    | some (.quotInfo c) => if c.levelParams == ps && c.type == type then pure (env, ok) else IO.println s!"  LEAN REJECTED quotient constant {n}: its type is not that of Lean's own"; pure (env, false)
    | _ => IO.println s!"  LEAN REJECTED quotient constant {n}: not one of Lean's own"; pure (env, false)
  else throw (IO.userError s!"record not supported: {(j.compress.take 80)}")

def one (path : String) : M Bool := do
  let mut env ← mkEmptyEnvironment
  let mut all := true
  let mut count := 0
  for line in (← IO.FS.lines path) do
    if line.isEmpty then continue
    let j ← IO.ofExcept (Json.parse line)
    if has j "meta" then continue
    unless ← readTable j do
      let (e, ok) ← step env j
      env := e; all := all && ok; count := count + 1
  IO.println s!"  LEANFILE|{(System.FilePath.mk path).fileStem.getD path}|{if all && count > 0 then "ACCEPT" else "REJECT"}|{count} declarations"
  return all

def main (args : List String) : IO UInt32 := do
  IO.println s!"official-lean.lean 0.4.0 on Lean {Lean.versionString}"
  let mut errors := 0
  for a in args do
    IO.println s!"FILE {a}"
    try discard <| (one a).run {} catch e => IO.println s!"  ERROR {e}"; errors := errors + 1
  IO.println s!"END files {args.length}, errors {errors}"
  return if errors == 0 then 0 else 1
