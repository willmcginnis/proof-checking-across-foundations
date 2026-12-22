/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the small checker.
-/
import Std.Data.HashMap
import Std.Data.HashSet
import Fragment.Syntax
import Checker.Export
import Checker.NatLit

/-!
# From the stream's tables to the fragment's terms

Names become the fragment's `Name` (a string), levels its `Level`,
expressions its `Expr`. The fragment's terms keep no binder names, no
binder kinds and no projection former. A projection node is not turned
into a term here; `Translate.lean` rewrites it, and every node above one
is left for that pass too (`hasProj`). A Nat literal is read as the term
`NatLit.natLitTerm` builds (0.4.0); a literal above 256 needs `Nat.add`
and `Nat.mul` declared before the declaration that reaches it
(`largeLitGuard`, run before the rewrite), and (0.4.1) a file with any
Nat literal is read only when its `Nat` and the Nat operations of the
pinned list (`NatArith.natOpNames`) it declares, with the declarations they use, are the pinned
definitions (`NatArith.lean`, checked after the rewrite). String literals
are still declined at the front door.

A name's string is its components joined by `.`, a numeric component
written in decimal, a string component wrapped in `«»` when it is
empty, starts with a digit, or holds `.`, `«` or `»`. That rendering is
not injective on every possible input, so `nameStrings` also returns
the first two distinct names that render alike, if any: the caller
declines such a file.
-/

namespace Checker.Read

open Checker.Export

def isSimpleComponent (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: _ => !c.isDigit && s.toList.all fun d => d != '.' && d != '«' && d != '»'

def componentString (s : String) : String :=
  if isSimpleComponent s then s else "«" ++ s ++ "»"

/-- An injective key for a name's structure: each component with its
kind and length. -/
def keyStep (pre : String) : NameEnt → String
  | .anon => ""
  | .str _ s => pre ++ "s" ++ toString s.length ++ ":" ++ s
  | .num _ n => pre ++ "n" ++ toString n ++ ";"

def preOf : NameEnt → Nat
  | .anon => 0
  | .str p _ => p
  | .num p _ => p

/-- The rendered string of every name, and a collision if one exists. -/
def nameStrings (names : Array NameEnt) : Array String × Option (String × String × String) :=
  Id.run do
    let mut strs : Array String := #[]
    let mut keys : Array String := #[]
    let mut seen : Std.HashMap String String := {}
    let mut clash : Option (String × String × String) := none
    for e in names do
      let p := preOf e
      let ps := strs.getD p ""
      let pk := keys.getD p ""
      let s := match e with
        | .anon => ""
        | .str _ c => if ps == "" then componentString c else ps ++ "." ++ componentString c
        | .num _ n => if ps == "" then toString n else ps ++ "." ++ toString n
      let k := keyStep pk e
      match seen[s]? with
      | some k0 => if k0 != k && clash.isNone then clash := some (s, k0, k)
      | none => seen := seen.insert s k
      strs := strs.push s
      keys := keys.push k
    return (strs, clash)

/-- The fragment's level for every level-table entry. -/
def levelTerms (names : Array String) (levels : Array LevelEnt) : Array Fragment.Level :=
  levels.foldl (fun (acc : Array Fragment.Level) e =>
    let l : Fragment.Level := match e with
      | .zero => .zero
      | .succ u => .succ (acc.getD u .zero)
      | .max a b => .max (acc.getD a .zero) (acc.getD b .zero)
      | .imax a b => .imax (acc.getD a .zero) (acc.getD b .zero)
      | .param n => .param (names.getD n "")
    acc.push l) #[]

/-- Does an expression node lie above a projection? Children have
smaller indices than their parents, so one pass in order suffices. -/
def hasProj (exprs : Array ExprEnt) : Array Bool :=
  exprs.foldl (fun (acc : Array Bool) e =>
    let h := match e with
      | .proj .. => true
      | .app f a => acc.getD f false || acc.getD a false
      | .lam _ _ t b => acc.getD t false || acc.getD b false
      | .forallE _ _ t b => acc.getD t false || acc.getD b false
      | .letE _ _ t v b => acc.getD t false || acc.getD v false || acc.getD b false
      | _ => false
    acc.push h) #[]

/-- The fragment's term for every node that lies above no projection
(`none` for the others, and for string literals, which the front door
has already declined). A Nat literal is `NatLit.natLitTerm n` (0.4.0).
The terms share their subterms as the table does. -/
def exprTerms (names : Array String) (levels : Array Fragment.Level) (exprs : Array ExprEnt)
    (proj : Array Bool) : Array (Option Fragment.Expr) :=
  let lv (i : Nat) : Fragment.Level := levels.getD i .zero
  let get (acc : Array (Option Fragment.Expr)) (i : Nat) : Option Fragment.Expr := acc.getD i none
  exprs.foldl (fun (acc : Array (Option Fragment.Expr)) e =>
    let t : Option Fragment.Expr :=
      if proj.getD acc.size false then none
      else match e with
        | .bvar k => some (.bvar k)
        | .sort u => some (.sort (lv u))
        | .const n us => some (.const (names.getD n "") (us.map lv))
        | .app f a => do pure (.app (← get acc f) (← get acc a))
        | .lam _ _ t b => do pure (.lam (← get acc t) (← get acc b))
        | .forallE _ _ t b => do pure (.pi (← get acc t) (← get acc b))
        | .letE _ _ t v b => do pure (.letE (← get acc t) (← get acc v) (← get acc b))
        | .natVal n => some (NatLit.natLitTerm n)
        | _ => none
    acc.push t) #[]

/-! ## The large-literal guard (0.4.0) -/

/-- Does an expression node reach (is, or has below it) a Nat literal
above `NatLit.natLitSmall`? Children have smaller indices than their
parents, so one pass in order suffices. -/
def reachesLargeLit (exprs : Array ExprEnt) : Array Bool :=
  exprs.foldl (fun (acc : Array Bool) e =>
    let h := match e with
      | .natVal n => decide (NatLit.natLitSmall < n)
      | .app f a => acc.getD f false || acc.getD a false
      | .lam _ _ t b => acc.getD t false || acc.getD b false
      | .forallE _ _ t b => acc.getD t false || acc.getD b false
      | .letE _ _ t v b => acc.getD t false || acc.getD v false || acc.getD b false
      | .proj _ _ s => acc.getD s false
      | _ => false
    acc.push h) #[]

/-- A declaration record's root expressions: a definition's or theorem's
type and value; a block's type formers', constructors' and recursors'
types and its rules' right-hand sides. -/
def rootExprs : DeclEnt → List Nat
  | .defnD cv v .. => [cv.type, v]
  | .thmD cv v _ => [cv.type, v]
  | .opaqueD cv v .. => [cv.type, v]
  | .axiomD cv _ => [cv.type]
  | .quotD cv _ => [cv.type]
  | .indD b =>
    b.types.map (·.cv.type) ++ b.ctors.map (·.cv.type) ++ b.recs.map (·.cv.type) ++
      b.recs.foldr (fun r acc => r.rules.map (·.rhs) ++ acc) []

/-- The names a declaration record declares (its name; a block's type
formers, constructors and recursors), as name-table indices. -/
def declaredNames : DeclEnt → List Nat
  | .defnD cv .. => [cv.name]
  | .thmD cv .. => [cv.name]
  | .opaqueD cv .. => [cv.name]
  | .axiomD cv _ => [cv.name]
  | .quotD cv _ => [cv.name]
  | .indD b => b.types.map (·.cv.name) ++ b.ctors.map (·.cv.name) ++ b.recs.map (·.cv.name)

/-- The record's name in the guard's message: its own, or a block's first
type former's (proved-core 0.5.0's `Reader.recordName`, the same strings). -/
def recordName (names : Array String) : DeclEnt → String
  | .indD b => match b.types with
    | t :: _ => names.getD t.cv.name ""
    | [] => "an inductive block with no type former"
  | d => match declaredNames d with
    | n :: _ => names.getD n ""
    | [] => ""

/-- **The large-literal guard**: in file order, the first declaration
record whose root expressions reach a Nat literal above 256 while
`Nat.add` or `Nat.mul` is not declared by an earlier record; the line the
file is declined with (exit 2), or `none`. Runs after the front door and
the name-clash check, before the rewrite. -/
def largeLitGuard (f : File) (names : Array String) : Option String := Id.run do
  let big := reachesLargeLit f.exprs
  let mut declared : Std.HashSet String := {}
  for (d, _) in f.decls do
    if (rootExprs d).any (big.getD · false) then
      let missing? : Option String :=
        if !declared.contains "Nat.add" then some "Nat.add"
        else if !declared.contains "Nat.mul" then some "Nat.mul"
        else none
      if let some missing := missing? then
        return some s!"DECLINED: a Nat literal above 256 is read with Nat.add and Nat.mul, and {missing} is not declared before {recordName names d}"
    for n in declaredNames d do
      declared := declared.insert (names.getD n "")
  return none

end Checker.Read
