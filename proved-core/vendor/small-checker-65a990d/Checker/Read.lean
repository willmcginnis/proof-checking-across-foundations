/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the small checker.
-/
import Std.Data.HashMap
import Fragment.Syntax
import Checker.Export

/-!
# From the stream's tables to the fragment's terms

Names become the fragment's `Name` (a string), levels its `Level`,
expressions its `Expr`. The fragment's terms keep no binder names, no
binder kinds and no projection former. A projection node is not turned
into a term here; `Translate.lean` rewrites it, and every node above one
is left for that pass too (`hasProj`).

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
(`none` for the others, and for literals, which the front door has
already declined). The terms share their subterms as the table does. -/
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
        | _ => none
    acc.push t) #[]

end Checker.Read
