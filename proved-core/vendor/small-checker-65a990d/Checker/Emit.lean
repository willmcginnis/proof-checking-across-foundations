/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the small checker.
-/
import Checker.Export

/-!
# Writing tables back out as a lean4export 3.1 stream

The header line as read; every name and level (their indices are the
internal ones; a binder's name, kept as a stream index, goes through the
final name map, and one never bound is written as the anonymous name);
then only the expression nodes the declarations reach,
renumbered densely in table order (children come before parents in the
table, so references still point back); then the declarations in file
order. Field names and their order are lean4export's.
-/

namespace Checker.Emit

open Checker.Export

def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def escapeChar (c : Char) : String :=
  if c == '"' then "\\\""
  else if c == '\\' then "\\\\"
  else if c.toNat < 32 then
    "\\u00" ++ (String.singleton (hexDigit (c.toNat / 16))).push (hexDigit (c.toNat % 16))
  else String.singleton c

def jstr (s : String) : String := "\"" ++ "".intercalate (s.toList.map escapeChar) ++ "\""

def jnats (ns : List Nat) : String := "[" ++ ",".intercalate (ns.map toString) ++ "]"

def jbool (b : Bool) : String := if b then "true" else "false"

def obj (kvs : List (String × String)) : String :=
  "{" ++ ",".intercalate (kvs.map fun (k, v) => jstr k ++ ":" ++ v) ++ "}"

def optField (k : String) : Option String → List (String × String)
  | some v => [(k, v)]
  | none => []

def binfo : BInfo → String
  | .default => jstr "default"
  | .implicit => jstr "implicit"
  | .strictImplicit => jstr "strictImplicit"
  | .instImplicit => jstr "instImplicit"

def nameLine (i : Nat) : NameEnt → Option String
  | .anon => none
  | .str p s => some (obj [("in", toString i), ("str", obj [("pre", toString p), ("str", jstr s)])])
  | .num p n => some (obj [("in", toString i), ("num", obj [("i", toString n), ("pre", toString p)])])

def levelLine (i : Nat) : LevelEnt → Option String
  | .zero => none
  | .succ u => some (obj [("il", toString i), ("succ", toString u)])
  | .max a b => some (obj [("il", toString i), ("max", jnats [a, b])])
  | .imax a b => some (obj [("il", toString i), ("imax", jnats [a, b])])
  | .param n => some (obj [("il", toString i), ("param", toString n)])

def exprLine (i : Nat) (r bn : Nat → Nat) : ExprEnt → String
  | .bvar k => obj [("bvar", toString k), ("ie", toString i)]
  | .sort u => obj [("ie", toString i), ("sort", toString u)]
  | .const n us => obj [("const", obj [("name", toString n), ("us", jnats us)]), ("ie", toString i)]
  | .app f a => obj [("app", obj [("arg", toString (r a)), ("fn", toString (r f))]), ("ie", toString i)]
  | .lam nm bi t b => obj [("ie", toString i), ("lam", obj [("binderInfo", binfo bi),
      ("body", toString (r b)), ("name", toString (bn nm)), ("type", toString (r t))])]
  | .forallE nm bi t b => obj [("forallE", obj [("binderInfo", binfo bi),
      ("body", toString (r b)), ("name", toString (bn nm)), ("type", toString (r t))]), ("ie", toString i)]
  | .letE nm nd t v b => obj [("ie", toString i), ("letE", obj [("body", toString (r b)),
      ("name", toString (bn nm)), ("nondep", jbool nd), ("type", toString (r t)), ("value", toString (r v))])]
  | .proj tn idx s => obj [("ie", toString i), ("proj", obj [("idx", toString idx),
      ("struct", toString (r s)), ("typeName", toString tn)])]
  | .natVal n => obj [("ie", toString i), ("natVal", jstr (toString n))]
  | .strVal s => obj [("ie", toString i), ("strVal", jstr s)]

def children : ExprEnt → List Nat
  | .app f a => [f, a]
  | .lam _ _ t b => [t, b]
  | .forallE _ _ t b => [t, b]
  | .letE _ _ t v b => [t, v, b]
  | .proj _ _ s => [s]
  | _ => []

def cvFields (r : Nat → Nat) (cv : CV) : List (String × String) :=
  [("levelParams", jnats cv.levelParams), ("name", toString cv.name), ("type", toString (r cv.type))]

def hintsStr : Option Hints → String
  | some .abbrev => jstr "abbrev"
  | some .opaque => jstr "opaque"
  | some (.regular n) => obj [("regular", toString n)]
  | none => obj [("regular", "0")]

def sortFields (kvs : List (String × String)) : List (String × String) :=
  kvs.foldl (fun acc kv =>
    let (lo, hi) := acc.partition fun x => x.1 < kv.1
    lo ++ [kv] ++ hi) []

def declLine (r : Nat → Nat) : DeclEnt → String
  | .axiomD cv u => obj [("axiom", obj (sortFields (("isUnsafe", jbool u) :: cvFields r cv)))]
  | .defnD cv v h sf al => obj [("def", obj (sortFields (optField "all" (al.map jnats) ++
      [("hints", hintsStr h), ("safety", jstr sf), ("value", toString (r v))] ++ cvFields r cv)))]
  | .thmD cv v al => obj [("thm", obj (sortFields (optField "all" (al.map jnats) ++
      [("value", toString (r v))] ++ cvFields r cv)))]
  | .opaqueD cv v u al => obj [("opaque", obj (sortFields (optField "all" (al.map jnats) ++
      [("isUnsafe", jbool u), ("value", toString (r v))] ++ cvFields r cv)))]
  | .quotD cv k => obj [("quot", obj (sortFields (("kind", jstr k) :: cvFields r cv)))]
  | .indD b =>
    let ty (t : IndType) := obj (sortFields (optField "all" (t.all.map jnats) ++
      [("ctors", jnats t.ctors), ("isRec", jbool t.isRec), ("isReflexive", jbool t.isReflexive),
       ("isUnsafe", jbool t.isUnsafe), ("numIndices", toString t.numIndices),
       ("numNested", toString t.numNested), ("numParams", toString t.numParams)] ++ cvFields r t.cv))
    let ct (c : IndCtor) := obj (sortFields (optField "cidx" (c.cidx.map toString) ++
      optField "induct" (c.induct.map toString) ++
      [("isUnsafe", jbool c.isUnsafe), ("numFields", toString c.numFields),
       ("numParams", toString c.numParams)] ++ cvFields r c.cv))
    let rule (ru : RecRule) := obj [("ctor", toString ru.ctor), ("nfields", toString ru.nfields),
      ("rhs", toString (r ru.rhs))]
    let rc (x : IndRec) := obj (sortFields (optField "all" (x.all.map jnats) ++
      [("isUnsafe", jbool x.isUnsafe), ("k", jbool x.k), ("numIndices", toString x.numIndices),
       ("numMinors", toString x.numMinors), ("numMotives", toString x.numMotives),
       ("numParams", toString x.numParams),
       ("rules", "[" ++ ",".intercalate (x.rules.map rule) ++ "]")] ++ cvFields r x.cv))
    let arr (xs : List String) := "[" ++ ",".intercalate xs ++ "]"
    obj [("inductive", obj (sortFields (optField "all" (b.all.map jnats) ++
      optField "isUnsafe" (b.isUnsafe.map jbool) ++
      [("ctors", arr (b.ctors.map ct)), ("recs", arr (b.recs.map rc)),
       ("types", arr (b.types.map ty))])))]

def declRoots : DeclEnt → List Nat
  | .axiomD cv _ => [cv.type]
  | .defnD cv v .. => [cv.type, v]
  | .thmD cv v _ => [cv.type, v]
  | .opaqueD cv v .. => [cv.type, v]
  | .quotD cv _ => [cv.type]
  | .indD b => b.types.map (·.cv.type) ++ b.ctors.map (·.cv.type) ++
      b.recs.foldr (fun x acc => x.cv.type :: x.rules.map (·.rhs) ++ acc) []

/-- The stream's lines. -/
def lines (header : Option String) (names : Array NameEnt) (nameIx : Std.HashMap Nat Nat)
    (levels : Array LevelEnt) (exprs : Array ExprEnt) (decls : Array DeclEnt) : Array String :=
  Id.run do
  let mut keep : Array Bool := Array.replicate exprs.size false
  for d in decls do
    for i in declRoots d do
      keep := keep.set! i true
  for j in [0:exprs.size] do
    let i := exprs.size - 1 - j
    if keep.getD i false then
      for c in children (exprs.getD i (.bvar 0)) do
        keep := keep.set! c true
  let mut renum : Array Nat := Array.replicate exprs.size 0
  let mut next := 0
  for i in [0:exprs.size] do
    if keep.getD i false then
      renum := renum.set! i next
      next := next + 1
  let r (i : Nat) : Nat := renum.getD i 0
  let bn (i : Nat) : Nat := nameIx.getD i 0
  let mut out : Array String := #[]
  if let some h := header then out := out.push h
  for i in [0:names.size] do
    if let some l := nameLine i (names.getD i .anon) then out := out.push l
  for i in [0:levels.size] do
    if let some l := levelLine i (levels.getD i .zero) then out := out.push l
  for i in [0:exprs.size] do
    if keep.getD i false then out := out.push (exprLine (r i) r bn (exprs.getD i (.bvar 0)))
  for d in decls do
    out := out.push (declLine r d)
  return out

end Checker.Emit
