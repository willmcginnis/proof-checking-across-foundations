/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of bounded-fragment, the link package bounded-fragment/link/.
The first subject, generated and printed.
-/
import Std.Data.HashMap
import Checker.Translate

/-!
# Printing the reader's declarations as Lean source

Used by the generator `first-subject-gen` (`FirstSubjectGen.lean`) to write
`BoundedFragmentLink/FirstSubject/Decls.lean`, and by the round-trip check
(`Scripts/FirstSubjectRoundTrip.lean`).

* `serDecls`: a canonical, fully expanded text of a list of `FDecl`s (every term written out as a
  tree, no sharing). The generator writes it for the reader's output; the round-trip check writes it
  for the generated `FirstSubject.decls`; the build script compares the two files byte for byte.
* `render`: the Lean source. Every term node is interned by its structure (two equal subterms get
  one entry); a node gets its own `def eN : Expr` when it has two or more parents (or is used twice
  as a root, or as a root and a subterm), when inlining it would nest deeper than `maxDepth`, or when
  its inline text would pass `maxInline` characters; every other node is written inline in its
  parent. Leaves (`bvar`, `sort`, `const`) are always inline.

Plain functional code, structurally recursive over the syntax; no `partial`, no `unsafe`.
-/

namespace BoundedFragmentLink.FirstSubjectPrint

open Fragment Checker.Translate

/-! ## Inline source of levels and names -/

def levelSrc : Level → String
  | .zero => ".zero"
  | .succ l => "(.succ " ++ levelSrc l ++ ")"
  | .max a b => "(.max " ++ levelSrc a ++ " " ++ levelSrc b ++ ")"
  | .imax a b => "(.imax " ++ levelSrc a ++ " " ++ levelSrc b ++ ")"
  | .param n => "(.param " ++ n.quote ++ ")"

def levelsSrc (ls : List Level) : String := "[" ++ ", ".intercalate (ls.map levelSrc) ++ "]"

def namesSrc (ns : List Name) : String := "[" ++ ", ".intercalate (ns.map String.quote) ++ "]"

def boolSrc (b : Bool) : String := if b then "true" else "false"

def optNatSrc : Option Nat → String
  | none => "none"
  | some n => s!"(some {n})"

def optNameSrc : Option Name → String
  | none => "none"
  | some n => "(some " ++ n.quote ++ ")"

/-! ## The canonical expanded text (the round-trip's comparison) -/

/-- The whole tree of a term, appended to `acc`. -/
def serExpr : Expr → String → String
  | .bvar i, acc => acc ++ s!"(.bvar {i})"
  | .sort l, acc => acc ++ "(.sort " ++ levelSrc l ++ ")"
  | .const c ls, acc => acc ++ "(.const " ++ c.quote ++ " " ++ levelsSrc ls ++ ")"
  | .app f a, acc => serExpr a (serExpr f (acc ++ "(.app ") ++ " ") ++ ")"
  | .lam A b, acc => serExpr b (serExpr A (acc ++ "(.lam ") ++ " ") ++ ")"
  | .pi A B, acc => serExpr B (serExpr A (acc ++ "(.pi ") ++ " ") ++ ")"
  | .letE T v b, acc => serExpr b (serExpr v (serExpr T (acc ++ "(.letE ") ++ " ") ++ " ") ++ ")"

/-- The terms of a declaration, in the order every function below reads them: a definition's or a
theorem's type, then its value; a block's types' types, its constructors' types, then each
recursor's type followed by its rules' right-hand sides. -/
def declRoots : FDecl → List Expr
  | .defn c v => [c.type, v]
  | .thm c v => [c.type, v]
  | .induct types ctors recs =>
    types.map (·.c.type) ++ ctors.map (·.c.type) ++
      recs.flatMap fun r => r.c.type :: r.rules.map (·.rhs)

/-- A declaration's Lean source, its terms' texts taken in `declRoots` order from `ts` (a text
missing from `ts` prints as `MISSING`, which does not elaborate). -/
def declSrc (d : FDecl) (ts : List String) : String :=
  let pop : StateM (List String) String := modifyGet fun
    | t :: rest => (t, rest)
    | [] => ("MISSING", [])
  let fconst (c : FConst) : StateM (List String) String := do
    let t ← pop
    pure ("{ name := " ++ c.name.quote ++ ", lparams := " ++ namesSrc c.lparams ++ ", type := " ++
      t ++ " }")
  let go : StateM (List String) String := do
    match d with
    | .defn c _ =>
      let fc ← fconst c
      let v ← pop
      pure (".defn " ++ fc ++ " " ++ v)
    | .thm c _ =>
      let fc ← fconst c
      let v ← pop
      pure (".thm " ++ fc ++ " " ++ v)
    | .induct types ctors recs =>
      let mut tys : List String := []
      for t in types do
        let fc ← fconst t.c
        tys := tys ++ ["{ c := " ++ fc ++ s!", numParams := {t.numParams}, numIndices := " ++
          s!"{t.numIndices}, ctors := " ++ namesSrc t.ctors ++ " }"]
      let mut cts : List String := []
      for ct in ctors do
        let fc ← fconst ct.c
        cts := cts ++ ["{ c := " ++ fc ++ ", induct := " ++ ct.induct.quote ++
          s!", numParams := {ct.numParams}, numFields := {ct.numFields}, cidx := " ++
          optNatSrc ct.cidx ++ ", claimedInduct := " ++ optNameSrc ct.claimedInduct ++ " }"]
      let mut rs : List String := []
      for r in recs do
        let fc ← fconst r.c
        let mut rules : List String := []
        for ru in r.rules do
          let rhs ← pop
          rules := rules ++ ["{ ctor := " ++ ru.ctor.quote ++ s!", nfields := {ru.nfields}, rhs := " ++
            rhs ++ " }"]
        rs := rs ++ ["{ c := " ++ fc ++ s!", numParams := {r.numParams}, numMotives := " ++
          s!"{r.numMotives}, numMinors := {r.numMinors}, numIndices := {r.numIndices}, k := " ++
          boolSrc r.k ++ ", rules := [" ++ ", ".intercalate rules ++ "] }"]
      pure (".induct [" ++ ", ".intercalate tys ++ "]\n    [" ++ ", ".intercalate cts ++ "]\n    [" ++
        ", ".intercalate rs ++ "]")
  (go.run ts).1

/-- The canonical expanded text of a list of declarations: one declaration per line, every term
written out whole. -/
def serDecls (ds : List FDecl) : String :=
  ds.foldl (fun acc d => acc ++ declSrc d ((declRoots d).map fun e => serExpr e "") ++ "\n") ""

/-! ## Interning (structural sharing) -/

/-- An interned node: its kind (`0` a leaf, `1` app, `2` lam, `3` pi, `4` letE), its constructor's
source (`.app`, …) or, for a leaf, its whole source, and its children's ids. -/
structure Node where
  kind : Nat
  src : String
  kids : Array Nat
  deriving Inhabited

structure Tab where
  ids : Std.HashMap String Nat := {}
  nodes : Array Node := #[]
  /-- the number of parent nodes (and root uses) of each node -/
  refs : Array Nat := #[]
  /-- the number of tree nodes visited (the terms' size written out as trees) -/
  visits : Nat := 0

def addNode (t : Tab) (key : String) (n : Node) : Nat × Tab :=
  match t.ids.get? key with
  | some i =>
    let ⟨ids, nodes, refs, visits⟩ := t
    (i, ⟨ids, nodes, refs, visits + 1⟩)
  | none =>
    let ⟨ids, nodes, refs, visits⟩ := t
    let i := nodes.size
    let refs := n.kids.foldl (fun r k => r.modify k (· + 1)) refs
    (i, ⟨ids.insert key i, nodes.push n, refs.push 0, visits + 1⟩)

/-- Intern a term (children first, so every child's id is smaller than its parent's). -/
def intern : Expr → Tab → Nat × Tab
  | .bvar i, t => let s := s!"(.bvar {i})"; addNode t s ⟨0, s, #[]⟩
  | .sort l, t => let s := "(.sort " ++ levelSrc l ++ ")"; addNode t s ⟨0, s, #[]⟩
  | .const c ls, t =>
    let s := "(.const " ++ c.quote ++ " " ++ levelsSrc ls ++ ")"; addNode t s ⟨0, s, #[]⟩
  | .app f a, t =>
    let (i, t) := intern f t
    let (j, t) := intern a t
    addNode t s!"A{i},{j}" ⟨1, ".app", #[i, j]⟩
  | .lam A b, t =>
    let (i, t) := intern A t
    let (j, t) := intern b t
    addNode t s!"L{i},{j}" ⟨2, ".lam", #[i, j]⟩
  | .pi A B, t =>
    let (i, t) := intern A t
    let (j, t) := intern B t
    addNode t s!"P{i},{j}" ⟨3, ".pi", #[i, j]⟩
  | .letE T v b, t =>
    let (i, t) := intern T t
    let (j, t) := intern v t
    let (k, t) := intern b t
    addNode t s!"E{i},{j},{k}" ⟨4, ".letE", #[i, j, k]⟩

/-- Mark one more root use of a node. -/
def useRoot (t : Tab) (i : Nat) : Tab :=
  let ⟨ids, nodes, refs, visits⟩ := t
  ⟨ids, nodes, refs.modify i (· + 1), visits⟩

structure Rendered where
  /-- the `def eN` lines, children before parents -/
  defs : Array String
  /-- each declaration's source -/
  decls : Array String
  /-- statistics: distinct nodes, named nodes, tree nodes visited -/
  distinct : Nat
  named : Nat
  visits : Nat

def maxDepth : Nat := 12
def maxInline : Nat := 1500

/-- Render the declarations: intern every root (in `declRoots` order), decide for each node whether
it is named, and write the `def` lines and the declarations. -/
def render (ds : List FDecl) : Rendered := Id.run do
  let mut t : Tab := {}
  let mut rootIds : Array (List Nat) := #[]
  for d in ds do
    let mut ids : List Nat := []
    for e in declRoots d do
      let (i, t') := intern e t
      t := useRoot t' i
      ids := ids ++ [i]
    rootIds := rootIds.push ids
  let n := t.nodes.size
  let mut txt : Array String := Array.mkEmpty n
  let mut depth : Array Nat := Array.mkEmpty n
  let mut defs : Array String := #[]
  for i in [0:n] do
    let nd := t.nodes[i]!
    if nd.kind == 0 then
      txt := txt.push nd.src
      depth := depth.push 0
    else
      let kidTxt := nd.kids.toList.map fun k => txt[k]!
      let d := 1 + nd.kids.foldl (fun m k => max m (depth[k]!)) 0
      let cand := "(" ++ nd.src ++ " " ++ " ".intercalate kidTxt ++ ")"
      if t.refs[i]! ≥ 2 || d > maxDepth || cand.length > maxInline then
        defs := defs.push (s!"def e{i} : Expr := " ++ cand)
        txt := txt.push s!"e{i}"
        depth := depth.push 0
      else
        txt := txt.push cand
        depth := depth.push d
  let mut out : Array String := #[]
  for (d, ids) in ds.zip rootIds.toList do
    out := out.push (declSrc d (ids.map fun i => txt[i]!))
  pure { defs, decls := out, distinct := n, named := defs.size, visits := t.visits }

end BoundedFragmentLink.FirstSubjectPrint
