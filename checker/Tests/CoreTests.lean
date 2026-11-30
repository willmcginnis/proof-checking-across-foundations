/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of the small checker.
-/
import Checker

/-!
# Tests for the trusted core

Small hand-built declarations, each with the verdict the core must give
its last declaration (accepted, rejected or declined) and, for a reject
or a decline, a phrase its reason must contain. They cover every
`Infer` rule, β, ζ, δ and ι (`Red.iotaStrict`, `Red.iotaSlot`) in
comparisons, the theorem's `Prop` check, the scope checks, `imax`, proof
irrelevance, inductive blocks (accepted ones, and each way a block is
rejected or declined), and the declines (a stuck recursor, η, structure
η, the budget, the depth bound), and a term deep enough to show the
depth bound comes before the stack runs out. Exit 0 when every case
gives its verdict, 1 otherwise.

A test block is written as the fragment's specification (`IndSpec`)
and its records are generated from it by the fragment's own functions,
so a correct block's records are exactly what the check compares them
with; a mutated block changes one record.
-/

open Fragment
open Checker Checker.Core Checker.Check Checker.Translate

namespace CoreTests

def c (n : String) (ls : List Level := []) : Expr := .const n ls
def prop : Expr := .sort .zero
def type0 : Expr := .sort (.succ .zero)
def u : Level := .param "u"
def lvl (k : Nat) : Level := match k with
  | 0 => .zero
  | k + 1 => .succ (lvl k)
def fc (n : String) (ty : Expr) (lps : List Name := []) : FConst := ⟨n, lps, ty⟩

def defn (n : String) (ty v : Expr) (lps : List Name := []) : FDecl := .defn (fc n ty lps) v
def thm (n : String) (ty v : Expr) (lps : List Name := []) : FDecl := .thm (fc n ty lps) v

/-- A block's specification: its parameters and indices (contexts,
innermost first), its sort, its constructors (each with its fields,
innermost first, and its result's index expressions), and whether it
eliminates into any sort. -/
def spec (name : String) (params indices : List Expr) (sort : Level) (ctors : List CtorSpec)
    (large : Bool) (lps : List Name := []) : IndSpec :=
  { name, lparams := lps, params, indices, sort, ctors, recName := name ++ ".rec", large, elim := "u_1" }

/-- The records of a block, generated from its specification. -/
structure Recs where
  t : FIndType
  cs : List FCtor
  r : FRec

def recsOf (S : IndSpec) : Recs :=
  ⟨⟨fc S.name S.indType S.lparams, S.nP, S.nI, S.ctors.map (·.name)⟩,
    S.ctors.map fun k => { c := fc k.name (S.ctorType k) S.lparams, induct := S.name,
                            numParams := S.nP, numFields := k.fields.length },
    ⟨fc S.recName S.recType S.recLparams, S.nP, 1, S.n, S.nI, S.isK,
      S.rules.map fun rl => ⟨rl.ctor, rl.nfields, rl.rhs⟩⟩⟩

def Recs.decl (r : Recs) : FDecl := .induct [r.t] r.cs [r.r]

def block (S : IndSpec) : FDecl := (recsOf S).decl

def specN : IndSpec := spec "N" [] [] (lvl 1) [⟨"N.z", [], []⟩] true
def blockN : FDecl := block specN
-- G : Prop → Prop (one parameter), with no constructors
def blockG : FDecl := block (spec "G" [prop] [] .zero [] true)
-- W : (Prop → Prop) → Prop, W.mk : (f : Prop → Prop) → W f
def blockW : FDecl :=
  block (spec "W" [] [.pi prop prop] .zero [⟨"W.mk", [.ordinary (.pi prop prop)], [.bvar 0]⟩] true)
-- P0 : Prop with two constructors; Q0 : P0 → Prop, Q0.mk : (h : P0) → Q0 h
def specP0 : IndSpec := spec "P0" [] [] .zero [⟨"P0.a", [], []⟩, ⟨"P0.b", [], []⟩] false
def blockP0 : FDecl := block specP0
def blockQ0 : FDecl :=
  block (spec "Q0" [] [c "P0"] .zero [⟨"Q0.mk", [.ordinary (c "P0")], [.bvar 0]⟩] true)
-- D0 : Type with two constructors; E0 : D0 → Prop
def specD0 : IndSpec := spec "D0" [] [] (lvl 1) [⟨"D0.a", [], []⟩, ⟨"D0.b", [], []⟩] true
def blockD0 : FDecl := block specD0
def blockE0 : FDecl :=
  block (spec "E0" [] [c "D0"] .zero [⟨"E0.mk", [.ordinary (c "D0")], [.bvar 0]⟩] true)
-- S0 : Type with one constructor and no fields; E1 : S0 → Prop
def blockS0 : FDecl := block (spec "S0" [] [] (lvl 1) [⟨"S0.mk", [], []⟩] true)
def blockE1 : FDecl :=
  block (spec "E1" [] [c "S0"] .zero [⟨"E1.mk", [.ordinary (c "S0")], [.bvar 0]⟩] true)
-- E3 : (Prop → S0) → Prop and E4 : (Prop → D0) → Prop, with no constructors
def blockE3 : FDecl := block (spec "E3" [] [.pi prop (c "S0")] .zero [] true)
def blockE4 : FDecl := block (spec "E4" [] [.pi prop (c "D0")] .zero [] true)
-- L : Type → Type, with no constructors (a container for a nested field)
def blockL : FDecl := block (spec "L" [type0] [] (lvl 1) [] true)
-- (f g : Prop → T) → E f → E g := fun f g h => h, which needs f ≡ g
def funsEqual (T E : String) : FDecl :=
  let A := Expr.pi prop (c T)
  defn s!"d{E}" (.pi A (.pi A (.pi (.app (c E) (.bvar 1)) (.app (c E) (.bvar 1)))))
    (.lam A (.lam A (.lam (.app (c E) (.bvar 1)) (.bvar 0))))

def idType : Expr := .pi (.sort u) (.pi (.bvar 0) (.bvar 1))

def piChain : Nat → Expr → Expr
  | 0, e => e
  | k + 1, e => .pi prop (piChain k e)

/-- `N.rec.{2} (fun _ : N => Type) Prop m`. -/
def recN (m : Expr) : Expr := Expr.mkAppN (c "N.rec" [lvl 2]) [.lam (c "N") type0, prop, m]

/-- A block of one type former `F : Type` and the given constructor
types, with the recursor record of `N` (the check stops before it). -/
def handBlock (F : String) (ctors : List (String × Expr × Nat)) : FDecl :=
  let r := recsOf specN
  .induct [⟨fc F type0, 0, 0, ctors.map (·.1)⟩]
    (ctors.map fun (cn, cty, nf) => { c := fc cn cty, induct := F, numParams := 0, numFields := nf })
    [{ r.r with c := fc s!"{F}.rec" r.r.c.type r.r.c.lparams }]

/-! Added after a code-reading review: blocks and definitions for the cases aimed at
the side conditions most likely to accept wrongly. -/

def p2 : Expr := .pi prop (.pi prop prop)
-- W2 : (Prop → Prop → Prop) → Prop, W2.mk : (f : Prop → Prop → Prop) → W2 f
def blockW2 : FDecl := block (spec "W2" [] [p2] .zero [⟨"W2.mk", [.ordinary p2], [.bvar 0]⟩] true)
-- P1, Q1, n : Prop with no constructors; Tr : Prop with one constructor tr
def blockP1 : FDecl := block (spec "P1" [] [] .zero [] true)
def blockQ1 : FDecl := block (spec "Q1" [] [] .zero [] true)
def blockNn : FDecl := block (spec "n" [] [] .zero [] true)
def blockTr : FDecl := block (spec "Tr" [] [] .zero [⟨"tr", [], []⟩] true)
-- E5 : Prop → Prop, E5.mk : (p : Prop) → E5 p; E : Prop → Prop and F : Prop → Type, no constructors
def blockE5 : FDecl := block (spec "E5" [] [prop] .zero [⟨"E5.mk", [.ordinary prop], [.bvar 0]⟩] true)
def blockE : FDecl := block (spec "E" [] [prop] .zero [] true)
def blockF : FDecl := block (spec "F" [] [prop] (lvl 1) [] true)
-- PU.{u} : Sort u with one constructor; E7.{w} : Sort w → Prop, E7.mk : (α : Sort w) → E7 α
def blockPU : FDecl := block (spec "PU" [] [] u [⟨"PU.mk", [], []⟩] true ["u"])
def wL : Level := .param "w"
def blockE7 : FDecl :=
  block (spec "E7" [] [.sort wL] .zero [⟨"E7.mk", [.ordinary (.sort wL)], [.bvar 0]⟩] true ["w"])
-- k : Prop → Prop → Prop := fun a b => a; id' : (α : Type) → α → α := fun α x => x
def defK : FDecl := defn "k" p2 (.lam prop (.lam prop (.bvar 1)))
def defId : FDecl := defn "id'" (.pi type0 (.pi (.bvar 0) (.bvar 1))) (.lam type0 (.lam (.bvar 0) (.bvar 0)))
def lamAB (body : Expr) : Expr := .lam prop (.lam prop body)
def vu : Level := .param "v"
def maxUV : Level := .max u vu
def maxVU : Level := .max vu u
-- con-leche's witnesses (`ValueReading.lean`, `lam_congr_untyped_unsound`; `Probe.lean`,
-- `lam_congr_sorts_unsound`): `fun (x : Prop) => (fun (h : E x) => h) n`, `fun (x : Prop) => n`,
-- and `fun (x : Prop) => d x` with `d : (x : Prop) → F x := lamMixed` stored unchecked
def mixedBody : Expr := .app (.lam (.app (c "E") (.bvar 0)) (.bvar 0)) (c "n")
def lamMixed : Expr := .lam prop mixedBody
def lamConstN : Expr := .lam prop (c "n")
def lamD : Expr := .lam prop (.app (c "d") (.bvar 0))

/-! Added after a code-reading review of checker 0.3.1: the declarations
`Translate.run` makes of `corpus/fixtures-reader/proj-declined-block.ndjson`,
written out. `I : Prop`, `I.mk : Prop → I`, two recursor records (so the
block is declined), the first claiming elimination into any sort, and
`d : I → Prop := fun s => s.1`, its projection rewritten as
`I.rec.{1} (fun _ : I => Prop) (fun a : Prop => a) s`. -/

def declMotiveTy : Expr := .pi (c "I") (.sort vu)
def declMinorTy : Expr := .pi prop (.app (.bvar 1) (.app (c "I.mk") (.bvar 0)))
def declRec (n : String) : FRec :=
  ⟨fc n (.pi declMotiveTy (.pi declMinorTy (.pi (c "I") (.app (.bvar 2) (.bvar 0))))) ["v"], 0, 1, 1, 0, false,
    [⟨"I.mk", 1, .lam declMotiveTy (.lam declMinorTy (.lam prop (.app (.bvar 1) (.bvar 0))))⟩]⟩
def declinedBlockI : FDecl :=
  .induct [⟨fc "I" prop, 0, 0, ["I.mk"]⟩]
    [{ c := fc "I.mk" (.pi prop (c "I")), induct := "I", numParams := 0, numFields := 1,
       cidx := some 0, claimedInduct := some "I" }]
    [declRec "I.rec", declRec "I.rec2"]
def declinedProjD : FDecl :=
  defn "d" (.pi (c "I") prop)
    (.lam (c "I") (Expr.mkAppN (c "I.rec" [lvl 1]) [.lam (c "I") prop, .lam prop (.bvar 0), .bvar 0]))

structure Case where
  name : String
  decls : Array FDecl
  want : String
  /-- A phrase the reason of a reject or a decline must contain. -/
  why : String := ""
  budget : Nat := 1000000

/-- A comparison asked of `defEq` directly, in the environment the
declarations build (all of them must be accepted) plus constants stored
with no check; `want` is `yes`, `no`, or `not-yes` (anything but `yes`). -/
structure EqCase where
  name : String
  decls : Array FDecl
  extra : List (Name × ConstInfo) := []
  a : Expr
  b : Expr
  want : String

def eqCases : List EqCase := [
  { name := "(d) λ telescopes whose inner λs are proofs of different propositions (the typed premise of DefEqLams.inner)",
    decls := #[blockTr], a := .lam prop (.lam (.bvar 0) (.bvar 0)), b := .lam prop (.lam (.bvar 0) (c "tr")),
    want := "no" },
  { name := "(b) the same definition at both heads, spines of different lengths",
    decls := #[blockP1, blockQ1, defK], a := .app (c "k") (c "P1"), b := Expr.mkAppN (c "k") [c "P1", c "Q1"],
    want := "not-yes" },
  { name := "(e) con-leche's lam_congr_untyped_unsound: fun x => (fun (h : E x) => h) n against fun x => n",
    decls := #[blockE, blockNn], a := lamMixed, b := lamConstN, want := "not-yes" },
  { name := "(e) con-leche's lam_congr_sorts_unsound: fun x => d x against fun x => n, d stored unchecked",
    decls := #[blockE, blockNn, blockF],
    extra := [("d", ⟨[], .pi prop (.app (c "F") (.bvar 0)), .defn lamMixed⟩)],
    a := lamD, b := lamConstN, want := "not-yes" }
]

def verdictOf (rep : Report) : String × String :=
  match rep.lines.back? with
  | some l => match l.verdict with
    | .accepted => ("accepted", "")
    | .declined w => ("declined", w)
    | .rejected w => ("rejected", w)
    | .assumed w => ("declined", w)
  | none => ("none", "")

def cases : List Case := [
  { name := "id: an Infer.lam, Infer.bvar and DefEq.pi derivation",
    decls := #[defn "id" idType (.lam (.sort u) (.lam (.bvar 0) (.bvar 0))) ["u"]], want := "accepted" },
  { name := "id with the wrong body",
    decls := #[defn "id" idType (.lam (.sort u) (.lam (.bvar 0) (.bvar 1))) ["u"]], want := "rejected",
    why := "not the declared type" },
  { name := "β in the declared type",
    decls := #[defn "d" (.app (.lam type0 (.bvar 0)) prop) (.pi prop (.bvar 0))], want := "accepted" },
  { name := "δ in the declared type",
    decls := #[defn "T" type0 prop, defn "v" (c "T") (.pi prop (.bvar 0))], want := "accepted" },
  { name := "let (Infer.letE, ζ)",
    decls := #[defn "w" prop (.letE prop (.pi prop (.bvar 0)) (.bvar 0))], want := "accepted" },
  { name := "let with a wrong annotation",
    decls := #[defn "w" prop (.letE type0 (.pi prop (.bvar 0)) (.bvar 0))], want := "rejected",
    why := "let value" },
  { name := "a theorem whose statement is not a proposition", decls := #[thm "t" type0 prop],
    want := "rejected", why := "not a proposition" },
  { name := "a theorem", decls := #[thm "t" (.pi prop (.pi (.bvar 0) (.bvar 1))) (.lam prop (.lam (.bvar 0) (.bvar 0)))],
    want := "accepted" },
  { name := "imax in a theorem's statement",
    decls := #[thm "t" (.pi (.sort u) (.pi prop (.pi (.bvar 0) (.bvar 1))))
      (.lam (.sort u) (.lam prop (.lam (.bvar 0) (.bvar 0)))) ["u"]], want := "accepted" },
  { name := "an unbound variable", decls := #[defn "d" prop (.bvar 0)], want := "rejected", why := "no binder" },
  { name := "an unknown constant", decls := #[defn "d" prop (c "nope")], want := "rejected", why := "unknown constant" },
  { name := "a constant at the wrong number of levels", decls := #[defn "T" type0 prop ["u"], defn "d" type0 (c "T")],
    want := "rejected", why := "universe parameters" },
  { name := "a name declared twice", decls := #[defn "T" type0 prop, defn "T" type0 prop], want := "rejected",
    why := "declared twice" },
  { name := "an undeclared universe parameter", decls := #[defn "d" (.sort (.succ u)) (.sort u)],
    want := "rejected", why := "undeclared universe parameter" },
  -- inductive blocks
  { name := "a block (IndOk; its recursor and rules are the generated ones)", decls := #[blockN], want := "accepted" },
  { name := "a Prop block with two constructors, eliminating into Prop", decls := #[blockP0], want := "accepted" },
  { name := "an indexed Prop block with large elimination (its field is an index)",
    decls := #[blockP0, blockQ0], want := "accepted" },
  { name := "a non-positive field",
    decls := #[handBlock "F" [("F.mk", .pi (.pi (c "F") (c "F")) (c "F"), 1)]], want := "rejected",
    why := "non-positive" },
  { name := "a constructor returning another type",
    decls := #[blockN, handBlock "F" [("F.mk", c "N", 0)]], want := "rejected", why := "result is not F" },
  { name := "a constructor field with the type former at another argument count",
    decls := #[handBlock "F" [("F.mk", .pi (.app (c "F") prop) (c "F"), 1)]], want := "rejected",
    why := "another number of arguments" },
  { name := "a reflexive field declines",
    decls := #[handBlock "F" [("F.mk", .pi (.pi prop (c "F")) (c "F"), 1)]], want := "declined",
    why := "reflexive field" },
  { name := "a nested field declines",
    decls := #[blockL, handBlock "F" [("F.mk", .pi (.app (c "L") (c "F")) (c "F"), 1)]], want := "declined",
    why := "nested occurrence" },
  { name := "a wrong recursor rule",
    decls := #[let r := recsOf specD0
      Recs.decl { r with r := { r.r with rules := match r.r.rules with
        | [a, b] => [{ a with rhs := b.rhs }, { b with rhs := a.rhs }]
        | rs => rs } }], want := "rejected", why := "not the generated one" },
  { name := "a wrong recursor type",
    decls := #[let r := recsOf specN
      Recs.decl { r with r := { r.r with c := { r.r.c with type := (recsOf specD0).r.c.type } } }],
    want := "rejected", why := "type is not the recursor generated" },
  { name := "large elimination out of a Prop with two constructors",
    decls := #[block { specP0 with large := true }], want := "rejected", why := "eliminates into any sort" },
  { name := "elimination into Prop only where Lean's is large",
    decls := #[block { specN with large := false }], want := "rejected", why := "Lean's kernel generates" },
  { name := "a recursor record whose index count lies",
    decls := #[let r := recsOf specN
      Recs.decl { r with r := { r.r with numIndices := 1 } }], want := "rejected", why := "declares 1 indices" },
  { name := "a constructor record whose field count lies",
    decls := #[let r := recsOf specN
      Recs.decl { r with cs := r.cs.map fun k => { k with numFields := 1 } }], want := "rejected",
    why := "declares 1 fields" },
  { name := "a constructor record whose cidx lies",
    decls := #[let r := recsOf specD0
      Recs.decl { r with cs := r.cs.map fun k => { k with cidx := some 1 } }], want := "rejected",
    why := "declares cidx" },
  { name := "the type record's own index count is not read",
    decls := #[let r := recsOf specN
      Recs.decl { r with t := { r.t with numIndices := 3 } }], want := "accepted" },
  -- ι
  { name := "ι by Red.iotaStrict in a declared type",
    decls := #[blockN, defn "d" (recN (c "N.z")) (.pi prop (.bvar 0))], want := "accepted" },
  { name := "ι by Red.iotaSlot (a family in Prop) in a declared type",
    decls := #[blockP0, blockQ0,
      defn "d" (Expr.mkAppN (c "Q0.rec" [lvl 1])
          [.lam (c "P0") (.lam (.app (c "Q0") (.bvar 0)) prop), .lam (c "P0") (c "P0"), c "P0.a",
           .app (c "Q0.mk") (c "P0.a")])
        (c "P0.a")], want := "accepted" },
  { name := "a recursor on a bound variable is stuck, and a comparison with it declines",
    decls := #[blockN, defn "d" (.pi (c "N") (.pi (recN (.bvar 0)) prop))
      (.lam (c "N") (.lam (recN (.bvar 0)) (.bvar 0)))], want := "declined", why := "ι did not fire" },
  -- η, proof irrelevance, structure η
  { name := "η declines",
    decls := #[blockG, blockW, defn "d" (.app (c "W") (.lam prop (.app (c "G") (.bvar 0)))) (.app (c "W.mk") (c "G"))],
    want := "declined", why := "η" },
  { name := "λ congruence with β in a body (DefEqLams.inner)",
    decls := #[blockW, defn "d" (.app (c "W") (.lam prop (.bvar 0)))
      (.app (c "W.mk") (.lam prop (.app (.lam prop (.bvar 0)) (.bvar 0))))], want := "accepted" },
  { name := "proof irrelevance (DefEq.proofIrrel)",
    decls := #[blockP0, blockQ0, defn "d" (.app (c "Q0") (c "P0.a")) (.app (c "Q0.mk") (c "P0.b"))],
    want := "accepted" },
  { name := "two different values of a data type",
    decls := #[blockD0, blockE0, defn "d" (.app (c "E0") (c "D0.a")) (.app (c "E0.mk") (c "D0.b"))],
    want := "rejected", why := "not the declared type" },
  { name := "structure η declines",
    decls := #[blockS0, blockE1, defn "d" (.pi (c "S0") (.app (c "E1") (c "S0.mk")))
      (.lam (c "S0") (.app (c "E1.mk") (.bvar 0)))], want := "declined", why := "structure η" },
  { name := "two functions into a one-constructor type decline (η with unit η)",
    decls := #[blockS0, blockE3, funsEqual "S0" "E3"], want := "declined" },
  { name := "two functions into a two-constructor type are different",
    decls := #[blockD0, blockE4, funsEqual "D0" "E4"], want := "rejected" },
  -- added after a code-reading review: the side conditions most likely to accept wrongly
  { name := "(a) DefEqLams.outer: two-level λ telescopes, equal after β in the inner body",
    decls := #[blockW2, defn "d" (.app (c "W2") (lamAB (.bvar 1)))
      (.app (c "W2.mk") (lamAB (.app (.lam prop (.bvar 0)) (.bvar 1))))], want := "accepted" },
  { name := "(a) DefEqLams.outer: two-level λ telescopes with different inner bodies",
    decls := #[blockW2, defn "d" (.app (c "W2") (lamAB (.bvar 1))) (.app (c "W2.mk") (lamAB (.bvar 0)))],
    want := "rejected", why := "not the declared type" },
  { name := "(b) the same definition at both heads, spines differing in an argument it ignores",
    decls := #[blockP1, blockQ1, blockE5, defK,
      defn "d" (.app (c "E5") (Expr.mkAppN (c "k") [c "P1", c "Q1"]))
        (.app (c "E5.mk") (Expr.mkAppN (c "k") [c "P1", c "P1"]))], want := "accepted" },
  { name := "(b) the same definition at both heads, spines differing in an argument it uses",
    decls := #[blockP1, blockQ1, blockE5, defK,
      defn "d" (.app (c "E5") (Expr.mkAppN (c "k") [c "P1", c "Q1"]))
        (.app (c "E5.mk") (Expr.mkAppN (c "k") [c "Q1", c "P1"]))], want := "rejected", why := "not the declared type" },
  { name := "(b) the same definition at both heads, spines of different lengths",
    decls := #[blockP1, blockQ1, blockE5, defId,
      defn "d" (.app (c "E5") (Expr.mkAppN (c "id'") [prop, c "P1"]))
        (.app (c "E5.mk") (Expr.mkAppN (c "id'") [.pi prop prop, .lam prop (c "Q1"), c "P1"]))],
    want := "rejected", why := "not the declared type" },
  { name := "(c) DefEq.const at levels equal but written differently",
    decls := #[blockPU, blockE7, defn "d" (.app (c "E7" [maxUV]) (c "PU" [maxUV]))
      (.app (c "E7.mk" [maxVU]) (c "PU" [maxVU])) ["u", "v"]], want := "accepted" },
  { name := "(c) DefEq.const at unequal levels",
    decls := #[blockPU, blockE7, defn "d" (.app (c "E7" [maxUV]) (c "PU" [maxUV]))
      (.app (c "E7.mk" [u]) (c "PU" [u])) ["u", "v"]], want := "rejected", why := "not the declared type" },
  { name := "(e) con-leche's lam_congr_untyped_unsound witness, as a definition, is ill-typed",
    decls := #[blockE, blockNn, defn "dw" (.pi prop (c "n")) lamMixed], want := "rejected",
    why := "argument's type" },
  -- added after a code-reading review of checker 0.3.1: `runDecls` called directly, with no other argument
  { name := "a projection out of a declined block, rewritten with its recursor, declines when runDecls is called directly",
    decls := #[declinedBlockI, declinedProjD], want := "declined",
    why := "the recursor of a block that was not accepted: I.rec" },
  -- bounds
  { name := "the budget runs out", decls := #[defn "id" idType (.lam (.sort u) (.lam (.bvar 0) (.bvar 0))) ["u"]],
    want := "declined", why := "budget", budget := 5 },
  { name := "a term 1500 binders deep is checked", decls := #[defn "d" prop (piChain 1500 (.bvar 0))],
    want := "accepted", budget := 100000000 },
  { name := "a term 5000 binders deep declines at the depth bound", decls := #[defn "d" prop (piChain 5000 (.bvar 0))],
    want := "declined", why := "depth", budget := 100000000 }
]

/-- A file's exit code, through the path the binary takes
(`summarize (runDecls …)`, as `checkFile` in `Main.lean` runs it). -/
structure ExitCase where
  name : String
  decls : Array FDecl
  want : UInt32

/-- An inductive block record with no type former, no constructor and no
recursor (the reader allows `"types": []`): `checkBlock` declines it. -/
def emptyBlock : FDecl := .induct [] [] []

def exitDef : FDecl := defn "id" idType (.lam (.sort u) (.lam (.bvar 0) (.bvar 0))) ["u"]
def exitThm : FDecl := thm "t" (.pi prop (.pi (.bvar 0) (.bvar 1))) (.lam prop (.lam (.bvar 0) (.bvar 0)))

def exitCases : List ExitCase := [
  { name := "exit code: a definition and a theorem, both accepted", decls := #[exitDef, exitThm], want := 0 },
  { name := "exit code: a definition, an empty inductive block (declined, no members) and a theorem",
    decls := #[exitDef, emptyBlock, exitThm], want := 2 }
]

end CoreTests

open CoreTests in
def main : IO UInt32 := do
  let mut bad := 0
  for t in cases do
    let rep := runDecls t.decls t.budget
    let (got, why) := verdictOf rep
    let ok := got == t.want && (t.why.isEmpty || (why.splitOn t.why).length > 1)
    unless ok do bad := bad + 1
    IO.println s!"CASE {if ok then "pass" else "FAIL"} {t.name}: want {t.want}{if t.why.isEmpty then "" else s!" ({t.why})"}, got {got}{if why.isEmpty then "" else ": " ++ why}"
  for t in eqCases do
    let rep := runDecls t.decls 1000000
    let setupOk := rep.lines.all fun l => match l.verdict with | .accepted => true | _ => false
    let env := t.extra.foldl (fun e (n, ci) => e.add n ci .defn) rep.env
    let got := match runCM 1000000 (Typing.defEq env fuel [] t.a t.b false) with
      | .ok .yes => "yes"
      | .ok .no => "no"
      | .ok (.unk w) => s!"unk: {w}"
      | .error e => s!"error: {e.msg}"
    let ok := setupOk && (if t.want == "not-yes" then got != "yes" else got == t.want)
    unless ok do bad := bad + 1
    IO.println s!"CASE {if ok then "pass" else "FAIL"} {t.name}: want {t.want}, got {got}{if setupOk then "" else " (a setup declaration was not accepted)"}"
  for t in exitCases do
    let s := summarize (runDecls t.decls 1000000) false
    let ok := s.code == t.want
    unless ok do bad := bad + 1
    IO.println s!"CASE {if ok then "pass" else "FAIL"} {t.name}: want exit {t.want}, got {s.code}: {s.first}"
  let total := cases.length + eqCases.length + exitCases.length
  IO.println s!"core tests: {total - bad} of {total} pass"
  pure (if bad == 0 then 0 else 1)
