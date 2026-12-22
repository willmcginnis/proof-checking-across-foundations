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
depth bound comes before the stack runs out. From 0.4.0 also: blocks
with annotated binders (the recursor compared up to Lean's consumed
annotations, each one required to be the identity), the annotation
functions and the identity test directly, and ι by K (on declarations,
and on `whnfCore` directly). From 0.5.0 also: reflexive fields (blocks
accepted, ι through a reflexive field's hypothesis, a telescope binder
above the family's universe rejected, and allowed in a proposition).
From 0.6.0 also the four names Lean's kernel removes from binder types
(`nameCases`): every kind of declaration of one that is not the identity
declines, an ill-typed one still rejects.
From 0.5.2 also the report: the escape of control characters, a name that
holds an accepting summary line, and a false theorem before a projection
that cannot be rewritten.
Exit 0 when every case gives its verdict, 1 otherwise.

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

/-! 0.4.0: recursors compared up to Lean's
consumed annotations, each consumed annotation the identity,
and ι by K. A block "consumed" carries the records of
the annotated specification for its type former and constructors and,
for its recursor, the records generated from the same specification with
the annotated domains written plainly: that is what Lean's kernel
stores, built here without the function under test. -/

-- outParam.{u} : Sort u → Sort u := fun α => α (the prelude's definition)
def defOutParam : FDecl := defn "outParam" (.pi (.sort u) (.sort u)) (.lam (.sort u) (.bvar 0)) ["u"]
-- the same, δβ-equal to the identity but not its shape: fun α => (fun x => x) α
def defOutParamBeta : FDecl :=
  defn "outParam" (.pi (.sort u) (.sort u)) (.lam (.sort u) (.app (.lam (.sort u) (.bvar 0)) (.bvar 0))) ["u"]
-- the identity, at two level parameters
def defOutParam2 : FDecl := defn "outParam" (.pi (.sort u) (.sort u)) (.lam (.sort u) (.bvar 0)) ["u", "v"]
-- optParam.{u} : (α : Sort u) → α → Sort u := fun α _ => α
def defOptParam : FDecl :=
  defn "optParam" (.pi (.sort u) (.pi (.bvar 0) (.sort u))) (.lam (.sort u) (.lam (.bvar 0) (.bvar 1))) ["u"]

-- OP : outParam Type → Type, OP.mk : (α : outParam Type) → α → OP α
def outTy : Expr := .app (c "outParam" [lvl 2]) type0
def specOP : IndSpec := spec "OP" [outTy] [] (lvl 1) [⟨"OP.mk", [.ordinary (.bvar 0)], []⟩] true
def specOPplain : IndSpec := spec "OP" [type0] [] (lvl 1) [⟨"OP.mk", [.ordinary (.bvar 0)], []⟩] true
-- the parameter at another universe (Type 1)
def specOPother : IndSpec := spec "OP" [.sort (lvl 2)] [] (lvl 1) [⟨"OP.mk", [.ordinary (.bvar 0)], []⟩] true
/-- The annotated block's former and constructors, with the recursor records of `R`. -/
def withRec (S R : IndSpec) : FDecl :=
  let a := recsOf S
  .induct [a.t] a.cs [(recsOf R).r]
-- OP.rec.{2} N (fun _ => Type) (fun _ : N => Prop) (OP.mk N N.z), which ι reduces to Prop
def recOP : Expr :=
  Expr.mkAppN (c "OP.rec" [lvl 2])
    [c "N", .lam (.app (c "OP") (c "N")) type0, .lam (c "N") prop, Expr.mkAppN (c "OP.mk") [c "N", c "N.z"]]
-- OQ : optParam Type Prop → Type, OQ.mk : (β : optParam Type Prop) → β → OQ β
def optTy : Expr := Expr.mkAppN (c "optParam" [lvl 2]) [type0, prop]
def specOQ : IndSpec := spec "OQ" [optTy] [] (lvl 1) [⟨"OQ.mk", [.ordinary (.bvar 0)], []⟩] true
def specOQplain : IndSpec := spec "OQ" [type0] [] (lvl 1) [⟨"OQ.mk", [.ordinary (.bvar 0)], []⟩] true
-- OF : Type 1, OF.mk : (p : optParam Type N) → OF: the annotation on a field, consumed in the
-- minor premise's own telescope (rule 2) and on the rule's outer λ (rule 1)
def specOF : IndSpec :=
  spec "OF" [] [] (lvl 2) [⟨"OF.mk", [.ordinary (Expr.mkAppN (c "optParam" [lvl 2]) [type0, c "N"])], []⟩] true
def specOFplain : IndSpec := spec "OF" [] [] (lvl 2) [⟨"OF.mk", [.ordinary type0], []⟩] true
-- OR : Type 1, OR.mk : (p : outParam Type) → OR: the block's check never needs outParam unfolded
def specOR : IndSpec := spec "OR" [] [] (lvl 2) [⟨"OR.mk", [.ordinary outTy], []⟩] true
def specORplain : IndSpec := spec "OR" [] [] (lvl 2) [⟨"OR.mk", [.ordinary type0], []⟩] true
/-- (0.6.0) The reason a declaration of the name `n` is declined, written out here (the text both programs print). -/
def nameWhy (n : String) : String :=
  s!"{n} is a name Lean's kernel removes from binder types, and it is not declared as the identity on its type argument"

-- MyEq.{u} : (α : Sort u) → α → α → Prop, MyEq.refl : (α : Sort u) → (a : α) → MyEq α a a: K-like
def specMyEq : IndSpec := spec "MyEq" [.bvar 0, .sort u] [.bvar 1] .zero [⟨"MyEq.refl", [], [.bvar 0]⟩] true ["u"]
def blockMyEq : FDecl := block specMyEq
def myEq (α a b : Expr) : Expr := Expr.mkAppN (c "MyEq" [lvl 1]) [α, a, b]
/-- `MyEq.rec.{2, 1} α a (fun b t => Type) Prop b h`, under `k` binders above the motive's own. -/
def recMyEq (α a b h : Expr) : Expr :=
  Expr.mkAppN (c "MyEq.rec" [lvl 2, lvl 1])
    [α, a, .lam α (.lam (myEq (α.liftN 1) (a.liftN 1) (.bvar 0)) type0), prop, b, h]
-- (α : Type) → (a : α) → (h : MyEq α a a) → MyEq.rec … a h, which only ι by K reduces to Prop
def defKFires : FDecl :=
  defn "dk" (.pi type0 (.pi (.bvar 0) (.pi (myEq (.bvar 1) (.bvar 0) (.bvar 0))
      (recMyEq (.bvar 2) (.bvar 1) (.bvar 1) (.bvar 0)))))
    (.lam type0 (.lam (.bvar 0) (.lam (myEq (.bvar 1) (.bvar 0) (.bvar 0)) (.pi prop (.bvar 0)))))
-- (α : Type) → (a b : α) → (h : MyEq α a b) → MyEq.rec … b h: K must not fire (a and b differ)
def defKDistinct : FDecl :=
  defn "dk2" (.pi type0 (.pi (.bvar 0) (.pi (.bvar 1) (.pi (myEq (.bvar 2) (.bvar 1) (.bvar 0))
      (recMyEq (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0))))))
    (.lam type0 (.lam (.bvar 0) (.lam (.bvar 1) (.lam (myEq (.bvar 2) (.bvar 1) (.bvar 0)) (.pi prop (.bvar 0))))))
-- PW2 : Prop, PW2.mk : Tr → PW2: one constructor with a field, so not K-like (large elimination)
def blockPW2 : FDecl := block (spec "PW2" [] [] .zero [⟨"PW2.mk", [.ordinary (c "Tr")], []⟩] true)
def defPW2 : FDecl :=
  defn "dpw" (.pi (c "PW2") (Expr.mkAppN (c "PW2.rec" [lvl 2]) [.lam (c "PW2") type0, .lam (c "Tr") prop, .bvar 0]))
    (.lam (c "PW2") (.pi prop (.bvar 0)))

/-! 0.5.0: reflexive fields (a
constructor field that is a function into the family) are checked, no
longer declined. Blocks generated from the specification as above. -/

-- RB : Type, RB.b : RB (an ordinary type in scope)
def specRB : IndSpec := spec "RB" [] [] (lvl 1) [⟨"RB.b", [], []⟩] true
def blockRB : FDecl := block specRB
-- RW : Type, RW.mk : (RB → RW) → RW
def specRW : IndSpec := spec "RW" [] [] (lvl 1) [⟨"RW.mk", [.reflexive [c "RB"] []], []⟩] true
-- RT : Type, RT.leaf : RT, RT.node : (RB → RT) → RT
def specRT : IndSpec :=
  spec "RT" [] [] (lvl 1) [⟨"RT.leaf", [], []⟩, ⟨"RT.node", [.reflexive [c "RB"] []], []⟩] true
-- RV : RB → Type, RV.mk : (x : RB) → ((y : RB) → RV y) → RV x (an index under the field's telescope)
def specRV : IndSpec :=
  spec "RV" [] [c "RB"] (lvl 1) [⟨"RV.mk", [.reflexive [c "RB"] [.bvar 0], .ordinary (c "RB")], [.bvar 1]⟩] true
-- RA : Prop, RA.mk : (Type → RA) → RA (a telescope binder above the family's universe; a proposition)
def specRA : IndSpec := spec "RA" [] [] .zero [⟨"RA.mk", [.reflexive [type0] []], []⟩] true
-- RU : Type, RU.mk : (Type → RU) → RU (the same in Type: Lean's kernel rejects it)
def specRU : IndSpec := spec "RU" [] [] (lvl 1) [⟨"RU.mk", [.reflexive [type0] []], []⟩] true
-- RN : Type, RN.mk : (RN → RB) → RN (non-positive; records generated as if the field were ordinary)
def specRN : IndSpec := spec "RN" [] [] (lvl 1) [⟨"RN.mk", [.ordinary (.pi (c "RN") (c "RB"))], []⟩] true

-- (0.5.1) RO : Type, RO.mk : (outParam N → RO) → RO (`outParam` at level one, `N : Type`): a reflexive
-- field whose own binder is annotated. Its generated recursor keeps the annotation in the hypothesis.
def specRO : IndSpec :=
  spec "RO" [] [] (lvl 1) [⟨"RO.mk", [.reflexive [.app (c "outParam" [lvl 1]) (c "N")] []], []⟩] true
/-- The same block with the recursor as Lean's kernel writes it, by hand: the field's own domain keeps
`outParam N`, and the hypothesis's binder, in the minor premise and in the rule, is `N` (Lean 4.34.1,
`inductive.cpp` 696, 775). -/
def blockROLean : FDecl :=
  let r := recsOf specRO
  let dom : Expr := .pi (.app (c "outParam" [lvl 1]) (c "N")) (c "RO")
  let mot : Expr := .pi (c "RO") (.sort u)
  let minor : Expr :=
    .pi dom (.pi (.pi (c "N") (.app (.bvar 2) (.app (.bvar 1) (.bvar 0)))) (.app (.bvar 2) (.app (c "RO.mk") (.bvar 1))))
  Recs.decl { r with r := { r.r with
    c := { r.r.c with type := .pi mot (.pi minor (.pi (c "RO") (.app (.bvar 2) (.bvar 0)))) }
    rules := [⟨"RO.mk", 1, .lam mot (.lam minor (.lam dom (.app (.app (.bvar 1) (.bvar 0))
      (.lam (c "N") (Expr.mkAppN (c "RO.rec" [u]) [.bvar 3, .bvar 2, .app (.bvar 1) (.bvar 0)])))))⟩] } }

/-- `RW.rec.{2} (fun _ => Type) mn major`. -/
def recRW (mn major : Expr) : Expr := Expr.mkAppN (c "RW.rec" [lvl 2]) [.lam (c "RW") type0, mn, major]
/-- `fun (f : RB → RW) (ih : RB → Type) => ∀ b : RB, ih b` -/
def mnRW : Expr := .lam (.pi (c "RB") (c "RW")) (.lam (.pi (c "RB") type0) (.pi (c "RB") (.app (.bvar 1) (.bvar 0))))
/-- `fun (f : RB → RW) (ih : RB → Type) => RB` (the control) -/
def mnRWBad : Expr := .lam (.pi (c "RB") (c "RW")) (.lam (.pi (c "RB") type0) (c "RB"))
/-- under `[f]`: `∀ b : RB, RW.rec … mnRW (f b)` -/
def gRW : Expr := .pi (c "RB") (recRW mnRW (.app (.bvar 1) (.bvar 0)))
/-- `n : ∀ (f : RB → RW) (g : gRW), RW.rec … mn (RW.mk f) := fun f g => g`: needs ι on `RW.mk f`. -/
def defIotaRW (n : String) (mn : Expr) : FDecl :=
  defn n (.pi (.pi (c "RB") (c "RW")) (.pi gRW (recRW mn (.app (c "RW.mk") (.bvar 1)))))
    (.lam (.pi (c "RB") (c "RW")) (.lam gRW (.bvar 0)))
/-- `n : RT.rec.{2} (fun _ => Type) leaf (fun f ih => ih RB.b) (RT.node (fun _ => RT.leaf)) := ∀ p : Prop, p`:
two ι steps, the second on the inductive hypothesis's value. -/
def defTreeRT (n : String) (leaf : Expr) : FDecl :=
  defn n (Expr.mkAppN (c "RT.rec" [lvl 2])
      [.lam (c "RT") type0, leaf, .lam (.pi (c "RB") (c "RT")) (.lam (.pi (c "RB") type0) (.app (.bvar 0) (c "RB.b"))),
       .app (c "RT.node") (.lam (c "RB") (c "RT.leaf"))])
    (.pi prop (.bvar 0))

structure Case where
  name : String
  decls : Array FDecl
  want : String
  /-- A phrase the reason of a reject or a decline must contain. -/
  why : String := ""
  /-- A phrase the reason must not contain (0.4.0). -/
  whyNot : String := ""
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

/-! 0.4.0: the annotation functions and the identity test, directly
(two controls, and con-leche's `annIdent` cases). -/

def findIn (cs : List (Name × ConstInfo)) : Name → Option ConstInfo := fun n => cs.lookup n

def ciOutParam : ConstInfo := ⟨["u"], .pi (.sort u) (.sort u), .defn (.lam (.sort u) (.bvar 0))⟩
def ciOptParam : ConstInfo :=
  ⟨["u"], .pi (.sort u) (.pi (.bvar 0) (.sort u)), .defn (.lam (.sort u) (.lam (.bvar 0) (.bvar 1)))⟩
-- autoParam.{u} : (α : Sort u) → Lean.Syntax → Sort u := fun α _ => α, with Lean.Syntax.missing stored
def ciAutoParam : ConstInfo :=
  ⟨["u"], .pi (.sort u) (.pi (c "Lean.Syntax") (.sort u)), .defn (.lam (.sort u) (.lam (c "Lean.Syntax") (.bvar 1)))⟩
def ciMissing : ConstInfo := ⟨[], c "Lean.Syntax", .assumed⟩

def annCases : List (String × Bool) :=
  let A := prop
  let both := Expr.app (c "outParam" [lvl 1]) (Expr.mkAppN (c "optParam" [lvl 1]) [A, c "x"])
  let twoLv := Expr.app (c "outParam" [lvl 1, lvl 2]) A
  let optOne := Expr.app (c "optParam" [lvl 1]) A
  -- a parameter whose own Π domain carries an annotation inside: (f : outParam Type → Type)
  let specInner := spec "PI" [.pi outTy type0] [] (lvl 2) [] true
  [ ("consumeHeadAnn: outParam (optParam A x) is A, consuming outParam then optParam",
      Induct.consumeHeadAnn both == (A, ["outParam", "optParam"])),
    ("consumeHeadAnn: outParam at two levels is not consumed", Induct.consumeHeadAnn twoLv == (twoLv, [])),
    ("consumeHeadAnn: optParam with one argument is not consumed", Induct.consumeHeadAnn optOne == (optOne, [])),
    ("(7) a block with no annotation: the recursor and its rules unchanged, nothing consumed",
      Induct.consumeRecAnnW specD0 specD0.recType == (specD0.recType, []) &&
        specD0.rules.all (fun x => Induct.consumeRecAnnW specD0 x.rhs == (x.rhs, [])) &&
        Induct.annConsumedRec specMyEq == []),
    ("(8) nothing consumed inside a parameter's own Π domain (a false-reject probe)",
      Induct.annConsumedRec specInner == []),
    ("OP: outParam consumed once from the recursor's type and once from its rule",
      Induct.annConsumedRec specOP == ["outParam", "outParam"] &&
        Induct.consumeRecAnn specOP specOP.recType == specOPplain.recType),
    ("OF: optParam consumed from the minor premise (rule 2), and from the rule's minor and field (rules 2, 1)",
      Induct.annConsumedRec specOF == ["optParam", "optParam", "optParam"] &&
        Induct.consumeRecAnn specOF specOF.recType == specOFplain.recType &&
        specOF.rules.map (fun x => Induct.consumeRecAnn specOF x.rhs) == specOFplain.rules.map (·.rhs)),
    ("annIdentB: outParam stored as fun α => α", Induct.annIdentB (findIn [("outParam", ciOutParam)]) "outParam"),
    ("annIdentB: outParam stored as fun α => (fun x => x) α is not the identity",
      !Induct.annIdentB (findIn [("outParam", ⟨["u"], .pi (.sort u) (.sort u),
        .defn (.lam (.sort u) (.app (.lam (.sort u) (.bvar 0)) (.bvar 0)))⟩)]) "outParam"),
    ("annIdentB: outParam at two level parameters is not the identity",
      !Induct.annIdentB (findIn [("outParam", { ciOutParam with lparams := ["u", "v"] })]) "outParam"),
    ("annIdentB: outParam stored as an assumption (a declined definition) is not the identity",
      !Induct.annIdentB (findIn [("outParam", { ciOutParam with kind := .assumed })]) "outParam"),
    ("annIdentB: outParam not stored", !Induct.annIdentB (findIn []) "outParam"),
    ("annIdentB: optParam stored as fun α _ => α", Induct.annIdentB (findIn [("optParam", ciOptParam)]) "optParam"),
    ("annIdentB: optParam's value at arity 1 is not the identity at arity 2",
      !Induct.annIdentB (findIn [("optParam", ciOutParam)]) "optParam"),
    ("annIdentB: autoParam over Lean.Syntax, with Lean.Syntax.missing stored",
      Induct.annIdentB (findIn [("autoParam", ciAutoParam), ("Lean.Syntax.missing", ciMissing)]) "autoParam"),
    ("annIdentB: autoParam over Lean.Syntax, with no Lean.Syntax.missing stored",
      !Induct.annIdentB (findIn [("autoParam", ciAutoParam)]) "autoParam"),
    ("annIdentB: a name that is no annotation", !Induct.annIdentB (findIn [("id", ciOutParam)]) "id") ]

/-! 0.4.0: ι by K at the head, directly (`whnfCore`): the reduct, or the
term unchanged (no step), never a reject. -/

/-- `MyEq.rec.{2, 1} T x (fun b t => Type) Prop y major`, closed motive. -/
def recMyEqAt (T x y major : Expr) : Expr :=
  Expr.mkAppN (c "MyEq.rec" [lvl 2, lvl 1])
    [T, x, .lam T (.lam (myEq T x (.bvar 0)) type0), prop, y, major]

structure IotaCase where
  name : String
  Γ : List Expr
  t : Expr
  /-- The expected result of `whnfCore`; `none`: the term itself (no step). -/
  want : Option Expr

def iotaCases : List IotaCase := [
  { name := "ι by K: h : MyEq N N.z N.z reduces MyEq.rec … h to the minor premise",
    Γ := [myEq (c "N") (c "N.z") (c "N.z")], t := recMyEqAt (c "N") (c "N.z") (c "N.z") (.bvar 0), want := some prop },
  { name := "ι by K: h : MyEq D0 D0.a D0.b gives no step (the indices differ)",
    Γ := [myEq (c "D0") (c "D0.a") (c "D0.b")], t := recMyEqAt (c "D0") (c "D0.a") (c "D0.b") (.bvar 0), want := none },
  { name := "ι by K: an ill-typed major (N.z, of type N) gives no step, not a reject",
    Γ := [], t := recMyEqAt (c "N") (c "N.z") (c "N.z") (c "N.z"), want := none },
  { name := "ι by K: a major with no binder gives no step, not a reject",
    Γ := [], t := recMyEqAt (c "N") (c "N.z") (c "N.z") (.bvar 3), want := none } ]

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
  -- 0.5.0: this block was declined at its reflexive field until 0.4.0; the field is now checked, and the
  -- block's hand-written recursor record (N's, renamed) is rejected by the record comparison
  { name := "a reflexive field with a wrong recursor record is rejected at the records (declined until 0.4.0)",
    decls := #[handBlock "F" [("F.mk", .pi (.pi prop (c "F")) (c "F"), 1)]], want := "rejected",
    why := "F.rec's type is not the recursor generated from the block", whyNot := "reflexive field" },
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
  -- 0.4.0: annotations (six controls)
  { name := "an outParam parameter, outParam the identity, the file's recursor consumed: accepted, its rule fires",
    decls := #[blockN, defOutParam, withRec specOP specOPplain, defn "dOP" recOP (.pi prop (.bvar 0))],
    want := "accepted" },
  { name := "an outParam parameter with the file's recursor keeping the annotation (Lean never writes it): rejected",
    decls := #[defOutParam, block specOP], want := "rejected",
    why := "OP.rec's type is not the recursor generated from the block", whyNot := "consumes the annotation" },
  -- (0.6.0) the two below were a reject of the block and are now a decline of outParam's own declaration (the block's
  -- parameter `α : outParam Type` is then not known to be a sort, so its check declines before the records are compared)
  { name := "outParam δβ-equal to the identity but not its shape: its definition declines, and so does the block after it",
    decls := #[defOutParamBeta, withRec specOP specOPplain], want := "declined" },
  { name := "outParam δβ-equal to the identity but not its shape, alone: declined with the declared-name message",
    decls := #[defOutParamBeta], want := "declined", why := nameWhy "outParam" },
  { name := "a consumed annotation not stored as the identity (outParam declined before): the block is rejected with the identity message",
    decls := #[defOutParamBeta, withRec specOR specORplain], want := "rejected",
    why := "OR.rec's type is not the recursor generated from the block: it consumes the annotation outParam, which is not stored as the identity on its type argument" },
  { name := "outParam at two level parameters, the identity: declined",
    decls := #[defOutParam2], want := "declined", why := nameWhy "outParam" },
  { name := "a block that applies the two-level outParam at one level: rejected",
    decls := #[defOutParam2, withRec specOP specOPplain], want := "rejected", why := "universe parameters" },
  { name := "outParam not declared: rejected",
    decls := #[withRec specOP specOPplain], want := "rejected", why := "not declared before the block" },
  { name := "the recursor differing otherwise (a parameter at another universe): rejected with 0.3.2's message",
    decls := #[defOutParam, withRec specOP specOPother], want := "rejected",
    why := "OP.rec's type is not the recursor generated from the block", whyNot := "consumes the annotation" },
  { name := "an optParam parameter, optParam the identity: accepted",
    decls := #[defOptParam, withRec specOQ specOQplain], want := "accepted" },
  { name := "an optParam field (consumed in the minor premise and the rule): accepted",
    decls := #[blockN, defOptParam, withRec specOF specOFplain], want := "accepted" },
  { name := "an optParam field kept in the file's recursor: rejected",
    decls := #[blockN, defOptParam, block specOF], want := "rejected",
    why := "OF.rec's type is not the recursor generated from the block", whyNot := "consumes the annotation" },
  -- 0.4.0: ι by K
  { name := "a K-like block (MyEq, one constructor, no fields, in Prop) is accepted with the K flag",
    decls := #[blockMyEq], want := "accepted" },
  { name := "ι by K fires on a variable major h : MyEq α a a",
    decls := #[blockMyEq, defKFires], want := "accepted" },
  { name := "ι by K does not fire on h : MyEq α a b (a, b distinct variables)",
    decls := #[blockMyEq, defKDistinct], want := "declined", why := "ι did not fire: MyEq.rec" },
  { name := "a recursor with a field (not K-like) does not fire on a variable major (0.3.2's decline)",
    decls := #[blockTr, blockPW2, defPW2], want := "declined", why := "ι did not fire: PW2.rec" },
  -- 0.5.0: reflexive fields
  { name := "a reflexive block (RW.mk : (RB → RW) → RW) is accepted",
    decls := #[blockRB, block specRW], want := "accepted" },
  { name := "ι fires on RW.mk f (f a variable), through the inductive hypothesis's value under the field's telescope",
    decls := #[blockRB, block specRW, defIotaRW "dRW" mnRW], want := "accepted" },
  { name := "ι on RW.mk f: the control with another minor premise is rejected",
    decls := #[blockRB, block specRW, defIotaRW "dRWBad" mnRWBad], want := "rejected", why := "not the declared type" },
  { name := "ι twice on a closed tree (RT.node (fun _ => RT.leaf)), the second on the hypothesis's value",
    decls := #[blockRB, block specRT, defTreeRT "dRT" prop], want := "accepted" },
  { name := "ι twice on a closed tree: the control with Prop → Prop at the leaf is rejected",
    decls := #[blockRB, block specRT, defTreeRT "dRTBad" (.pi prop prop)], want := "rejected", why := "not the declared type" },
  { name := "a reflexive field with an index under its telescope (RV.mk : (x : RB) → ((y : RB) → RV y) → RV x) is accepted",
    decls := #[blockRB, block specRV], want := "accepted" },
  { name := "a proposition with a reflexive field whose telescope binder is above its universe ((Type → RA) → RA) is accepted",
    decls := #[block specRA], want := "accepted" },
  { name := "a reflexive field whose telescope binder is above the family's universe ((Type → RU) → RU, RU : Type) is rejected",
    decls := #[block specRU], want := "rejected", why := "the universe level of a field of constructor RU.mk is too big for RU" },
  -- (0.5.1) a reflexive field whose own binder is annotated: today's verdicts, a known difference from Lean
  { name := "KNOWN FALSE REJECT: (outParam N → RO) → RO with the recursor as Lean writes it (N in the hypothesis's binder; both referees accept it)",
    decls := #[blockN, defOutParam, blockROLean], want := "rejected",
    why := "RO.rec's type is not the recursor generated from the block", whyNot := "consumes the annotation" },
  { name := "(outParam N → RO) → RO with the annotation kept in the hypothesis, outParam the identity: accepted (Lean never writes it and accepts it)",
    decls := #[blockN, defOutParam, block specRO], want := "accepted" },
  { name := "a non-positive field ((RN → RB) → RN) is rejected",
    decls := #[blockRB, block specRN], want := "rejected", why := "a constructor field has a non-positive occurrence of RN" },
  -- bounds
  { name := "the budget runs out", decls := #[defn "id" idType (.lam (.sort u) (.lam (.bvar 0) (.bvar 0))) ["u"]],
    want := "declined", why := "budget", budget := 5 },
  { name := "a term 1500 binders deep is checked", decls := #[defn "d" prop (piChain 1500 (.bvar 0))],
    want := "accepted", budget := 100000000 },
  { name := "a term 5000 binders deep declines at the depth bound", decls := #[defn "d" prop (piChain 5000 (.bvar 0))],
    want := "declined", why := "depth", budget := 100000000 }
]

/-! 0.6.0: a declaration of one of the four names Lean's kernel removes from binder types is declined unless it is a
definition stored as the identity, used or not (`Induct.annNameWhy`). -/

/-- `n.{u} : Sort u → Sort u := fun α => α → α`: well typed, not the identity. -/
def arrDef (n : String) : FDecl := defn n (.pi (.sort u) (.sort u)) (.lam (.sort u) (.pi (.bvar 0) (.bvar 1))) ["u"]
/-- `n.{u} : (α : Sort u) → α → Sort u := fun α _ => α → α`. -/
def arrDef2 (n : String) : FDecl :=
  defn n (.pi (.sort u) (.pi (.bvar 0) (.sort u))) (.lam (.sort u) (.lam (.bvar 0) (.pi (.bvar 1) (.bvar 2)))) ["u"]
def outWith (lps : List Name) (ty v : Expr) : FDecl := defn "outParam" ty v lps
def taut : Expr := .pi prop (.pi (.bvar 0) (.bvar 1))
def tautPf : Expr := .lam prop (.lam (.bvar 0) (.bvar 0))
def specFormer (n : String) : IndSpec := spec n [] [] (lvl 1) [⟨n ++ ".mk", [], []⟩] true
def specCtor (n : String) : IndSpec := spec "C0" [] [] (lvl 1) [⟨"C0.a", [], []⟩, ⟨n, [], []⟩] true
def badRec (S : IndSpec) : FDecl :=
  let r := recsOf S
  Recs.decl { r with r := { r.r with c := { r.r.c with type := prop } } }
/-- `Lean.Syntax : Type` with the one constructor `Lean.Syntax.missing` (Lean's own has more and is a nested block,
which the front door declines; the test of `autoParam` asks only for this constant), and the prelude's `autoParam`. -/
def blockSyn : FDecl := block (spec "Lean.Syntax" [] [] (lvl 1) [⟨"Lean.Syntax.missing", [], []⟩] true)
def defAutoParam : FDecl := defn "autoParam" (.pi (.sort u) (.pi (c "Lean.Syntax") (.sort u)))
  (.lam (.sort u) (.lam (c "Lean.Syntax") (.bvar 1))) ["u"]
def defSemiOutParam : FDecl := defn "semiOutParam" (.pi (.sort u) (.sort u)) (.lam (.sort u) (.bvar 0)) ["u"]
/-- `OP` with the parameter domain `dom`, its recursor's records those of `OP` at `Type` (the annotation consumed). -/
def opAt (dom : Expr) : FDecl :=
  withRec (spec "OP" [dom] [] (lvl 1) [⟨"OP.mk", [.ordinary (.bvar 0)], []⟩] true) specOPplain

def nameCases : List Case :=
  let ty1 : Expr := .pi (.sort u) (.sort u)
  let arr : Expr := .lam (.sort u) (.pi (.bvar 0) (.bvar 1))
  let tt : Expr := .pi type0 type0
  let d (name : String) (ds : Array FDecl) (n : String) : Case := { name, decls := ds, want := "declined", why := nameWhy n }
  let a (name : String) (ds : Array FDecl) : Case := { name, decls := ds, want := "accepted" }
  let r (name : String) (ds : Array FDecl) (why : String) : Case :=
    { name, decls := ds, want := "rejected", why, whyNot := "is a name Lean's kernel removes" }
  [ d "outParam := fun α => α → α, used by nothing: declined" #[arrDef "outParam"] "outParam",
    d "semiOutParam := fun α => α → α: declined" #[arrDef "semiOutParam"] "semiOutParam",
    d "optParam := fun α _ => α → α: declined" #[arrDef2 "optParam"] "optParam",
    d "autoParam := fun α _ => α → α: declined" #[arrDef2 "autoParam"] "autoParam",
    a "the control name myParam := fun α => α → α: accepted" #[arrDef "myParam"],
    d "outParam : Type → Type (no level parameter) := fun α => α → α: declined"
      #[outWith [] tt (.lam type0 (.pi (.bvar 0) (.bvar 1)))] "outParam",
    d "outParam : Type → Type (no level parameter), the identity: declined" #[outWith [] tt (.lam type0 (.bvar 0))] "outParam",
    d "outParam at two level parameters := fun α => α → α: declined" #[outWith ["u", "v"] ty1 arr] "outParam",
    d "outParam with optParam's identity (two arguments): declined"
      #[outWith ["u"] (.pi (.sort u) (.pi (.bvar 0) (.sort u))) (.lam (.sort u) (.lam (.bvar 0) (.bvar 1)))] "outParam",
    d "optParam with outParam's identity (one argument): declined" #[defn "optParam" ty1 (.lam (.sort u) (.bvar 0)) ["u"]] "optParam",
    d "outParam := fun α => α → α after an accepted block: declined" #[blockN, arrDef "outParam"] "outParam",
    d "a theorem named outParam: declined" #[thm "outParam" taut tautPf] "outParam",
    d "an inductive type named outParam: declined" #[block (specFormer "outParam")] "outParam",
    d "an inductive type named autoParam: declined" #[block (specFormer "autoParam")] "autoParam",
    d "a constructor named semiOutParam: declined" #[block (specCtor "semiOutParam")] "semiOutParam",
    d "a constructor named optParam: declined" #[block (specCtor "optParam")] "optParam",
    a "the controls: a theorem, a type and a constructor of other names: accepted"
      #[thm "t" taut tautPf, block (specFormer "myParam"), block (specCtor "C0.myParam")],
    r "an ill-typed definition named outParam: rejected" #[outWith ["u"] ty1 prop] "the value's type is not the declared type",
    r "an ill-typed theorem named outParam: rejected" #[thm "outParam" taut prop] "the value's type is not the declared type",
    r "an ill-typed block named outParam: rejected" #[badRec (specFormer "outParam")] "outParam.rec",
    a "outParam as Lean declares it, with a block that consumes it: accepted" #[defOutParam, opAt outTy],
    a "semiOutParam as Lean declares it, with a block that consumes it: accepted"
      #[defSemiOutParam, opAt (.app (c "semiOutParam" [lvl 2]) type0)],
    a "optParam as Lean declares it, with a block that consumes it: accepted" #[defOptParam, opAt optTy],
    a "autoParam as Lean declares it (over Lean.Syntax), with a block that consumes it: accepted"
      #[blockSyn, defAutoParam, opAt (Expr.mkAppN (c "autoParam" [lvl 2]) [type0, c "Lean.Syntax.missing"])],
    d "autoParam over a type with no stored .missing: declined (annIdentB's verdict; Lean accepts it, a known wrong refusal)"
      #[blockN, defn "autoParam" (.pi (.sort u) (.pi (c "N") (.sort u))) (.lam (.sort u) (.lam (c "N") (.bvar 1))) ["u"]]
      "autoParam" ]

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
  -- (0.6.0) 0.5.3 accepted these two files; official Lean 4.36.0 rejects their form
  { name := "exit code: outParam := fun α => α → α, then (outParam N → RO) → RO with the annotation kept",
    decls := #[blockN, arrDef "outParam", block specRO], want := 2 },
  { name := "exit code: the same, then a definition at the kept recursor's type",
    decls := #[blockN, arrDef "outParam", block specRO, defn "useRec" specRO.recType (c "RO.rec" [.param "u_1"]) ["u_1"]],
    want := 2 },
  { name := "exit code: the control, outParam the identity",
    decls := #[blockN, defOutParam, block specRO, defn "useRec" specRO.recType (c "RO.rec" [.param "u_1"]) ["u_1"]],
    want := 0 },
  { name := "exit code: a definition, an empty inductive block (declined, no members) and a theorem",
    decls := #[exitDef, emptyBlock, exitThm], want := 2 }
]

/-! ## (0.5.2) The escape of every control character, and the declarations before a stopped rewrite

The table and the cases are the same text as in proved-core's `ProvedCoreTests/UnitTests.lean`. -/

section Report

def named (n : String) (ok : Bool) : FDecl :=
  thm n (.pi prop (.pi (.bvar 0) (.bvar 1))) (if ok then .lam prop (.lam (.bvar 0) (.bvar 0)) else prop)
def reportOf (ds : Array FDecl) : Summary := summarize (runDecls ds 1000000) true

/-- What the escape must print (each kind of character it changes, the ones beside the ranges, which it must
not change, and the pairs a weaker escape would print alike). -/
def escapeTable : List (String × String) :=
  [("a\\b", "a\\\\b"), ("a\nb", "a\\nb"), ("a\\nb", "a\\\\nb"), ("a\rb", "a\\rb"), ("a\tb", "a\\u{9}b"),
   ("\x1b[2K", "\\u{1b}[2K"), ("\\u{1b}[2K", "\\\\u{1b}[2K"), ("\x00", "\\u{0}"), ("\x1f", "\\u{1f}"), ("\x7f", "\\u{7f}"),
   ("\u0080", "\\u{80}"), ("\u0085", "\\u{85}"), ("\u009b1G", "\\u{9b}1G"), ("\u009f", "\\u{9f}"),
   ("\u2028\u2029", "\\u{2028}\\u{2029}"), ("\u202a\u202e", "\\u{202a}\\u{202e}"), ("\u2066\u2069", "\\u{2066}\\u{2069}"),
   ("\u061c\u200b\u200e\u200f", "\\u{61c}\\u{200b}\\u{200e}\\u{200f}"), ("\u2060\u2065\u206a\u206f\ufeff", "\\u{2060}\\u{2065}\\u{206a}\\u{206f}\\u{feff}"),
   (" ~\u00a0\u061b\u061d\u200a\u2010\u2027\u202f\u205f\u2070\ufefe\uff00", " ~\u00a0\u061b\u061d\u200a\u2010\u2027\u202f\u205f\u2070\ufefe\uff00"),
   ("PM.«1x» ✱9 ⊢ ι", "PM.«1x» ✱9 ⊢ ι"), ("", "")]

/-- The code points the escape changes, written out here, not read from the program. -/
def escapedPoints : List Nat :=
  List.range 32 ++ [92] ++ (List.range 33).map (· + 127) ++ [0x061C, 0x200B, 0x200C, 0x200D, 0x200E, 0x200F, 0x2028, 0x2029,
    0x202A, 0x202B, 0x202C, 0x202D, 0x202E, 0x2060, 0x2061, 0x2062, 0x2063, 0x2064, 0x2065, 0x2066, 0x2067, 0x2068, 0x2069,
    0x206A, 0x206B, 0x206C, 0x206D, 0x206E, 0x206F, 0xFEFF]

/-- Does a printed line hold a character it must not hold raw? -/
def holdsRaw (s : String) : Bool := s.any fun c => c != '\\' && escapedPoints.contains c.toNat

/-- A name that holds line breaks, terminal sequences (cursor up, erase the line, conceal) and the text of an
accepting summary line. -/
def forgedSummary : String :=
  "ACCEPTED: all 6 declarations (1 definitions and theorems, 5 members of 2 inductive blocks; theorems accepted: 1 of 1)"
def forgingName : String :=
  "x\n" ++ forgedSummary ++ "\r\x1b[1A\x1b[2K" ++ forgedSummary ++ "\n\x7f\u0085\u202e\x1b[8m"

/-- The report's cases: (name, holds). `named n ok` is a theorem named `n`, true and proved when `ok`, else with a
value of another type; `reportOf` runs the core and summarizes with `--list`. -/
def reportCases : List (String × Bool) :=
  let one (n : Nat) : String := (Char.ofNat n).toString
  let points := List.range 0x3000 ++ [0xFEFE, 0xFEFF, 0xFF00, 0xE0001, 0x10FFFF]
  let back (s : String) : Bool := unescapeLine (escapeLine s) == s
  let forged := reportOf #[named forgingName false]
  let printed := renderLines forged
  let stopped (ds : Array Checker.Translate.FDecl) : Summary := checkTranslated (.error ⟨"why", none, ds⟩) true 1000000
  let declined (s : Summary) : Bool :=
    s.code == 2 && s.first == "DECLINED: a projection could not be rewritten: why" && s.detail.isEmpty
  [ ("escape: the table's lines", escapeTable.all fun (s, w) => escapeLine s == w),
    ("escape: of the characters below U+3000 and five above, exactly the listed ones change",
      points.all fun n => (escapeLine (one n) != one n) == escapedPoints.contains n),
    ("escape: undone exactly on each of those characters, alone and beside backslashes",
      (points.all fun n => back (one n) && back ("\\" ++ one n ++ "\\u{1b}\\")) && escapeTable.all fun (s, _) => back s),
    ("escape: no printed character is one it must not print raw", points.all fun n => !holdsRaw (escapeLine (one n))),
    ("forging name, control: unescaped, a physical line reads as an accepting summary",
      (("\n".intercalate (forged.first :: forged.detail)).splitOn "\n").any (·.startsWith forgedSummary) &&
        (forged.first :: forged.detail).any holdsRaw),
    ("forging name: rejected", forged.code == 1 && forged.first.startsWith "REJECTED: theorem "),
    ("forging name: one physical line per report line, none beginning ACCEPTED:, no raw character",
      (("\n".intercalate printed).splitOn "\n").length == forged.detail.length + 1 &&
        printed.all fun l => !l.startsWith "ACCEPTED: " && !holdsRaw l),
    ("forging name: the first printed line",
      (printed.headD "").startsWith ("REJECTED: theorem x\\n" ++ forgedSummary ++ "\\r\\u{1b}[1A\\u{1b}[2K" ++
        forgedSummary ++ "\\n\\u{7f}\\u{85}\\u{202e}\\u{1b}[8m: ")),
    ("stopped rewrite: a false theorem before the projection is rejected",
      (stopped #[named "bad" false]).code == 1 && (stopped #[named "bad" false]).first.startsWith "REJECTED: theorem bad: "),
    ("stopped rewrite: a false theorem after a true one is rejected, the true one listed",
      (stopped #[named "good" true, named "bad" false]).code == 1 &&
        (stopped #[named "good" true, named "bad" false]).detail.contains "ACCEPTED theorem good"),
    ("stopped rewrite: true theorems before it, or none: declined with the one line",
      declined (stopped #[named "good" true]) && declined (stopped #[])) ]

end Report

end CoreTests

open CoreTests in
def main : IO UInt32 := do
  let mut bad := 0
  for t in cases ++ nameCases do
    let rep := runDecls t.decls t.budget
    let (got, why) := verdictOf rep
    let ok := got == t.want && (t.why.isEmpty || (why.splitOn t.why).length > 1) &&
      (t.whyNot.isEmpty || (why.splitOn t.whyNot).length == 1)
    unless ok do bad := bad + 1
    IO.println s!"CASE {if ok then "pass" else "FAIL"} {t.name}: want {t.want}{if t.why.isEmpty then "" else s!" ({t.why})"}{if t.whyNot.isEmpty then "" else s!" (not: {t.whyNot})"}, got {got}{if why.isEmpty then "" else ": " ++ why}"
  for (name, ok) in annCases ++ reportCases do
    unless ok do bad := bad + 1
    IO.println s!"CASE {if ok then "pass" else "FAIL"} {name}"
  let iotaRep := runDecls #[blockN, blockD0, blockMyEq] 1000000
  let iotaSetup := iotaRep.lines.all fun l => match l.verdict with | .accepted => true | _ => false
  for t in iotaCases do
    let want := t.want.getD t.t
    let got := match runCM 1000000 (Typing.whnfCore iotaRep.env fuel t.Γ t.t) with
      | .ok e => if e == want then "as expected" else s!"another term (the input unchanged: {e == t.t})"
      | .error e => s!"error: {e.msg}"
    let ok := iotaSetup && got == "as expected"
    unless ok do bad := bad + 1
    IO.println s!"CASE {if ok then "pass" else "FAIL"} {t.name}: want {if t.want.isSome then "the reduct" else "no step"}, got {got}{if iotaSetup then "" else " (a setup declaration was not accepted)"}"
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
  let total := cases.length + nameCases.length + annCases.length + reportCases.length + iotaCases.length + eqCases.length + exitCases.length
  IO.println s!"core tests: {total - bad} of {total} pass"
  pure (if bad == 0 then 0 else 1)
