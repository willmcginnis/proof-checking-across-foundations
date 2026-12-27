/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of zf-wider 0.4.0.
-/
import ZfWider.Decide

/-!
# The check takes what it should and refuses what it must

Each declaration beside a twin that differs in the one respect that matters. All by kernel evaluation. The condition says nothing about typing: these declarations are
measured, not checked; their declared types are placeholders where nothing depends on them.
-/

namespace ZfWiderTests

open Fragment ZfStages.Wider

abbrev c (n : Name) : Expr := .const n []
def ty : Expr := .sort (.succ .zero)
def prop : Expr := .sort .zero

/-- A plain block in `Type`, without indices. -/
def block (name : Name) (params : List Expr) (ctors : List CtorSpec) (large : Bool) : Decl :=
  .ind { name := name, lparams := [], params := params, indices := [], sort := .succ .zero, ctors := ctors, recName := name ++ ".rec", large := large, elim := "u" }

/-- `N : Type` with two constructors, `z` and `s`, `lt : N → N → Prop`, and a definition whose value passes `e` to a function. -/
def nat : Decl := block "N" [] [⟨"z", [], []⟩, ⟨"s", [.reflexive [] []], []⟩] true
def lt : Decl := .defn "lt" ⟨[], .pi (c "N") (.pi (c "N") prop), .defn (.lam (c "N") (.lam (c "N") (c "True")))⟩
def fam : Decl := .defn "fam" ⟨[], .pi (c "N") ty, .defn (.lam (c "N") (c "N"))⟩
def passes (e : Expr) : Decl := .defn "passes" ⟨[], ty, .defn (.app (c "id") e)⟩

/-- `Decidable (p : Prop) : Type`, its two constructors with a proof each. -/
def decidable : Decl := block "D" [prop] [⟨"no", [.ordinary (.app (c "Not") (.bvar 0))], []⟩, ⟨"yes", [.ordinary (.bvar 0)], []⟩] true
def not : Decl := .defn "Not" ⟨[], .pi prop prop, .defn (.lam prop (.bvar 0))⟩

abbrev ps : List (Name × Nat) := [("lt", 2), ("Not", 1)]
abbrev chk (gs : List Name) (ds : List Decl) : Bool := declsShapeB ps gs [] ds

/-- The declarations by themselves are taken: what is refused below is refused for the term that is passed. -/
example : chk [] [nat, lt, fam, not, decidable] = true := by decide +kernel

/-! ## The body is a proposition -/

/-- `(x : N) → lt x x`, passed as a value. -/
def e₁ : Expr := .pi (c "N") (.app (.app (c "lt") (.bvar 0)) (.bvar 0))
example : chk [] [nat, lt, passes e₁] = true := by decide +kernel
/-- zf-stages' condition refuses it. -/
example : ZfStages.declsShapeB [nat, lt, passes e₁] = false := by decide +kernel
/-- With a family of types in the place of the proposition it is refused. -/
example : chk [] [nat, fam, passes (.pi (c "N") (.app (c "fam") (.bvar 0)))] = false := by decide +kernel
/-- With an argument missing it is a predicate, not a proposition. -/
example : chk [] [nat, lt, passes (.pi (c "N") (.app (c "lt") (.bvar 0)))] = false := by decide +kernel
/-- And where the list does not name it. -/
example : declsShapeB [] [] [] [nat, lt, passes e₁] = false := by decide +kernel

/-! ## The domain is a proposition -/

/-- `(h : lt z z) → g h`, the body speaking of `h`. -/
def e₂ (dom : Expr) : Expr := .pi dom (.app (c "g") (.bvar 0))
example : chk [] [nat, lt, passes (e₂ (.app (.app (c "lt") (c "z")) (c "z")))] = true := by decide +kernel
example : chk [] [nat, lt, passes (e₂ (c "N"))] = false := by decide +kernel

/-! ## One bound, plain from the form -/

/-- `(x : N) → D (lt x x)`. -/
def e₃ : Expr := .pi (c "N") (.app (c "D") (.app (.app (c "lt") (.bvar 0)) (.bvar 0)))
example : chk ["D"] [nat, lt, not, decidable, passes e₃] = true := by decide +kernel
/-- Not without the growth. -/
example : chk [] [nat, lt, not, decidable, passes e₃] = false := by decide +kernel
/-- Not before the block. -/
example : chk ["D"] [nat, lt, not, passes e₃, decidable] = false := by decide +kernel
/-- `(x : N) → lt x x → N`: the function space over at most one point, into one set. -/
example : chk [] [nat, lt, passes (.pi (c "N") (.pi (.app (.app (c "lt") (.bvar 0)) (.bvar 0)) (c "N")))] = true := by decide +kernel
/-- `(x : N) → fam x → N`: refused, since the form of `fam x` does not show that its values have one bound (here they have one, `N`). -/
example : chk [] [nat, fam, passes (.pi (c "N") (.pi (.app (c "fam") (.bvar 0)) (c "N")))] = false := by decide +kernel
/-- The family of all products is refused as before: `fun (A : Type) (B : A → Type) => (a : A) → B a`. -/
example : chk [] [.defn "products" ⟨[], .pi ty (.pi (.pi (.bvar 0) ty) ty),
    .defn (.lam ty (.lam (.pi (.bvar 0) ty) (.pi (.bvar 1) (.app (.bvar 1) (.bvar 0)))))⟩] = false := by decide +kernel

/-! ## Fields -/

/-- A pair of a value and something about it, in `Type`. -/
def pair (snd : Expr) : Decl := block "P" [] [⟨"mk", [.ordinary snd, .ordinary (c "N")], []⟩] false
/-- `Fin`: a proof about the value. -/
example : chk [] [nat, lt, pair (.app (.app (c "lt") (.bvar 0)) (c "z"))] = true := by decide +kernel
/-- A dependent pair with data: refused. -/
example : chk [] [nat, fam, pair (.app (c "fam") (.bvar 0))] = false := by decide +kernel
/-- A field that is a function into the type itself (an infinitely branching tree) is refused. -/
example : chk [] [nat, block "T" [] [⟨"sup", [.reflexive [c "N"] []], []⟩] true] = false := by decide +kernel

/-! ## Lists that lie are refused -/

/-- `fam : N → Type` said to be a proposition. -/
example : declsShapeB [("fam", 1)] [] [] [nat, fam] = false := by decide +kernel
/-- `lt` with a wrong number of arguments. -/
example : declsShapeB [("lt", 1)] [] [] [nat, lt] = false := by decide +kernel
/-- A constant on the list `one` from the beginning. -/
example : declsShapeB [] [] [("fam", 1)] [nat, fam] = false := by decide +kernel

/-! ## What may grow -/

/-- `G (n : N) : Type` with one field. -/
def oneField (f : Expr) : Decl := block "G" [c "N"] [⟨"g", [.ordinary f], []⟩] false
def zz : Expr := .app (.app (c "lt") (c "z")) (c "z")
/-- A family whose field is a proof goes on the list, one whose field is a datum does not, though asked to. -/
example : growB ps ["G"] [] (oneField zz) = some ("G", 1) := by decide +kernel
example : growB ps ["G"] [] (oneField (c "N")) = none := by decide +kernel
/-- And so `(x : N) → G x`, passed as a value, is taken after the first and refused after the second. -/
def e₄ : Expr := .pi (c "N") (.app (c "G") (.bvar 0))
example : chk ["G"] [nat, lt, oneField zz, passes e₄] = true := by decide +kernel
example : chk ["G"] [nat, lt, oneField (c "N"), passes e₄] = false := by decide +kernel
example : chk ["G"] [nat, lt, oneField (c "N")] = true := by decide +kernel
/-- A pair of a datum and a proof does not grow, nor does a recursive type. -/
example : growB ps ["P"] [] (pair (.app (.app (c "lt") (.bvar 0)) (c "z"))) = none := by decide +kernel
example : growB ps ["N"] [] nat = none := by decide +kernel
example : growB ps ["D"] [] decidable = some ("D", 1) := by decide +kernel

end ZfWiderTests
