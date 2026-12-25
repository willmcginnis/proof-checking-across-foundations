/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.9.0 (2026-12-23): arithmetic, characters and strings by con-leche's rules.
-/
import ProvedCore.Numbers.Eval
import ProvedCore.Numbers.Chars

/-!
# String literals: what they are read as, and their characters

con-leche's terms have no literal, so a reader has to write a string literal as a term. Lean's kernel unfolds one to
`String.ofList` of the list of its characters, each `Char.ofNat` of its code; `strLit` is that term, with the codes
written as number literals are (`numLit`). `strDenote_strLit`: read with those constants as what their names say, the
term stands for the string. The codes of a Lean string are always valid (`char_valid`), so the other branch of
`Char.ofNat` (a code that is no character becomes the default character) is never taken for a literal.

The functions `numDenote`, `charsDenote` and `strDenote` say what a term stands for in the theorem, and are not for running: they walk a term as a
tree.

`CharOk.check` asks the environment for what `charOfNat_red` needs, and `charRed` takes the step. Without it the core's ordinary reduction can take the same step by many rules, once `Nat.ble` is
computed (`boolRed`).
-/

namespace ProvedCore.Numbers

open Fragment hiding Infer Red DefEq DefEqLams DefEqIn
open Sw

variable [Switch]

/-! ## The reading -/

/-- A character of a literal. -/
def charLit (c : Char) : Expr := .app (.const "Char.ofNat" []) (numLit c.toNat)

/-- The list of characters of a literal. -/
def charsLit : List Char → Expr
  | [] => .app (.const "List.nil" [.zero]) (.const "Char" [])
  | c :: cs => app3 (.const "List.cons" [.zero]) (.const "Char" []) (charLit c) (charsLit cs)

/-- The term for the string literal `s`: what Lean's kernel unfolds the literal to. -/
def strLit (s : String) : Expr := .app (.const "String.ofList" []) (charsLit s.toList)

/-- The number a term built from `Nat.zero`, `Nat.succ`, `Nat.add`, `Nat.mul` stands for, when they are read so. -/
def numDenote : Expr → Option Nat
  | .const "Nat.zero" [] => some 0
  | .app (.const "Nat.succ" []) a => (numDenote a).map (· + 1)
  | .app (.app (.const "Nat.add" []) a) b => (numDenote a).bind fun x => (numDenote b).map (x + ·)
  | .app (.app (.const "Nat.mul" []) a) b => (numDenote a).bind fun x => (numDenote b).map (x * ·)
  | _ => none

/-- The characters a term stands for, `Char.ofNat`, `List.cons` and `List.nil` read as what their names say. -/
def charsDenote : Expr → Option (List Char)
  | .app (.const "List.nil" [.zero]) (.const "Char" []) => some []
  | .app (.app (.app (.const "List.cons" [.zero]) (.const "Char" [])) (.app (.const "Char.ofNat" []) n)) l =>
    (numDenote n).bind fun k => (charsDenote l).map (Char.ofNat k :: ·)
  | _ => none

def strDenote : Expr → Option String
  | .app (.const "String.ofList" []) l => (charsDenote l).map String.ofList
  | _ => none

omit [Switch] in
theorem numDenote_succChain : ∀ n, numDenote (succChain n) = some n
  | 0 => by simp only [succChain, numDenote]
  | n + 1 => by simp only [succChain, numDenote, numDenote_succChain n, Option.map_some]

omit [Switch] in
theorem numDenote_numLit (n : Nat) : numDenote (numLit n) = some n := by
  rw [numLit]
  split
  · simp only [numDenote, numDenote_succChain, numDenote_numLit (n / 257), Option.bind_some, Option.map_some]
    rw [Nat.div_add_mod]
  · exact numDenote_succChain n
termination_by n
decreasing_by omega

omit [Switch] in
theorem charsDenote_charsLit : ∀ cs, charsDenote (charsLit cs) = some cs
  | [] => by simp only [charsLit, charsDenote]
  | c :: cs => by
    simp only [charsLit, charLit, charsDenote, numDenote_numLit, charsDenote_charsLit cs, Option.bind_some,
      Option.map_some, Char.ofNat_toNat]

omit [Switch] in
/-- **The term of a string literal stands for the string.** -/
theorem strDenote_strLit (s : String) : strDenote (strLit s) = some s := by
  simp only [strLit, strDenote, charsDenote_charsLit, Option.map_some, String.ofList_toList]

omit [Switch] in
/-- Every character of a Lean string has a valid code. -/
theorem char_valid (c : Char) : c.toNat.isValidChar := c.valid

/-- So a character of a literal head-reduces to `Char.mk` of its code. -/
theorem charLit_red {env : Env} {Γ : List Expr} (h : CharOk env) (c : Char) :
    ERed env Γ (charLit c) (charE (numLit c.toNat) (validProof (numLit c.toNat) c.toNat)) :=
  charOfNat_red h (numLit_num h.toMulOk _) (char_valid c)

/-! ## The step, computed -/

variable {env : Env}

/-- Has the environment what `charOfNat_red` asks of `Char.ofNat` and of what it decides with? `N` as
`NumEnv.check` gives it. -/
def CharOk.check (look : Look env) (N : NumEnv env) : Option (PLift (CharOk env)) := do
  let ⟨b⟩ ← N.ble
  let ⟨m⟩ ← N.mul
  let ⟨a1⟩ ← isInd? look "Bool" boolIPs 0 boolSort
  let ⟨a2⟩ ← isConst? look "Bool.true" boolIPs boolC1T
  let ⟨a3⟩ ← isConst? look "Bool.false" boolIPs boolC0T
  let ⟨a4⟩ ← isRec? look "Bool.rec" boolRPs boolRT 0 2 [("Bool.false", 0, boolR0), ("Bool.true", 0, boolR1)]
  let ⟨a5⟩ ← isDef? look "Bool.casesOn" boolCasesPs boolCasesV
  let ⟨a6⟩ ← isDef? look "Bool.decEq.match_1" boolDecEqMatchPs boolDecEqMatchV
  let ⟨a7⟩ ← isDef? look "Bool.decEq" boolDecEqPs boolDecEqV
  let ⟨a8⟩ ← isDef? look "instDecidableEqBool" instDecEqBoolPs instDecEqBoolV
  let ⟨b1⟩ ← isInd? look "Decidable" decIPs 1 decSort
  let ⟨b2⟩ ← isConst? look "Decidable.isFalse" decIPs decC0T
  let ⟨b3⟩ ← isConst? look "Decidable.isTrue" decIPs decC1T
  let ⟨b4⟩ ← isRec? look "Decidable.rec" decRPs decRT 1 2 [("Decidable.isFalse", 1, decR0), ("Decidable.isTrue", 1, decR1)]
  let ⟨b5⟩ ← isDef? look "Decidable.casesOn" decCasesPs decCasesV
  let ⟨b6⟩ ← isDef? look "dite" ditePs diteV
  let ⟨c1⟩ ← isInd? look "LE" leIPs 1 leSort
  let ⟨c2⟩ ← isConst? look "LE.mk" leIPs leC0T
  let ⟨c3⟩ ← isRec? look "LE.rec" leRPs leRT 1 1 [("LE.mk", 1, leR0)]
  let ⟨c4⟩ ← isDef? look "LE.le" leLePs leLeV
  let ⟨c5⟩ ← isDef? look "instLENat" instLENatPs instLENatV
  let ⟨d1⟩ ← isInd? look "LT" ltIPs 1 ltSort
  let ⟨d2⟩ ← isConst? look "LT.mk" ltIPs ltC0T
  let ⟨d3⟩ ← isRec? look "LT.rec" ltRPs ltRT 1 1 [("LT.mk", 1, ltR0)]
  let ⟨d4⟩ ← isDef? look "LT.lt" ltLtPs ltLtV
  let ⟨d5⟩ ← isDef? look "instLTNat" instLTNatPs instLTNatV
  let ⟨d6⟩ ← isDef? look "Nat.lt" natLtPs natLtV
  let ⟨e1⟩ ← isDef? look "Nat.decLe" decLePs decLeV
  let ⟨e2⟩ ← isDef? look "Nat.decLt" decLtPs decLtV
  let ⟨f1⟩ ← isDef? look "instDecidableAnd.match_1" decAndMatchPs decAndMatchV
  let ⟨f2⟩ ← isDef? look "instDecidableAnd" decAndPs decAndV
  let ⟨f3⟩ ← isDef? look "instDecidableOr" decOrPs decOrV
  let ⟨f4⟩ ← isDef? look "Nat.isValidChar" isValidCharPs isValidCharV
  let ⟨f5⟩ ← isDef? look "Char.ofNatAux" charOfNatAuxPs charOfNatAuxV
  let ⟨f6⟩ ← isDef? look "Char.ofNat" charOfNatPs charOfNatV
  let d : DecOk env :=
    ⟨b, a1, a2, a3, a4, a5, a6, a7, a8, b1, b2, b3, b4, b5, b6, c1, c2, c3, c4, c5, d1, d2, d3, d4, d5, d6, e1, e2⟩
  pure ⟨{ toDecOk := d, toOfNatOk := m.toOfNatOk, am := m.am, af := m.af, a := m.a, mm := m.mm, mf := m.mf, m := m.m,
          dm := f1, dand := f2, dor := f3, valid := f4, aux := f5, char := f6 }⟩

section
variable {env' : Env} (H : Extends env env')
include H

omit [Switch] in
theorem DecOk.mono (h : DecOk env) : DecOk env' :=
  ⟨h.toBleOk.mono H, h.bind.mono H, h.btrue.mono H, h.bfalse.mono H, h.brecr.mono H, h.bcases.mono H, h.bdm.mono H,
    h.bd.mono H, h.bdi.mono H, h.dind.mono H, h.dfalse.mono H, h.dtrue.mono H, h.drecr.mono H, h.dcases.mono H,
    h.dite.mono H, h.leInd.mono H, h.leMk.mono H, h.leRec.mono H, h.leLe.mono H, h.leInst.mono H, h.ltInd.mono H,
    h.ltMk.mono H, h.ltRec.mono H, h.ltLt.mono H, h.ltInst.mono H, h.natLt.mono H, h.decLe.mono H, h.decLt.mono H⟩

omit [Switch] in
theorem CharOk.mono (h : CharOk env) : CharOk env' :=
  let m := h.toMulOk.mono H
  { toDecOk := h.toDecOk.mono H, toOfNatOk := m.toOfNatOk, am := m.am, af := m.af, a := m.a, mm := m.mm, mf := m.mf,
    m := m.m, dm := h.dm.mono H, dand := h.dand.mono H, dor := h.dor.mono H, valid := h.valid.mono H,
    aux := h.aux.mono H, char := h.char.mono H }

end

/-- A term to be built: constants and applications around terms already there. -/
inductive Skel (T : Type) where
  | leaf (t : T)
  | const (c : Name) (ls : List Level)
  | app (f a : Skel T)

variable {T : Type} [TermLike T]

def Skel.expr : Skel T → Expr
  | .leaf t => TermLike.toExpr t
  | .const c ls => .const c ls
  | .app f a => .app f.expr a.expr

def Skel.build : (s : Skel T) → {t : T // TermLike.toExpr t = s.expr}
  | .leaf t => ⟨t, rfl⟩
  | .const c ls => TermLike.mkConst c ls
  | .app f a =>
    let ⟨f', hf⟩ := f.build
    let ⟨a', ha⟩ := a.build
    let ⟨t, ht⟩ := TermLike.mkApp f' a'
    ⟨t, by rw [ht, hf, ha]; rfl⟩

/-- The skeleton of a term made of constants and applications, `x` standing for the constant `hole`. -/
def Skel.of (x : T) (hole : Name) : Expr → Skel T
  | .const c ls => if c = hole then .leaf x else .const c ls
  | .app f a => .app (of x hole f) (of x hole a)
  | _ => .leaf x

omit [Switch] in
theorem Skel.of_succChain (x : T) {hole : Name} (h : hole = "$code") : ∀ n, (Skel.of x hole (succChain n)).expr = succChain n
  | 0 => by subst h; rfl
  | n + 1 => by
    have := Skel.of_succChain x h n
    subst h
    simp only [succChain, Skel.of, Skel.expr, this]
    rfl

omit [Switch] in
theorem Skel.of_numLit (x : T) {hole : Name} (h : hole = "$code") (n : Nat) :
    (Skel.of x hole (numLit n)).expr = numLit n := by
  rw [numLit]
  split
  · have h1 := Skel.of_succChain x h
    have h2 := Skel.of_numLit x h (n / 257)
    subst h
    simp only [Skel.of, Skel.expr, h1, h2]
    rfl
  · exact Skel.of_succChain x h n
termination_by n
decreasing_by omega

/-- The character of `charOfNat_red`, built around the term `a` of its code. -/
def charSkel (a : T) (n : Nat) : Skel T :=
  .of a "$code" (charE (.const "$code" []) (validProof (.const "$code" []) n))

omit [Switch] in
theorem charSkel_expr (a : T) (n : Nat) :
    (charSkel a n).expr = charE (TermLike.toExpr a) (validProof (TermLike.toExpr a) n) := by
  unfold charSkel validProof
  split <;>
    simp [Skel.of, Skel.expr, Skel.of_numLit a rfl, leProof, boolProof]

/-- `Char.ofNat a` at a valid code, reduced to the character. `none` when `t` is no such term. The walk over the code is
charged to the budget; the character built around it is a few fixed terms. -/
def charRed {σ ε : Type} (N : NumEnv env) (h : CharOk env) (B : Budget σ ε) (t : T) :
    NM σ ε (Option {t' : T // ∀ Γ, ERed env Γ (TermLike.toExpr t) (TermLike.toExpr t')}) :=
  match TermLike.app? t with
  | some ⟨(f, a), h1⟩ =>
    match TermLike.const? f with
    | some ⟨(c, ls), h2⟩ =>
      if hc : c = "Char.ofNat" ∧ ls = [] then do
        match (← numValCharged N B a).ans with
        | some ⟨n, hn⟩ =>
          if hv : n < 55296 ∨ (57343 < n ∧ n < 1114112) then
            let ⟨r, hr⟩ := (charSkel a n).build
            pure (some ⟨r, fun Γ => by rw [h1, h2, hr, charSkel_expr, hc.1, hc.2]; exact charOfNat_red h (hn Γ) hv⟩)
          else pure none
        | none => pure none
      else pure none
    | none => pure none
  | none => pure none

end ProvedCore.Numbers
