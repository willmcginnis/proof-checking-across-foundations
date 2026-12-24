/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.9.0 (2026-12-23): the terms of number and string literals, built with shared parts.
-/
import ProvedCore.NatLit
import ProvedCore.Numbers.Strings

/-!
# Literals as terms, their parts taken from one table

A string literal is read as `Numbers.strLit`: `String.ofList` of the list of its characters, each `Char.ofNat` of its code,
the codes written as number literals are. `Numbers.strDenote_strLit`: read with those constants as what their names say,
the term stands for the string. (0.9.0; until 0.8.2 a file with a string literal was declined.)

Written out, a character is a `Nat.succ` chain of up to 257 nodes for each base-257 digit of its code, and so is a digit of a
number. The builders here take every chain from one table (`chains`), so that a literal makes only a few new nodes for each character, or for each digit, and the file's literals share the rest. Each
returns the plain term's equation with the
term: nothing about the reading changes.
-/

namespace ProvedCore

open Fragment

/-- The chains `Nat.succ^i Nat.zero` for `i ≤ n`, each made from the one before. -/
def chainTable : (n : Nat) → {a : Array Expr // a.size = n + 1 ∧ ∀ (i : Nat) (h : i < a.size), a[i] = natSuccChain i}
  | 0 => ⟨#[.const "Nat.zero" []], rfl, fun i h => by
      have h0 : i = 0 := by simp at h; omega
      subst h0; rfl⟩
  | n + 1 =>
    let ⟨a, hs, h⟩ := chainTable n
    ⟨a.push (.app (.const "Nat.succ" []) (a[n]'(by omega))), by simp [hs], fun i hi => by
      rw [Array.getElem_push]
      split
      · exact h i _
      · have e : i = n + 1 := by simp [hs] at hi; omega
        subst e
        rw [h n (by omega)]
        rfl⟩

/-- Every chain a digit needs. -/
def chains : {a : Array Expr // a.size = 257 + 1 ∧ ∀ (i : Nat) (h : i < a.size), a[i] = natSuccChain i} := chainTable 257

def chain (n : Nat) : {e : Expr // e = natSuccChain n} :=
  if h : n < chains.1.size then ⟨chains.1[n], chains.2.2 n h⟩ else ⟨natSuccChain n, rfl⟩

/-- `natLitTerm n`, its chains from the table. -/
def natLitShared (n : Nat) : {e : Expr // e = natLitTerm n} :=
  if h : natLitSmall < n then
    let q := natLitShared (n / (natLitSmall + 1))
    let r := chain (n % (natLitSmall + 1))
    let b := chain (natLitSmall + 1)
    ⟨.app (.app (.const "Nat.add" []) (.app (.app (.const "Nat.mul" []) b.1) q.1)) r.1, by
      rw [natLitTerm_large h, q.2, r.2, b.2]⟩
  else
    let r := chain n
    ⟨r.1, by rw [r.2, natLitTerm_small (Nat.not_lt.mp h)]⟩
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by unfold natLitSmall; omega)

theorem succChain_eq : ∀ n, Numbers.succChain n = natSuccChain n
  | 0 => rfl
  | n + 1 => by rw [Numbers.succChain, natSuccChain, succChain_eq n]

/-- The reader's term for a number is the one the theorems about numbers speak of. -/
theorem numLit_eq (n : Nat) : Numbers.numLit n = natLitTerm n := by
  by_cases h : natLitSmall < n
  · have ih := numLit_eq (n / (natLitSmall + 1))
    unfold natLitSmall at h ih
    rw [natLitTerm_large h, Numbers.numLit, dite_eq_left h, ih, succChain_eq, succChain_eq]
    rfl
  · rw [natLitTerm_small (Nat.not_lt.mp h)]
    unfold natLitSmall at h
    rw [Numbers.numLit, dite_eq_right h, succChain_eq]
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by unfold natLitSmall; omega)

def charShared (c : Char) : {e : Expr // e = Numbers.charLit c} :=
  let n := natLitShared c.toNat
  ⟨.app (.const "Char.ofNat" []) n.1, by rw [n.2, Numbers.charLit, numLit_eq]⟩

def consChar : Expr := .app (.const "List.cons" [.zero]) (.const "Char" [])

/-- The characters `rev`, last first, put in front of the list `done`. -/
def charsShared : (rev done : List Char) → {e : Expr // e = Numbers.charsLit done} →
    {e : Expr // e = Numbers.charsLit (rev.reverse ++ done)}
  | [], _, l => ⟨l.1, l.2⟩
  | c :: rev, done, l =>
    let x := charShared c
    let r := charsShared rev (c :: done) ⟨.app (.app consChar x.1) l.1, by rw [x.2, l.2]; rfl⟩
    ⟨r.1, by rw [r.2, List.reverse_cons, List.append_assoc]; rfl⟩

/-- The term of the string literal `s`. -/
def strLitShared (s : String) : {e : Expr // e = Numbers.strLit s} :=
  let l := charsShared s.toList.reverse [] ⟨.app (.const "List.nil" [.zero]) (.const "Char" []), rfl⟩
  ⟨.app (.const "String.ofList" []) l.1, by rw [l.2, List.reverse_reverse, List.append_nil]; rfl⟩

/-- **The reader's term for a string literal stands for the string.** -/
theorem strDenote_shared (s : String) : Numbers.strDenote (strLitShared s).1 = some s := by
  rw [(strLitShared s).2, Numbers.strDenote_strLit]

end ProvedCore
