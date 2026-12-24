/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.5.0 (2026-12-03).
The terms Nat literals are read as.
-/
import ProvedCore.Basics

/-!
# Nat literals as constructor terms: the reading, proved

The fragment's terms have no literal node, so the reader (`ProvedCore.Reader`, outside every
theorem; trusted by `check`, not by `verifyBytes`, see the end) writes each Nat literal of a file as a term built from four constants at no
levels, `Nat.zero`, `Nat.succ`, `Nat.add`, `Nat.mul`:

* a literal `n ≤ 256` (`natLitSmall`) is `Nat.succ` applied `n` times to `Nat.zero`
  (`natSuccChain n`): Lean's kernel's own meaning of a literal;
* a literal `n > 256` is `Nat.add (Nat.mul 257 q) r` with `q = n / 257` read the same way and
  `r = n % 257`, `257` and `r` as `Nat.succ` chains (`natLitTerm`, well-founded on `n`).

What is proved here (no `IO`, no assumption): the reading denotes the literal when the four
constants are read as zero, successor, addition and multiplication (`natDenote_natLitTerm`,
from `Nat.div_add_mod` for the binary form); the two forms are what they say
(`natLitTerm_small`, `natLitTerm_large`); and the reading names only those four constants, at
no levels, `Nat.add` and `Nat.mul` only above 256 (`natLitTerm_consts`).

What stays outside Lean (a stated reading obligation, like the projection rewrite): that the
file's constants named `Nat.zero`, `Nat.succ`, `Nat.add`, `Nat.mul` ARE zero, successor,
addition and multiplication. For `n ≤ 256` only the first two occur: they are the constructors
of the file's `Nat` block, which the core checks, and the chain is the kernel's definition of a
literal. For `n > 256` the reading relies on the file's `Nat.add` and `Nat.mul` meaning `+` and
`*` (definitions the core checks for their types, not for what they compute): the trust Lean's
kernel and nanoda place in those names.

**The literal pins** (0.5.0, with the literal pins; `ProvedCore.Reader`, `ProvedCore.NatPin`):
the reader reads a file with any Nat literal only when its `Nat` (the closure of `Nat.zero` and
`Nat.succ`) and each Nat operation of the pinned list (`Reader.natOpNames`: those Lean's kernel computes
natively, plus `Nat.pred` and `Nat.log2` out of caution) that it declares (`Nat.add` and
`Nat.mul` among them), together with every declaration they use, are exactly the definitions this
reading is pinned to (Lean 4.34.1's, as they occur in the String-kept first subject,
`star1-5-no-hy-195.ndjson`, and the swapped slice of all 28 propositions of ✱9); any other
file with a literal is not accepted. So the reading obligation above is discharged by identity with
those definitions: that Lean 4.34.1's `Nat`, `Nat.add` and `Nat.mul` are the numbers, `+` and `*`
is a fact about Lean's library, not proved here. (Without the pins, a file defining
`Nat.add := fun x y => x` had `(1000 : Nat) = 0` accepted by `Eq.refl 0` under this reading.)
Nothing in this module changes.

(0.13.0, 0.14.0) A yes of `verifyBytes` does not rest on the pins, and since 0.14.0 `verify` does not ask them. Of a file with a number of any size it asks, with a proof, that the file declares Lean's own `Nat`, and of `Nat.add`, `Nat.mul` and the
other operations that Lean's kernel computes by name, that each one that the file declares, with a number in it or not, is Lean's own (`KernelNamesOk`, KernelNames.lean). Then the reading of `n` has the type `Nat`, and the value of `natSuccChain n` in the model
of the file's constants (`FileLiterals`, bounded-fragment/link/). What stays trusted is that Lean's kernel takes `n` for that chain, and that the texts it is compared with are Lean's own library's. (0.12.1 asked for `Nat.add` and `Nat.mul` alone, and for
numbers up to 256 nothing; 0.13.0 nothing of the operations of a file without a number.)
-/

namespace ProvedCore

open Fragment

/-- The largest literal read as a plain `Nat.succ` chain. -/
def natLitSmall : Nat := 256

/-- `Nat.succ` applied `n` times to `Nat.zero`, both at no levels. -/
def natSuccChain : Nat → Expr
  | 0 => .const "Nat.zero" []
  | n + 1 => .app (.const "Nat.succ" []) (natSuccChain n)

/-- The reading of the Nat literal `n`: `natSuccChain n` up to `natLitSmall`; above it,
`Nat.add (Nat.mul 257 (natLitTerm (n / 257))) (n % 257)` with `257` and `n % 257` as
`Nat.succ` chains. -/
def natLitTerm (n : Nat) : Expr :=
  if _h : natLitSmall < n then
    .app (.app (.const "Nat.add" []) (.app (.app (.const "Nat.mul" []) (natSuccChain (natLitSmall + 1)))
      (natLitTerm (n / (natLitSmall + 1))))) (natSuccChain (n % (natLitSmall + 1)))
  else natSuccChain n
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by unfold natLitSmall; omega)

/-- The value a term built from `Nat.zero`, `Nat.succ`, `Nat.add`, `Nat.mul` (at no levels)
stands for, when those four constants are read as zero, successor, addition and
multiplication; `none` on any other term. -/
def natDenote : Expr → Option Nat
  | .const "Nat.zero" [] => some 0
  | .app (.const "Nat.succ" []) a => (natDenote a).map (· + 1)
  | .app (.app (.const "Nat.add" []) a) b => (natDenote a).bind fun x => (natDenote b).map (x + ·)
  | .app (.app (.const "Nat.mul" []) a) b => (natDenote a).bind fun x => (natDenote b).map (x * ·)
  | _ => none

theorem natDenote_zero : natDenote (.const "Nat.zero" []) = some 0 := by
  simp only [natDenote]

theorem natDenote_succ (a : Expr) :
    natDenote (.app (.const "Nat.succ" []) a) = (natDenote a).map (· + 1) := by
  simp only [natDenote]

theorem natDenote_add (a b : Expr) :
    natDenote (.app (.app (.const "Nat.add" []) a) b) =
      (natDenote a).bind fun x => (natDenote b).map (x + ·) := by
  simp only [natDenote]

theorem natDenote_mul (a b : Expr) :
    natDenote (.app (.app (.const "Nat.mul" []) a) b) =
      (natDenote a).bind fun x => (natDenote b).map (x * ·) := by
  simp only [natDenote]

theorem natDenote_succChain (n : Nat) : natDenote (natSuccChain n) = some n := by
  induction n with
  | zero => rw [natSuccChain, natDenote_zero]
  | succ n ih => rw [natSuccChain, natDenote_succ, ih]; rfl

theorem natLitTerm_small {n : Nat} (h : n ≤ natLitSmall) : natLitTerm n = natSuccChain n := by
  conv => lhs; rw [natLitTerm]
  rw [dite_eq_right (Nat.not_lt.mpr h)]

theorem natLitTerm_large {n : Nat} (h : natLitSmall < n) : natLitTerm n =
    .app (.app (.const "Nat.add" []) (.app (.app (.const "Nat.mul" []) (natSuccChain (natLitSmall + 1)))
      (natLitTerm (n / (natLitSmall + 1))))) (natSuccChain (n % (natLitSmall + 1))) := by
  conv => lhs; rw [natLitTerm]
  rw [dite_eq_left h]

/-- The reading denotes the literal: a Nat equation per form (`Nat.div_add_mod` for the binary
form). -/
theorem natDenote_natLitTerm (n : Nat) : natDenote (natLitTerm n) = some n := by
  by_cases h : natLitSmall < n
  · have hq := natDenote_natLitTerm (n / (natLitSmall + 1))
    rw [natLitTerm_large h, natDenote_add, natDenote_mul, natDenote_succChain, hq,
      natDenote_succChain]
    exact congrArg some (Nat.div_add_mod n (natLitSmall + 1))
  · rw [natLitTerm_small (Nat.not_lt.mp h)]
    exact natDenote_succChain n
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by unfold natLitSmall; omega)

/-- `HasConst c ls e`: the constant `c` occurs in `e` at the level list `ls`. -/
inductive HasConst (c : Name) (ls : List Level) : Expr → Prop
  | const : HasConst c ls (.const c ls)
  | appFn {f a : Expr} : HasConst c ls f → HasConst c ls (.app f a)
  | appArg {f a : Expr} : HasConst c ls a → HasConst c ls (.app f a)
  | lamDom {A b : Expr} : HasConst c ls A → HasConst c ls (.lam A b)
  | lamBody {A b : Expr} : HasConst c ls b → HasConst c ls (.lam A b)
  | piDom {A B : Expr} : HasConst c ls A → HasConst c ls (.pi A B)
  | piBody {A B : Expr} : HasConst c ls B → HasConst c ls (.pi A B)
  | letType {T v b : Expr} : HasConst c ls T → HasConst c ls (.letE T v b)
  | letVal {T v b : Expr} : HasConst c ls v → HasConst c ls (.letE T v b)
  | letBody {T v b : Expr} : HasConst c ls b → HasConst c ls (.letE T v b)

/-- A `Nat.succ` chain names `Nat.zero` and `Nat.succ` only, at no levels. -/
theorem natSuccChain_consts (n : Nat) (c : Name) (ls : List Level)
    (h : HasConst c ls (natSuccChain n)) : ls = [] ∧ (c = "Nat.zero" ∨ c = "Nat.succ") := by
  induction n with
  | zero =>
    rw [natSuccChain] at h
    cases h
    exact ⟨rfl, .inl rfl⟩
  | succ n ih =>
    rw [natSuccChain] at h
    cases h with
    | appFn h =>
      cases h
      exact ⟨rfl, .inr rfl⟩
    | appArg h => exact ih h

/-- A reading names no constants but `Nat.zero` and `Nat.succ` and, only above 256, `Nat.add` and
`Nat.mul`; every one at no levels. -/
theorem natLitTerm_consts (n : Nat) : ∀ c ls, HasConst c ls (natLitTerm n) →
    ls = [] ∧ (c = "Nat.zero" ∨ c = "Nat.succ" ∨
      (natLitSmall < n ∧ (c = "Nat.add" ∨ c = "Nat.mul"))) := by
  intro c ls hc
  by_cases h : natLitSmall < n
  · have ih := natLitTerm_consts (n / (natLitSmall + 1))
    rw [natLitTerm_large h] at hc
    cases hc with
    | appFn hf =>
      cases hf with
      | appFn ha =>
        cases ha
        exact ⟨rfl, .inr (.inr ⟨h, .inl rfl⟩)⟩
      | appArg hm =>
        cases hm with
        | appFn hm1 =>
          cases hm1 with
          | appFn hmul =>
            cases hmul
            exact ⟨rfl, .inr (.inr ⟨h, .inr rfl⟩)⟩
          | appArg hch =>
            obtain ⟨hl, hz⟩ := natSuccChain_consts _ c ls hch
            exact ⟨hl, hz.elim .inl (fun hs => .inr (.inl hs))⟩
        | appArg ht =>
          obtain ⟨hl, hz⟩ := ih c ls ht
          refine ⟨hl, ?_⟩
          rcases hz with hz | hz | ⟨_, hz⟩
          · exact .inl hz
          · exact .inr (.inl hz)
          · exact .inr (.inr ⟨h, hz⟩)
    | appArg hr =>
      obtain ⟨hl, hz⟩ := natSuccChain_consts _ c ls hr
      exact ⟨hl, hz.elim .inl (fun hs => .inr (.inl hs))⟩
  · rw [natLitTerm_small (Nat.not_lt.mp h)] at hc
    obtain ⟨hl, hz⟩ := natSuccChain_consts n c ls hc
    exact ⟨hl, hz.elim .inl (fun hs => .inr (.inl hs))⟩
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by unfold natLitSmall; omega)

end ProvedCore
