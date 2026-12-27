/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.19.0 (2026-12-26). New: the test for all fourteen operations.
-/
import ProvedCore.Numbers.Pieces.Mono

/-!
# Which of the fourteen operations an environment has

`NumEnv.checkAll` is `NumEnv.check` with the eight other operations of Lean's kernel. Each asks that the constants its theorem reads are stored as in Lean 4.34.1's library or as in 4.36.0's (Numbers/Pieces/Check.lean); one that does not hold is no operation here and is
unfolded like any definition.
-/

namespace ProvedCore.Numbers

open Fragment

variable {env : Env}

/-- One operation, by the test for one version of Lean's library and then for the other. -/
def eitherOp (name : Name) (f : Nat → Nat → Nat) {Ok : LeansVersion → Env → Prop} (test : (w : LeansVersion) → Option (PLift (Ok w env))) (mono : ∀ {w : LeansVersion} {env' : Env}, Extends env env' → Ok w env → Ok w env')
    (num : ∀ [Switch] {w : LeansVersion} {env' : Env}, Ok w env' → ∀ {Γ : List Expr} {a b : Expr} {m n : Nat}, IsNum env' Γ a m → IsNum env' Γ b n → IsNum env' Γ (app2 (.const name []) a b) (f m n)) : Option (MoreOp env) :=
  match test .v4_34_1 with
  | some ⟨h⟩ => some ⟨name, f, fun sw _ H _ _ _ _ _ ha hb => @num sw _ _ (mono H h) _ _ _ _ _ ha hb⟩
  | none => match test .v4_36_0 with
    | some ⟨h⟩ => some ⟨name, f, fun sw _ H _ _ _ _ _ ha hb => @num sw _ _ (mono H h) _ _ _ _ _ ha hb⟩
    | none => none

/-- The table with the eight others too. -/
def NumEnv.checkAll (look : Look env) : NumEnv env :=
  { NumEnv.check look with
    more := [
      eitherOp "Nat.mod" (· % ·) (modOk? look) (fun H h => ModOk.mono H h) (fun {_ _ _} h {_ _ _ _ _} ha hb => natMod_num h ha hb),
      eitherOp "Nat.div" (· / ·) (divOk? look) (fun H h => DivOk.mono H h) (fun {_ _ _} h {_ _ _ _ _} ha hb => natDiv_num h ha hb),
      eitherOp "Nat.land" Nat.land (landOk? look) (fun H h => LandOk.mono H h) (fun {_ _ _} h {_ _ _ _ _} ha hb => natLand_num h ha hb),
      eitherOp "Nat.shiftRight" Nat.shiftRight (shiftRightOk? look) (fun H h => ShiftRightOk.mono H h) (fun {_ _ _} h {_ _ _ _ _} ha hb => natShiftRight_num h ha hb),
      eitherOp "Nat.shiftLeft" Nat.shiftLeft (Ok := fun _ => ShiftLeftOk) (fun _ => shiftLeftOk? look) (fun H h => ShiftLeftOk.mono H h) (fun {_ _ _} h {_ _ _ _ _} ha hb => natShiftLeft_num h ha hb),
      eitherOp "Nat.lor" Nat.lor (lorOk? look) (fun H h => LorOk.mono H h) (fun {_ _ _} h {_ _ _ _ _} ha hb => natLor_num h ha hb),
      eitherOp "Nat.xor" Nat.xor (xorOk? look) (fun H h => XorOk.mono H h) (fun {_ _ _} h {_ _ _ _ _} ha hb => natXor_num h ha hb),
      eitherOp "Nat.gcd" Nat.gcd (gcdOk? look) (fun H h => GcdOk.mono H h) (fun {_ _ _} h {_ _ _ _ _} ha hb => natGcd_num h ha hb)].filterMap id }

end ProvedCore.Numbers
