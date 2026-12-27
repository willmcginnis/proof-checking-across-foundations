/-
SPDX-License-Identifier: MIT OR Apache-2.0
Part of proved-core 0.19.0 (2026-12-26). New: the eight other operations of Lean's kernel, for the core's arithmetic.
-/
import ProvedCore.Numbers.Pieces.All
import ProvedCore.Numbers.Pieces.Check

/-!
# The eight other operations, in the core's table of numbers

Until 0.18.0 the core computed six operations (`Nat.add`, `mul`, `sub`, `pow`, `ble`, `beq`) and unfolded the others; that they too give what ordinary arithmetic gives was proved apart (Numbers/Pieces/), for the test after a yes. Here they are put where the core
looks for an operation (`NumEnv.more`). What the theorems ask of an environment keeps holding when it gets more constants: each part of it is a constant that is stored (`Extends`).
-/

namespace ProvedCore.Numbers

open Fragment

variable {env env' : Env} (H : Extends env env')

/-- One part: a stored constant, or a structure of such whose lemma is Eval.lean's. -/
macro "part_mono" H:ident : tactic => `(tactic| first
  | exact IsDef.mono $H (by assumption) | exact IsConst.mono $H (by assumption) | exact IsInd.mono $H (by assumption) | exact IsRec.mono $H (by assumption)
  | exact AddOk.mono $H (by assumption) | exact SubOk.mono $H (by assumption) | exact MulOk.mono $H (by assumption) | exact BleOk.mono $H (by assumption) | exact BeqOk.mono $H (by assumption)
  | exact OfNatOk.mono $H (by assumption))

include H

theorem BoolOk.mono (h : BoolOk env) : BoolOk env' := by cases h; constructor <;> part_mono H
theorem OrderOk.mono (h : OrderOk env) : OrderOk env' := by cases h; constructor <;> part_mono H
theorem DecOk36.mono (h : DecOk36 env) : DecOk36 env' := by
  have h0 := h.toBoolOk.mono H; have h1 := h.toOrderOk.mono H
  cases h; constructor <;> first | exact h0 | exact h1 | part_mono H
theorem PairOk.mono (h : PairOk env) : PairOk env' := by cases h; constructor <;> part_mono H
theorem IteOk34.mono (h : IteOk34 env) : IteOk34 env' := ⟨h.toDecOk.mono H, h.ite.mono H⟩
theorem IteOk36.mono (h : IteOk36 env) : IteOk36 env' := ⟨h.toDecOk36.mono H, h.ite.mono H⟩
theorem EqOk34.mono (h : EqOk34 env) : EqOk34 env' := by
  have h0 := h.toIteOk34.mono H
  cases h; constructor <;> first | exact h0 | part_mono H
theorem EqOk36.mono (h : EqOk36 env) : EqOk36 env' := by
  have h0 := h.toIteOk36.mono H
  cases h; constructor <;> first | exact h0 | part_mono H
theorem DecideOk34.mono (h : DecideOk34 env) : DecideOk34 env' := by
  have h0 := h.toEqOk34.mono H
  cases h; constructor <;> first | exact h0 | part_mono H
theorem LeOk.mono : ∀ {w : LeansVersion}, LeOk w env → LeOk w env'
  | .v4_34_1, h => DecOk.mono H h
  | .v4_36_0, h => DecOk36.mono H h
theorem IteOk.mono : ∀ {w : LeansVersion}, IteOk w env → IteOk w env'
  | .v4_34_1, h => IteOk34.mono H h
  | .v4_36_0, h => IteOk36.mono H h
theorem EqOk.mono : ∀ {w : LeansVersion}, EqOk w env → EqOk w env'
  | .v4_34_1, h => EqOk34.mono H h
  | .v4_36_0, h => EqOk36.mono H h
theorem DecideOk.mono : ∀ {w : LeansVersion}, DecideOk w env → DecideOk w env'
  | .v4_34_1, h => DecideOk34.mono H h
  | .v4_36_0, h => EqOk36.mono H h
theorem OpOk.mono {N : OpNames} (h : OpOk N env) : OpOk N env' := by cases h; constructor <;> part_mono H

variable {w : LeansVersion}

theorem DivOk.mono (h : DivOk w env) : DivOk w env' := by
  have h0 := h.dec.mono H; have h1 := h.hadd.mono H; have h2 := h.hsub.mono H; have h3 := h.toAddOk.mono H
  cases h; constructor <;> first | exact h0 | exact h1 | exact h2 | exact h3 | part_mono H
theorem ModOk.mono (h : ModOk w env) : ModOk w env' := by
  have h0 := h.ite.mono H; have h2 := h.hsub.mono H; have h3 := h.toSubOk.mono H
  cases h; constructor <;> first | exact h0 | exact h2 | exact h3 | part_mono H
theorem FixOk.mono (h : FixOk w env) : FixOk w env' := by
  have h0 := h.eq.mono H; have h1 := h.hadd.mono H; have h3 := h.toAddOk.mono H; have h4 := h.toPairOk.mono H
  cases h; constructor <;> first | exact h4 | exact h0 | exact h1 | exact h3 | part_mono H
theorem GcdOk.mono (h : GcdOk w env) : GcdOk w env' := by
  have h0 := h.toModOk.mono H; have h1 := h.toFixOk.mono H; have h2 := h.hmod.mono H
  exact { h0, h1 with hmod := h2, gu := h.gu.mono H, g := h.g.mono H }
theorem ShiftLeftOk.mono (h : ShiftLeftOk env) : ShiftLeftOk env' := by
  have h0 := h.toMulOk.mono H
  cases h; constructor <;> first | exact h0 | exact OpOk.mono H (by assumption) | part_mono H
theorem ShiftRightOk.mono (h : ShiftRightOk w env) : ShiftRightOk w env' := by
  have h0 := h.toDivOk.mono H
  cases h; constructor <;> first | exact h0 | exact OpOk.mono H (by assumption) | part_mono H
theorem BitwiseOk.mono (h : BitwiseOk w env) : BitwiseOk w env' := by
  have h0 := h.toDivOk.mono H; have h1 := h.toModOk.mono H; have h2 := h.toFixOk.mono H
  exact { h0, h1, h2 with decide := h.decide.mono H, hdiv := h.hdiv.mono H, hmod := h.hmod.mono H, bwu := h.bwu.mono H, bw := h.bw.mono H }
theorem LandOk.mono (h : LandOk w env) : LandOk w env' := by
  have h0 := h.toBitwiseOk.mono H
  cases h; constructor <;> first | exact h0 | part_mono H
theorem LorOk.mono (h : LorOk w env) : LorOk w env' := by
  have h0 := h.toBitwiseOk.mono H
  cases h; constructor <;> first | exact h0 | part_mono H
theorem XorOk.mono (h : XorOk w env) : XorOk w env' := by
  have h0 := h.toBitwiseOk.mono H
  cases h; constructor <;> first | exact h0 | part_mono H

end ProvedCore.Numbers
